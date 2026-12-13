"""Incremental HTTP HEAD + Range ZIP Central-Directory delta synchronizer for Hong Kong e-Legislation (HKeL).

Polls the 7 Department of Justice bulk ZIP archives on DATA.GOV.HK (past versions `hkel_p_leg_*_en.zip` and current
versions `hkel_c_leg_*_en.zip`) without downloading the 3.01 GB archives when checking for updates or fetching weekly
deltas:

1. Issues HTTP HEAD requests for all 7 bulk ZIPs and compares `Last-Modified` and `Content-Length` against the
   repository's `data/versions.json` (`0` body bytes transferred when unchanged).
2. For changed archives (or all archives with `--force-cd`), fetches only the End of Central Directory (EOCD / ZIP64
   EOCD) and Central Directory via HTTP `Range` (~2.43 MB across all 7 archives vs 3,013.36 MB full download: >1,240x
   smaller), normalizing DoJ's Windows backslash member paths (`\\` -> `/`) exactly as Python's `zipfile` does.
3. Diffs dated `cap_<N>_<YYYYMMDDHHMMSS>_en_[pc].xml` entries against `data/versions.json`:
   - skips `_en_c` -> `_en_p` rotations whose `(cap, date)` version is already recorded on `main`;
   - identifies new Caps, new versions (`in_force > last_held_in_force`), and any back-filled historical dates;
   - selects each extended Cap.'s single newest held predecessor XML so `tools/append.py` can verify `main`'s tip and
     diff `sourceNote` citations against the immediately preceding consolidation.
4. Fetches only the required XML members via exact Local-File-Header + Deflate byte-range requests (with automatic
   byte-exact Range continuation on partial HTTP reads), verifies uncompressed byte length, `CRC-32`, and (for anchor
   versions) `SHA-256`, and writes a sparse `--sources` folder ready for offline
   `python -X utf8 tools/append.py --sources <folder> --repo <hong-kong-law>`.

Standard library only. Kept outside `hong-kong-law/tools/` so `hong-kong-law`'s published tools remain 100% offline.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import http.client
import json
import re
import struct
import sys
import time
import urllib.request
import zipfile
import zlib
from pathlib import Path

DATA_URL = 'https://resource.data.one.gov.hk/doj/data'
import os

DEFAULT_UA = os.environ.get('HKEL_USER_AGENT', 'hkel-range-sync/1.0 (+https://data.gov.hk)')
HISTORY_FROM = '1997-07-01'

P_ZIPS = [
    'hkel_p_leg_cap_1_cap_200_en.zip',
    'hkel_p_leg_cap_201_cap_400_en.zip',
    'hkel_p_leg_cap_401_cap_600_en.zip',
    'hkel_p_leg_cap_601_cap_end_en.zip',
]
C_ZIPS = [
    'hkel_c_leg_cap_1_cap_300_en.zip',
    'hkel_c_leg_cap_301_cap_600_en.zip',
    'hkel_c_leg_cap_601_cap_end_en.zip',
]
ZIPS = P_ZIPS + C_ZIPS

MEMBER_RE = re.compile(r'^cap_([0-9]+[A-Z]*)_en_([pc])/cap_\1_(\d{4})(\d{2})(\d{2})(\d{6})_en_\2\.xml$')
UNDATED_RE = re.compile(r'^cap_([0-9]+[A-Z]*)_en_([pc])/cap_\1_-+_en_\2\.xml$')


def cap_order(cap: str) -> tuple[int, int, str]:
    m = re.fullmatch(r'(\d+)([A-Z]*)', cap)
    if not m:
        raise ValueError(f'invalid Cap. identifier: {cap!r}')
    return (int(m.group(1)), len(m.group(2)), m.group(2))


class HttpStats:
    def __init__(self, user_agent: str = DEFAULT_UA, timeout: int = 30):
        self.user_agent = user_agent
        self.timeout = timeout
        self.requests: list[dict] = []
        self.body_bytes = 0

    def head(self, url: str) -> dict[str, str]:
        req = urllib.request.Request(
            url, method='HEAD', headers={'User-Agent': self.user_agent, 'Connection': 'close'}
        )
        for attempt in range(4):
            try:
                with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                    hdrs = {k.lower(): v.strip() for k, v in resp.headers.items()}
                    self.requests.append({
                        'method': 'HEAD',
                        'url': url,
                        'status': resp.status,
                        'bytes': 0,
                        'content_length': int(hdrs.get('content-length', '0')),
                        'last_modified': hdrs.get('last-modified', ''),
                        'etag': hdrs.get('etag', '').strip('"'),
                    })
                    return hdrs
            except Exception:
                if attempt == 3:
                    raise
                time.sleep(0.4 * (attempt + 1))
        raise RuntimeError('unreachable')

    def get_range(self, url: str, start: int, end_inclusive: int) -> bytes:
        """Fetch exact byte range `[start, end_inclusive]`, resuming seamlessly from `cur` on partial middlebox reads."""
        if end_inclusive < start:
            return b''
        expected_total = end_inclusive - start + 1
        chunks: list[bytes] = []
        received = 0
        attempts = 0
        while received < expected_total:
            cur_start = start + received
            rng = f'bytes={cur_start}-{end_inclusive}'
            req = urllib.request.Request(
                url, headers={'User-Agent': self.user_agent, 'Range': rng, 'Connection': 'close'}
            )
            try:
                with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                    if resp.status not in (200, 206):
                        raise RuntimeError(f'unexpected HTTP status {resp.status} for {url} ({rng})')
                    part = resp.read()
                    if resp.status == 200 and (cur_start > 0 or len(part) > (end_inclusive - cur_start + 1)):
                        part = part[cur_start:end_inclusive + 1]
                    if not part:
                        raise RuntimeError(f'empty HTTP Range body for {url} ({rng})')
                    chunks.append(part)
                    received += len(part)
                    self.body_bytes += len(part)
                    self.requests.append({
                        'method': 'GET',
                        'range': rng,
                        'url': url,
                        'status': resp.status,
                        'bytes': len(part),
                    })
            except http.client.IncompleteRead as exc:
                if exc.partial:
                    chunks.append(exc.partial)
                    received += len(exc.partial)
                    self.body_bytes += len(exc.partial)
                    self.requests.append({
                        'method': 'GET',
                        'range': rng,
                        'url': url,
                        'status': 206,
                        'bytes': len(exc.partial),
                        'partial_resume': True,
                    })
                    continue
                attempts += 1
                if attempts >= 5:
                    raise
                time.sleep(0.4 * attempts)
            except Exception:
                attempts += 1
                if attempts >= 5:
                    raise
                time.sleep(0.4 * attempts)
        return b''.join(chunks)[:expected_total]


def parse_central_directory(cd_bytes: bytes) -> list[dict]:
    """Parse all PK\\x01\\x02 Central Directory entries (including ZIP64 extra fields and Windows `\\` normalization)."""
    entries: list[dict] = []
    pos = 0
    n = len(cd_bytes)
    while pos + 46 <= n:
        if cd_bytes[pos:pos + 4] != b'PK\x01\x02':
            raise ValueError(f'corrupt Central Directory signature at offset {pos}: {cd_bytes[pos:pos + 4]!r}')
        (
            _sig, _vmade, _vneed, flags, comp_type, _mtime, _mdate,
            crc32, comp_size, uncomp_size, fname_len, extra_len, comment_len,
            _disk, _iattr, _eattr, lfh_offset,
        ) = struct.unpack_from('<4sHHHHHHIIIHHHHHII', cd_bytes, pos)
        pos += 46
        # HKeL bulk ZIPs on DATA.GOV.HK are built on Windows with backslash separators; normalize like Python's zipfile.
        fname = cd_bytes[pos:pos + fname_len].decode('utf-8').replace('\\', '/')
        pos += fname_len
        extra = cd_bytes[pos:pos + extra_len]
        pos += extra_len
        pos += comment_len
        if uncomp_size == 0xFFFFFFFF or comp_size == 0xFFFFFFFF or lfh_offset == 0xFFFFFFFF:
            epos = 0
            while epos + 4 <= len(extra):
                tag, sz = struct.unpack_from('<HH', extra, epos)
                epos += 4
                chunk = extra[epos:epos + sz]
                epos += sz
                if tag == 0x0001:
                    cpos = 0
                    if uncomp_size == 0xFFFFFFFF and cpos + 8 <= len(chunk):
                        uncomp_size = struct.unpack_from('<Q', chunk, cpos)[0]
                        cpos += 8
                    if comp_size == 0xFFFFFFFF and cpos + 8 <= len(chunk):
                        comp_size = struct.unpack_from('<Q', chunk, cpos)[0]
                        cpos += 8
                    if lfh_offset == 0xFFFFFFFF and cpos + 8 <= len(chunk):
                        lfh_offset = struct.unpack_from('<Q', chunk, cpos)[0]
                        cpos += 8
                    break
        entries.append({
            'member': fname,
            'flags': flags,
            'comp_type': comp_type,
            'crc32': crc32,
            'comp_size': comp_size,
            'uncomp_size': uncomp_size,
            'fname_len': fname_len,
            'extra_len': extra_len,
            'lfh_offset': lfh_offset,
        })
    return entries


def fetch_zip_index(http: HttpStats, zname: str, content_length: int) -> list[dict]:
    """Fetch EOCD (+ ZIP64 EOCD if present) and Central Directory via HTTP Range, returning parsed entries."""
    url = f'{DATA_URL}/{zname}'
    tail_len = min(content_length, 65558)
    tail = http.get_range(url, content_length - tail_len, content_length - 1)
    idx = tail.rfind(b'PK\x05\x06')
    if idx < 0:
        raise RuntimeError(f'{zname}: End of Central Directory signature not found in final {tail_len} bytes')
    _sig, _d1, _d2, _de, total_entries, cd_size, cd_offset, _clen = struct.unpack_from('<4sHHHHIIH', tail, idx)
    if idx >= 20 and tail[idx - 20:idx - 16] == b'PK\x06\x07':
        _lsig, _zdisk, z64_off, _tdisks = struct.unpack_from('<4sIQI', tail, idx - 20)
        z64 = http.get_range(url, z64_off, z64_off + 55)
        if z64[:4] != b'PK\x06\x06':
            raise RuntimeError(f'{zname}: invalid ZIP64 EOCD at {z64_off}')
        (_, _, _, _, _, _, _, total_entries, cd_size, cd_offset) = struct.unpack_from('<4sQHHIIQQQQ', z64, 0)
    cd_bytes = http.get_range(url, cd_offset, cd_offset + cd_size - 1)
    entries = parse_central_directory(cd_bytes)
    if len(entries) != total_entries:
        raise RuntimeError(f'{zname}: parsed {len(entries)} CD entries, EOCD declared {total_entries}')
    for e in entries:
        e['zip'] = zname
        e['zip_size'] = content_length
    return entries


def fetch_member_bytes(http: HttpStats, entry: dict) -> bytes:
    """Fetch a single ZIP member via HTTP Range, inflate it, and verify uncompressed length and CRC-32."""
    url = f'{DATA_URL}/{entry["zip"]}'
    lfh_off = entry['lfh_offset']
    comp_size = entry['comp_size']
    est_end = min(entry['zip_size'] - 1, lfh_off + 30 + entry['fname_len'] + entry['extra_len'] + 256 + comp_size - 1)
    buf = http.get_range(url, lfh_off, est_end)
    if len(buf) < 30 or buf[:4] != b'PK\x03\x04':
        raise RuntimeError(f'{entry["zip"]}:{entry["member"]}: invalid Local File Header at {lfh_off}')
    lfh_fname_len, lfh_extra_len = struct.unpack_from('<HH', buf, 26)
    data_start = 30 + lfh_fname_len + lfh_extra_len
    data_end = data_start + comp_size
    if len(buf) < data_end:
        more = http.get_range(url, lfh_off + len(buf), lfh_off + data_end - 1)
        buf = buf + more
    comp_data = buf[data_start:data_end]
    if entry['comp_type'] == 0:
        raw = comp_data
    elif entry['comp_type'] == 8:
        raw = zlib.decompress(comp_data, -15)
    else:
        raise RuntimeError(f'{entry["zip"]}:{entry["member"]}: unsupported compression method {entry["comp_type"]}')
    if len(raw) != entry['uncomp_size']:
        raise RuntimeError(f'{entry["zip"]}:{entry["member"]}: expected {entry["uncomp_size"]} B, got {len(raw)} B')
    crc = zlib.crc32(raw) & 0xFFFFFFFF
    if crc != entry['crc32']:
        raise RuntimeError(f'{entry["zip"]}:{entry["member"]}: CRC-32 mismatch ({crc:#010x} != {entry["crc32"]:#010x})')
    return raw


def reduce_cap_versions(files: list[dict], today: str) -> tuple[list[dict], list[str]]:
    """Apply hong-kong-law/tools/build.py's exact version selection rules on Central Directory metadata."""
    by_stamp: dict[tuple[str, str], dict] = {}
    for f in files:
        key = (f['date'], f['time'])
        if key in by_stamp:
            if '_en_p/' in f['member']:
                by_stamp[key] = f
        else:
            by_stamp[key] = f
    found = sorted(by_stamp.values(), key=lambda v: (v['date'], v['time']))
    future = sorted(v['member'] for v in found if v['date'] > today)
    found = [v for v in found if v['date'] <= today]
    if not found:
        return [], future
    kept: list[dict] = []
    for v in found:
        if kept and kept[-1]['date'] == v['date']:
            kept.pop()
        kept.append(dict(v))
    before = [v for v in kept if v['date'] <= HISTORY_FROM]
    start = dict(before[-1] if before else kept[0])
    out = [dict(v) for v in kept if v['date'] > start['date']]
    start['in_force'] = max(start['date'], HISTORY_FROM)
    for v in [start] + out:
        v.setdefault('in_force', v['date'])
    return [start] + out, future


def load_held_manifest(versions_path: Path, cutoff_date: str | None = None) -> dict:
    """Load data/versions.json; optionally truncate to `cutoff_date` to simulate an earlier repository state."""
    manifest = json.loads(versions_path.read_text(encoding='utf-8'))
    if not cutoff_date:
        return manifest
    cut_caps = []
    for c in manifest.get('caps', []):
        vs = [v for v in c.get('versions', []) if v['in_force'] <= cutoff_date]
        if vs:
            cut_caps.append({**c, 'versions': vs})
    return {**manifest, 'built': cutoff_date, 'caps': cut_caps}


def run_sync(
    versions_path: Path,
    out_sources: Path | None,
    today: str,
    caps_filter: set[str] | None = None,
    cutoff_date: str | None = None,
    force_cd: bool = False,
    poll_only: bool = False,
) -> dict:
    started = dt.datetime.now(dt.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    manifest = load_held_manifest(versions_path, cutoff_date=cutoff_date)
    held_bulk = {b['name']: b for b in manifest.get('bulk_files', [])}
    held_caps = {c['cap'].removeprefix('Cap. ').strip(): c for c in manifest.get('caps', [])}

    http = HttpStats()
    head_meta: dict[str, dict] = {}
    changed_zips: list[str] = []
    total_full_bytes = 0
    for zname in ZIPS:
        hdrs = http.head(f'{DATA_URL}/{zname}')
        cl = int(hdrs.get('content-length', '0'))
        lm = hdrs.get('last-modified', '')
        etag = hdrs.get('etag', '').strip('"')
        total_full_bytes += cl
        prev = held_bulk.get(zname, {})
        is_changed = (
            force_cd
            or bool(cutoff_date)
            or prev.get('bytes') != cl
            or (prev.get('last_modified') and prev.get('last_modified') != lm)
        )
        head_meta[zname] = {'bytes': cl, 'last_modified': lm, 'etag': etag, 'changed': is_changed}
        if is_changed:
            changed_zips.append(zname)

    if not changed_zips:
        return {
            'schema': 'lexifina-check/1',
            'started': started,
            'today': today,
            'outcome': 'not-refreshed',
            'changed_zips': [],
            'requests_count': len(http.requests),
            'bytes_transferred': http.body_bytes,
            'full_zip_bytes': total_full_bytes,
            'added_caps': [],
            'extended_caps': [],
            'backfilled_caps': [],
            'members_fetched': 0,
        }

    all_entries: list[dict] = []
    undated_members: list[str] = []
    by_cap_files: dict[str, list[dict]] = {}
    for zname in ZIPS:
        entries = fetch_zip_index(http, zname, head_meta[zname]['bytes'])
        all_entries.extend(entries)
        for e in entries:
            m = MEMBER_RE.match(e['member'])
            if m:
                cap = m.group(1)
                if caps_filter and cap not in caps_filter:
                    continue
                by_cap_files.setdefault(cap, []).append({
                    **e,
                    'cap': cap,
                    'date': f'{m.group(3)}-{m.group(4)}-{m.group(5)}',
                    'time': m.group(6),
                })
            elif UNDATED_RE.match(e['member']):
                undated_members.append(e['member'])

    cd_bytes_only = http.body_bytes
    added_caps: list[str] = []
    extended_caps: list[str] = []
    backfilled_caps: list[str] = []
    to_fetch: list[tuple[dict, str | None]] = []

    for cap in sorted(by_cap_files, key=cap_order):
        vs, _future = reduce_cap_versions(by_cap_files[cap], today)
        if not vs:
            continue
        held = held_caps.get(cap)
        if held is None:
            added_caps.append(cap)
            for v in vs:
                to_fetch.append((v, None))
            continue
        held_vs = held.get('versions', [])
        last_in_force = held_vs[-1]['in_force']
        held_by_day = {hv['in_force']: hv for hv in held_vs}
        earlier_missing = [v for v in vs if v['in_force'] <= last_in_force and v['in_force'] not in held_by_day]
        if earlier_missing:
            backfilled_caps.append(cap)
        newer = [v for v in vs if v['in_force'] > last_in_force]
        if not newer and not earlier_missing:
            continue
        if newer:
            extended_caps.append(cap)
        if earlier_missing:
            for v in vs:
                exp_sha = (held_by_day.get(v['in_force']) or {}).get('sha256')
                to_fetch.append((v, exp_sha))
        else:
            anchor_candidates = [v for v in vs if v['in_force'] == last_in_force]
            if not anchor_candidates:
                raise RuntimeError(f'Cap. {cap}: held tip {last_in_force} missing from remote Central Directory')
            anchor = anchor_candidates[-1]
            to_fetch.append((anchor, held_vs[-1]['sha256']))
            for v in newer:
                to_fetch.append((v, None))

    fetched_blobs: dict[tuple[str, str], bytes] = {}
    if not poll_only and out_sources is not None:
        out_sources.mkdir(parents=True, exist_ok=True)
        for entry, expected_sha in to_fetch:
            key = (entry['zip'], entry['member'])
            if key in fetched_blobs:
                continue
            raw = fetch_member_bytes(http, entry)
            actual_sha = hashlib.sha256(raw).hexdigest()
            if expected_sha and actual_sha != expected_sha:
                raise RuntimeError(
                    f'Cap. {entry["cap"]} ({entry["in_force"]}): anchor SHA-256 mismatch '
                    f'({actual_sha} != {expected_sha}); run with full --corrections'
                )
            fetched_blobs[key] = raw

        by_zip: dict[str, list[tuple[str, bytes]]] = {z: [] for z in ZIPS}
        for (zname, member), raw in sorted(fetched_blobs.items()):
            by_zip[zname].append((member, raw))
        for zname in ZIPS:
            zpath = out_sources / zname
            with zipfile.ZipFile(zpath, 'w', compression=zipfile.ZIP_DEFLATED) as zf:
                for member, raw in by_zip[zname]:
                    zf.writestr(member, raw)
            lm = head_meta[zname]['last_modified']
            if lm:
                zpath.with_suffix('.headers').write_text(f'Last-Modified: {lm}\n', encoding='utf-8', newline='\n')
            prev = held_bulk.get(zname, {})
            same_upstream = (
                prev.get('bytes') == head_meta[zname]['bytes']
                and prev.get('last_modified') == lm
                and bool(prev.get('sha256'))
            )
            info = {
                'name': zname,
                'url': f'{DATA_URL}/{zname}',
                'bytes': head_meta[zname]['bytes'],
                'sha256': prev['sha256'] if same_upstream else f'sparse-etag:{head_meta[zname]["etag"].lower()}',
                'last_modified': lm,
            }
            (out_sources / (zname + '.sha256.json')).write_text(
                json.dumps(info, indent=1) + '\n', encoding='utf-8', newline='\n'
            )

    return {
        'schema': 'lexifina-check/1',
        'started': started,
        'today': today,
        'outcome': 'delta-ready' if (added_caps or extended_caps or backfilled_caps) else 'up-to-date',
        'changed_zips': changed_zips,
        'total_cd_entries': len(all_entries),
        'undated_placeholders': len(undated_members),
        'requests_count': len(http.requests),
        'cd_bytes_transferred': cd_bytes_only,
        'bytes_transferred': http.body_bytes,
        'full_zip_bytes': total_full_bytes,
        'reduction_factor': round(total_full_bytes / max(1, http.body_bytes), 1),
        'added_caps': added_caps,
        'extended_caps': extended_caps,
        'backfilled_caps': backfilled_caps,
        'members_fetched': len(fetched_blobs),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--versions-json', required=True, help='path to hong-kong-law/data/versions.json')
    ap.add_argument('--out-sources', default=None, help='output --sources folder for sparse delta ZIPs')
    ap.add_argument('--today', default=dt.date.today().isoformat(), help='cutoff in-force date (YYYY-MM-DD)')
    ap.add_argument('--caps', default=None, help='optional comma-separated Cap. filter (e.g. 112,134,374D)')
    ap.add_argument('--cutoff-date', default=None,
                    help='simulate incremental sync from an earlier repository cutoff date (YYYY-MM-DD)')
    ap.add_argument('--force-cd', action='store_true',
                    help='always read all 7 Central Directories via HTTP Range even when HEAD headers match')
    ap.add_argument('--poll-only', action='store_true',
                    help='inspect HEAD + Central Directories and report deltas without fetching member XMLs')
    ap.add_argument('--json-report', default=None, help='optional file path to write the JSON check summary')
    args = ap.parse_args(argv)

    caps_filter = {c.strip().upper() for c in args.caps.split(',') if c.strip()} if args.caps else None
    out_dir = Path(args.out_sources).resolve() if args.out_sources else None
    report = run_sync(
        versions_path=Path(args.versions_json).resolve(),
        out_sources=out_dir,
        today=args.today,
        caps_filter=caps_filter,
        cutoff_date=args.cutoff_date,
        force_cd=args.force_cd,
        poll_only=args.poll_only,
    )
    rendered = json.dumps(report, indent=2, ensure_ascii=False)
    print(rendered)
    if args.json_report:
        Path(args.json_report).write_text(rendered + '\n', encoding='utf-8', newline='\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
