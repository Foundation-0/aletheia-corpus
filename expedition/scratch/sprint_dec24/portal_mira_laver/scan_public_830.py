import collections
import gzip
import io
import json
import re
import subprocess
import tarfile
import zipfile
from pathlib import Path
from urllib.parse import urlsplit

ROOT = Path.cwd()
TARGET = re.compile(rb'laver|maximal[-_ ]{0,2}masks?|left[-_ ]{0,2}self[-_ ]{0,2}distribut|ordinary.{0,20}inverse.{0,10}limit|full.{0,10}second[- ]order arithmetic', re.I)
FLAGS = re.compile(rb'(?<![a-zA-Z0-9_])(?:sorry(?:Ax)?|admit(?:ted)?|axioms?|unsafe|opaque|native_decide|ofReduceBool|run_tac|bypassKernel|trustCompiler|Axiom|Parameter|Admitted|Abort|Unsound|Skip_Proof|sorry_goal)(?![a-zA-Z0-9_])|lean\.trustCompiler|#print\s+axioms|\b(?:False|false)\s*(?:->|\xe2\x86\x92)|:\s*(?:True|true)\s*(?::=|\.)|\(\s*\w+\s*:\s*False\s*\)|\bvacu\w*|\b(?:trivial|True)\s*:=\s*(?:True\.intro|by\s+trivial)', re.I)
URL = re.compile(rb'https?://[^\s\x00-\x20<>"\x27\x60{}\\\[\]]+')
FORMAL = {'.lean', '.v', '.vo', '.isabelle', '.thy', '.agda', '.idr', '.smt2', '.sml', '.hol', '.pvs', '.ml', '.py', '.rkt', '.g', '.cpp', '.c', '.rs'}
LEAN_COQ = {'.lean', '.v', '.thy'}
LICENSE = re.compile(rb'SPDX-License-Identifier|Licensed under|Apache License|Permission is hereby granted|Copyright \(c\)|Creative Commons', re.I)

def read_git(repo, inventory):
    with (ROOT / f'work/{repo}.want').open('rb') as wanted:
        with subprocess.Popen(['git', f'--git-dir=work/{repo}.full.git', 'cat-file', '--batch'],
                              stdin=wanted, stdout=subprocess.PIPE) as process:
            for oid, paths in sorted(inventory.items()):
                header = process.stdout.readline().split()
                if len(header) != 3 or header[0].decode() != oid or header[1] != b'blob':
                    raise RuntimeError(f'{repo}: expected blob {oid}, got {header!r}')
                data = process.stdout.read(int(header[2]))
                if process.stdout.read(1) != b'\n':
                    raise RuntimeError(f'{repo}: broken framing for {oid}')
                yield oid, paths, data
            if process.wait():
                raise RuntimeError(f'{repo}: git cat-file failed')

def source_suffix(path):
    if path.endswith(('.lean.in', '.lean.src')):
        return '.lean'
    if path.endswith(('.v.in', '.v.src')):
        return '.v'
    return Path(path).suffix.lower()


def check_text(repo, oid, paths, content, streams, counters, urls, kind):
    counters[kind] += 1
    tool_source = any(source_suffix(path) in FORMAL for path in paths)
    license_source = any(source_suffix(path) in LEAN_COQ or Path(path).name.lower().startswith(('license','copying','notice')) for path in paths)
    for line_no, line in enumerate(content.splitlines(), 1):
        if TARGET.search(line):
            write(streams['target_hits'], repo, oid, paths, line_no)
            counters['target_lines'] += 1
        if tool_source:
            match = FLAGS.search(line)
            if match:
                write(streams['formal_flags'], repo, oid, paths, line_no,
                      flags=sorted({token.group().decode(errors='replace').lower() for token in FLAGS.finditer(line)}))
                counters['flag_lines'] += 1
        if license_source and LICENSE.search(line):
            write(streams['licenses'], repo, oid, paths, line_no, line)
            counters['license_lines'] += 1
        for match in URL.finditer(line):
            value = match.group().decode('utf-8', errors='replace').rstrip('.,;):!?')
            try:
                host = urlsplit(value).hostname
            except ValueError:
                continue
            if not host or '.' not in host:
                continue
            urls[value][(repo, min(paths))] += 1

def write(stream, repo, oid, paths, line_no, line=None, **extra):
    record = dict(repo=repo, oid=oid, paths=sorted(paths), line=line_no, **extra)
    if line is not None:
        record['text'] = line.decode('utf-8', errors='replace').strip()[:500]
    stream.write(json.dumps(record, ensure_ascii=False) + '\n')

def check_payload(repo, oid, paths, data, streams, counters, urls, *, nested=False, parts=None):
    suffixes = {source_suffix(p) for p in paths}
    if not nested and parts is not None and suffixes & {'.part1','.part2'}:
        parts.append((oid, paths, data))
        return
    if data.startswith(b'%PDF-'):
        run = subprocess.run(['pdftotext', '-layout', '-', '-'], input=data, capture_output=True, check=False)
        if run.returncode or not run.stdout.strip():
            counters['pdf_extraction_error'] += 1
            write(streams['exceptions'], repo, oid, paths, 0, run.stderr or b'no extractable text')
        else:
            check_text(repo, oid, paths, run.stdout, streams, counters, urls, 'pdf_text')
        return
    if not nested and data.startswith(b'PK\x03\x04'):
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            for member in archive.infolist():
                if not member.is_dir():
                    member_paths = {f'{path}!{member.filename}': refs for path, refs in paths.items()}
                    check_payload(repo, oid, member_paths, archive.read(member), streams, counters, urls, nested=True)
        counters['zip_archive'] += 1
        return
    if not nested and data.startswith(b'\x1f\x8b'):
        unpacked = gzip.decompress(data)
        if len(unpacked) >= 512 and unpacked[257:262] == b'ustar':
            with tarfile.open(fileobj=io.BytesIO(unpacked), mode='r:') as archive:
                for member in archive:
                    if member.isfile():
                        member_paths = {f'{path}!{member.name}': refs for path, refs in paths.items()}
                        check_payload(repo, oid, member_paths, archive.extractfile(member).read(), streams, counters, urls, nested=True)
            counters['tar_archive'] += 1
        else:
            counters['gzip_payload'] += 1
            member_paths = {path.removesuffix('.gz'): refs for path, refs in paths.items()}
            check_payload(repo, oid, member_paths, unpacked, streams, counters, urls, nested=True)
        return
    if data.startswith(b'version https://git-lfs.github.com/spec/v1'):
        counters['lfs_pointer'] += 1
        write(streams['exceptions'], repo, oid, paths, 0, b'LFS pointer only')
        return
    if b'\0' in data[:8192]:
        counters['binary_inventory_only'] += 1
        write(streams['exceptions'], repo, oid, paths, 0, b'binary payload inventoried by object id')
        return
    if suffixes & FORMAL:
        counters['formal_or_script'] += 1
    if suffixes & LEAN_COQ:
        counters['proof_source'] += 1
    counter = 'archive_text' if nested else 'tree_text'
    check_text(repo, oid, paths, data, streams, counters, urls, counter)

def main():
    stats = {}
    urls = collections.defaultdict(collections.Counter)
    names = ('target_hits','formal_flags','licenses','exceptions')
    streams = {name: Path(f'raw/{name}_830.jsonl').open('w', encoding='utf-8') for name in names}
    for repo in ('math','busycoq','factorio'):
        manifest = json.loads(Path(f'work/{repo}.objects.json').read_text())
        inventory = manifest['paths_by_hash']
        counters = collections.Counter()
        parts = []
        for oid, paths, data in read_git(repo, inventory):
            counters['git_blobs'] += 1
            counters['git_blob_bytes'] += len(data)
            check_payload(repo, oid, paths, data, streams, counters, urls, parts=parts)
        split = collections.defaultdict(dict)
        for oid, paths, data in parts:
            for path, refs in paths.items():
                for ref in refs:
                    base, part = path.rsplit('.',1)
                    split[(base,ref)][part] = (oid,data)
        completed = set()
        for (base, ref), chunks in sorted(split.items()):
            if set(chunks) != {'part1','part2'}:
                raise RuntimeError(f'incomplete packet: {base} {ref}')
            first, second = chunks['part1'], chunks['part2']
            identifier = f'{first[0]}+{second[0]}'
            if identifier not in completed:
                same_refs = [r for (p,r), s in split.items() if p == base and s['part1'][0] == first[0] and s['part2'][0] == second[0]]
                check_payload(repo, identifier, {base:sorted(same_refs)}, first[1]+second[1], streams, counters, urls)
                completed.add(identifier)
        stats[repo] = {'refs':manifest['refs'],'files_by_ref':manifest['counts'],'gitlinks':manifest['special'],
                       'counters': dict(counters)}
        Path(f'raw/{repo}.file_inventory.json').write_text(json.dumps(inventory, ensure_ascii=False, sort_keys=True) + '\n')
        print(repo, dict(counters), flush=True)
    for stream in streams.values():
        stream.close()
    stats['outbound_unique_urls'] = len(urls)
    stats['outbound_domains'] = dict(collections.Counter(urlsplit(url).hostname for url in urls))
    Path('raw/scan_stats_830.json').write_text(json.dumps(stats, sort_keys=True, indent=2) + '\n')
    with Path('raw/outbound_830.jsonl').open('w', encoding='utf-8') as output:
        for url, references in sorted(urls.items()):
            output.write(json.dumps({'url':url,'references':[(*source, count) for source,count in sorted(references.items())]}, ensure_ascii=False) + '\n')

if __name__ == '__main__':
    main()
