#!/usr/bin/env python3
"""Check the v3 release against the pinned proof archives, without rebuilding Lean."""
from pathlib import Path, PurePosixPath
import argparse
import csv
import hashlib
import io
import json
import tarfile

ROOT = Path(__file__).resolve().parent
V = ROOT / 'verification'
LOGS = ROOT / 'evidence'
NEW = LOGS / 'v3'
V3_SOURCES = '106a2c6ed24ad4d58595e85991d45403b3b57af8d0e35719351018b12dd2b17c'
V3_RECORDS = '511e84d3602d8d9d93ee69a37b1de89573eb31986d68bd27b4fb3ac88779852d'
COROLLARY_SOURCE = '5fd8a653eae2fe71063ba46a587eb13ce3261b3acda836909ba42d5dc20d6316'
COROLLARY_RECORDS = 'fd84d670cbae8567c74248578da143a75e8603790feb5e6c934d4e4c6392b8d9'
TEX_SOURCES = '56fbe832a1a13cf7d747bebc6a767b7a65cf28a92966687c4b5e4174b74b65d4'
PDF = 'c8fbaa80b1cd0e2b308d23439f15b1c812801891e92f4c7844ae4ac188b24ef9'
CORE = 'ba75643f96a709d88d08e6917b955b1c4ae789a6ca6e500b675fea6c6360f3ef'
FULL = 'fd609d50bd23beb43c667c243f368baf5334e0bf2450f0fed4b2fd7e7a5f5f6d'


def require(ok, what):
    if not ok:
        raise SystemExit(f'FAILED: {what}')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def ledger(raw):
    pairs = [s.split('  ', 1) for s in raw.decode().splitlines()]
    table = {p: h for h, p in pairs}
    require(len(pairs) == len(table), 'duplicate manifest path')
    return table


def unpack(blob, index='MANIFEST.sha256'):
    entries = {}
    with tarfile.open(fileobj=io.BytesIO(blob), mode='r:gz') as archive:
        for m in archive:
            name = PurePosixPath(m.name)
            require(m.isfile() and not name.is_absolute() and '..' not in name.parts
                    and str(name) == m.name and m.name not in entries, m.name)
            entries[m.name] = archive.extractfile(m).read()
    expected = ledger(entries[index])
    require({k: sha(b) for k, b in entries.items() if k != index} == expected, index)
    return entries


def archive(name, pin):
    blob = (V / name).read_bytes()
    require(sha(blob) == pin, name)
    return unpack(blob)


def sources(base, ext):
    files = {}

    def add(dest, raw):
        require(dest not in files, dest)
        files[dest] = sha(raw)

    for name, raw in base.items():
        if name.startswith('src/') and name.endswith('.lean'):
            _, group, rest = name.split('/', 2)
            folder = f'checks/{group}' if group in {'firstaudit1', 'lowaudit1'} else 'lean'
            add(f'{folder}/{rest}', raw)
        elif name.startswith('checker/') and name.endswith('.lean'):
            add('checks/' + name, raw)
    for name, raw in ext.items():
        if name.startswith(('proof/', 'src/')) and name.endswith('.lean'):
            first, rest = name.split('/', 1)
            folder = 'checks/relative' if first == 'proof' else 'checks/integration'
            if rest.startswith(('Goldberg/', 'GoldIntegration/')):
                folder = 'lean'
            add(f'{folder}/{rest}', raw)
    additions(files)
    actual = {p.relative_to(ROOT).as_posix(): sha(p.read_bytes())
              for d in ['lean', 'checks'] for p in (ROOT / d).rglob('*.lean')}
    require(len(files) == 3421 and actual == files, 'Lean tree differs from the exported sources')
    print('Exact source match for 3,390 production files and 31 separate checks.')


def read(path):
    return json.loads(path.read_bytes())


def records():
    for name, pin in [('base-logs', '569c10a763967073b81f06e447996266d3f518570d72ec3340e9af5f8fd06e4d'),
                      ('clean-logs', 'aafad6545ab026f26ab409bd3eb0d07a6a7f79c820fee0970085832901a5187c')]:
        d = LOGS / name
        raw = (d / 'MANIFEST.sha256').read_bytes()
        require(sha(raw) == pin, name)
        for path, digest in ledger(raw).items():
            require(sha((d / path).read_bytes()) == digest, path)
    d = LOGS / 'clean-logs'
    cases = read(d / 'cases.json')
    reexports = read(d / 'reexport.json')
    with (V / 'cases.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    require({row['case'] for row in rows} == set(cases) == set(reexports)
            and len(rows) == 9, 'case inventory')
    for row in rows:
        name = row['case']
        case = d / name
        hashes = {'proof.ndjson': row['proof'], 'negative.ndjson': row['corruption']}
        result = read(case / 'acceptance.json')
        ident = read(case / 'identity.json')
        require(result['hashes'] == ident['hashes'] == hashes
                and reexports[name] == row['proof'], name)
        require(ident['total'] == len(cases[name]) == int(row['roots']), name)
        stats = result['report']
        for key in ['roots', 'records', 'audit_reachable']:
            require(stats[key] == int(row[key]), (name, key))
        require(stats['axiom_mask'] == 7 and stats['axiom'] == 3 and
                result['summary']['audit_vs_package'] == result['summary']['uncached_vs_audit'] == 0
                and (case / 'report.txt').read_text().rstrip().endswith('MATCH'), name)
        kernel_records(case, hashes)
        if name in {'paper', 'positive'}:
            controls = read(case / 'substitutions.json')
            require(len(controls['rejected']) == 6 and 'duplicate' in controls['duplicate'], name)
    print('Matched nine proof and corruption pairs for Lean, Doppio and Nanoda.')



def pinned_ledger(path, pin, base):
    raw = path.read_bytes()
    require(sha(raw) == pin, path)
    table = ledger(raw)
    for k, h in table.items():
        p = base / k
        require(p.resolve() == p and p.is_relative_to(base) and sha(p.read_bytes()) == h, k)
    return table


def additions(files):
    require(len(files) == 2372, 'original source inventory')
    extra = pinned_ledger(V / 'v3-sources.sha256', V3_SOURCES, ROOT)
    require(len(extra) == 1048 and not (files.keys() & extra.keys()), 'v3 source inventory')
    library = ledger((NEW / 'continuum-sources.sha256').read_bytes())
    require(len(library) == 887, 'library inventory')
    expected = {'lean/' + k: h for k, h in library.items() if 'lean/' + k in extra}
    require(len(expected) == 863, 'imported library modules')
    for folder, count in [(NEW / 'v3a', 158), (NEW / 'v3b', 21), (NEW, 6)]:
        entries = ledger((folder / 'local-sources.sha256').read_bytes())
        require(len(entries) == count, folder)
        expected.update({'lean/' + k: h for k, h in entries.items()})
    require(expected == extra, 'v3 source correspondence')
    modules = {'lean/' + mod.replace('.', '/') + '.lean'
               for folder in (NEW / 'v3a', NEW / 'v3b', NEW)
               for mod in read(folder / 'coverage.json')['modules']}
    require(modules - files.keys() == extra.keys(), 'v3 imported module coverage')
    files.update(extra)
    files['checks/v3/Corollary243.lean'] = COROLLARY_SOURCE


def kernel_records(case, hashes):
    name = case.relative_to(LOGS)
    native = (case / 'native.txt').read_text()
    guest = (case / 'guest.txt').read_text().splitlines()
    require(guest[-1] == 'GUEST COMPLETE', name)
    require(set(hashes) == {'proof.ndjson', 'negative.ndjson'} and
            len(set(hashes.values())) == 2, name)
    for stream, digest in hashes.items():
        bad = int(stream == 'negative.ndjson')
        verdict = 'rejects' if bad else 'accepts'
        require(f'{stream} {digest} {bad} Lean default kernel {verdict}' in native, name)
        require(f'{digest}  /proofs/{stream}' in guest, name)
        trials = [x.split()[2:4] for x in guest if x.startswith(f'TRIAL /proofs/{stream} ')]
        require(trials == [[str(i), str(bad)] for i in (1, 2, 3)], (name, 'guest'))
        n = read(case / (stream + '.nanoda.json'))
        require(n['sha256'] == digest and n['code'] == (101 if bad else 0), (name, 'Nanoda'))
        require('self.def_eq' in n['stderr'] if bad else 'with no errors' in n['stdout'], name)


def v3_case(case, roots, result):
    stats = result['report']
    summary = result['summary']
    require((case / 'roots.txt').read_text().splitlines() == roots, case)
    require(len(roots) == len(set(roots)) == stats['roots'] > 0, case)
    require(stats['axiom'] == 3 and stats['axiom_mask'] == 7
            and summary['uncached_vs_audit'] == summary['audit_vs_package'] == 0, case)
    lines = (case / 'report.txt').read_text().splitlines()
    require(lines[-1] == 'MATCH' and all(f'{k} {v}' in lines for k, v in stats.items()), case)
    with (case / 'live/roots.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    require([r['name'] for r in rows] == roots and
            all(r['uncached'] == r['audit'] == r['package'] for r in rows), case)
    kernel_records(case, result['hashes'])


def v3_records():
    files = pinned_ledger(NEW / 'MANIFEST.sha256', V3_RECORDS, NEW)
    require(len(files) == 241, 'v3 evidence inventory')
    for folder, size in [(NEW / 'v3a', 8), (NEW / 'v3b', 4), (NEW, 2)]:
        selections = read(folder / 'cases.json')
        validation = read(folder / 'validation.json')
        coverage = read(folder / 'coverage.json')
        require(len(selections) == size and selections.keys() == validation.keys(), folder)
        for name, roots in selections.items():
            case = folder / name
            ident = read(case / 'identity.json')
            result = read(case / 'acceptance.json')
            require(result == validation[name] and result['hashes'] == ident['hashes'], case)
            require(ident['root'] == roots[0] and ident['total'] == len(roots), case)
            require(ident['selection'] == sha((case / 'roots.txt').read_bytes()) and
                    ident['coverage'] == sha((folder / 'coverage.json').read_bytes()), case)
            require(result['membership']['records'] == result['report']['records'] and
                    result['membership']['reached'] == result['report']['audit_reachable'], case)
            for root in roots:
                require(set(coverage['axioms'][root]) <= {'propext', 'Classical.choice', 'Quot.sound'}, root)
            v3_case(case, roots, result)
        controls = read(folder / 'paper/substitutions.json')
        require(len(controls['rejected']) == 6 and 'duplicate' in controls['duplicate'], folder)
    root = 'V3Becker.with_opening'
    require(selections['paper'] == [root] and coverage['visited'][root] == [1, 33771], root)
    route = set(coverage['reach'][root])
    require({'VerificationMaster.result', 'V3Main.combined', 'V3Main.strict_on_pair',
             'V3Becker.Blocks.abstract_positive'} <= route, 'joint theorem on original witnesses')
    require(not route.intersection({'V3Transfer.BeckerLowerBound', 'V3Transfer.invariant_from_becker'}),
            'external lower-bound dependency')
    require(validation['paper']['hashes'] == validation['aggregate']['hashes'], 'final export identity')
    print('Matched the 14 v3 selections, live checks and three-kernel verdicts.')
    case = LOGS / 'corollary243'
    pinned_ledger(case / 'MANIFEST.sha256', COROLLARY_RECORDS, case)
    cor = read(case / 'acceptance.json')
    require(cor['source'] == COROLLARY_SOURCE and cor['target'] == 'F5Check.corollary243', case)
    v3_case(case, [cor['target']], cor)
    print('Matched the separate three-kernel proof and corruption for Corollary 24.3.')


def paper():
    files = pinned_ledger(V / 'paper.sha256', TEX_SOURCES, ROOT)
    require(len(files) == 22 and sha((ROOT / 'paper/determinacy.pdf').read_bytes()) == PDF, 'paper')
    print('Matched the manuscript sources and the 101-page PDF.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--unpack', type=Path, help='write checked replay kits to a new directory')
    args = parser.parse_args()
    for rel, digest in ledger((ROOT / 'SOURCES.sha256').read_bytes()).items():
        require(sha((ROOT / rel).read_bytes()) == digest, rel)
    core = archive('core.tar.gz', CORE)
    ext = archive('goldberg-full.tar.gz', FULL)
    base = unpack(core['sources.tar.gz'], 'SHA256SUMS')
    sources(base, ext)
    records()
    paper()
    v3_records()
    if args.unpack:
        args.unpack.mkdir(parents=True, exist_ok=False)
        for label, files in [('core', core), ('full', ext)]:
            for name, raw in files.items():
                p = args.unpack / label / name
                p.parent.mkdir(exist_ok=True, parents=True)
                p.write_bytes(raw)
        print('Replay inputs extracted under', args.unpack)
    print('Release data verified. For fresh kernel replay see BUILDING.md.')


if __name__ == '__main__':
    main()
