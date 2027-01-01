#!/usr/bin/env python3
"""Run after building Erdos1183.Universal, under lake env. Uses Python 3.9+.

Verifies the problem statements, consequences and kernel replay. Optional
export checkers are separate programs. All intermediate files are local.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
TARGETS = ['Erdos1183.' + t for t in
           'erdos_1183.parts.i explicit_order one_rank_colouring'.split()]
REPLAY = ['Erdos1183.' + t for t in
          'World.Trial.extra World.Trial.far World.Trial.full_checks World.Trial.short_checks World.Trial.grid World.Trial.tests World.row_ready World.all_trials World.ready_for_trials linear_words linear_upper double_f erdos_1183.parts.i explicit_order Explicit.agrees Explicit.zero World.certified_words_of_price Tree.balanced_origin Tree.Certified.prefix uniform_prefixes Tree.one_word universal_words one_rank_colouring'.split()]
BONUS = """
StatementReview.direct StatementReview.literal
OriginalReview.prescribed OriginalReview.at_least
FurtherChecks.eventual FurtherChecks.support FurtherChecks.intervals FurtherChecks.paired
Erdos1183.Paired.sharp_families Erdos1183.Paired.least_coefficient
Erdos1183.Paired.optimum_limit Erdos1183.Paired.universal_optimal
EndpointReview.resolution EndpointReview.minimax
BlockReview.embedding BlockReview.realize BlockReview.rank_iff_word
IntervalReview.least_prefix_cost IntervalReview.weighted IntervalReview.linear_iff_local IntervalReview.optimal_local
""".split()
MODULES = {
    'StatementReview': REPLAY + [name for name in BONUS if name.startswith('StatementReview.')],
    'Corollaries': [name for name in BONUS if name.startswith('FurtherChecks.')],
    'Original': ['OriginalReview.exact_chain','OriginalReview.comparison'] +
                [name for name in BONUS if name.startswith('OriginalReview.')],
    'Paired': [name for name in BONUS if name.startswith('Erdos1183.Paired.')],
    'Endpoints': [name for name in BONUS if name.startswith('EndpointReview.')],
    'Blocks': [name for name in BONUS if name.startswith('BlockReview.')],
    'Intervals': [name for name in BONUS if name.startswith('IntervalReview.')]
}
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def run(cmd, env, out=None, expect_decl=None):
    cmd = list(map(str, cmd))
    print('Running', shlex.join(cmd), flush=True)
    if out is not None:
        with out.open('xb') as fp:
            subprocess.run(cmd, env=env, stdout=fp, check=True)
    elif expect_decl is not None:
        proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        data = proc.stdout.decode('utf-8', errors='replace')
        print(data, end='', flush=True)
        proc.check_returncode()
        rows = re.findall(r"^'(.*?)' depends on axioms: \[([^\]]*)\]", data, re.M)
        if sorted(n for n, _ in rows) != sorted(expect_decl) or 'sorryAx' in data:
            sys.exit(f'Unexpected targets or contents of axiom reports ({len(rows)})')
        for name, params in rows:
            if set(params.split(', ')) != ALLOWED:
                sys.exit(f'Unexpected axioms for {name!r}: {params}')
    else:
        subprocess.run(cmd, env=env, check=True)


def integrity():
    manifest = ROOT/'SHA256SUMS'
    if not manifest.exists():
        sys.exit('No SHA256SUMS. Run integrity checking from the unpacked release.')
    seen = set()
    for line in manifest.read_text(encoding='utf-8').splitlines():
        sha, name = line.split('  ', 1)
        p = ROOT/name
        if not re.fullmatch('[a-f0-9]{64}',sha) or Path(name).is_absolute() or '..' in Path(name).parts:
            sys.exit(f'Malformed entry: {name!r}')
        if not p.is_file() or p.is_symlink() or ROOT not in p.resolve().parents or name in seen:
            sys.exit(f'Bad entry or missing file: {name!r}')
        if hashlib.sha256(p.read_bytes()).hexdigest() != sha:
            sys.exit(f'Changed file: {name}')
        seen.add(name)
    src = {p.relative_to(ROOT).as_posix() for d in ('Erdos1183','validation')
           for p in (ROOT/d).rglob('*') if p.is_file() and p.suffix in {'.py','.lean'}}
    required = {'Erdos1183.lean','lakefile.toml','lake-manifest.json','lean-toolchain','README.md'}
    if len(list((ROOT/'Erdos1183').rglob('*.lean'))) != 1437 or (src|required)-seen:
        sys.exit('Incomplete source manifest')
    print('Verified SHA256SUMS for',len(seen),'files.',flush=True)


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('--integrity-only',action='store_true')
    a.add_argument('--out',type=Path,help='New, empty directory for objects and exports')
    a.add_argument('--jobs',type=int,default=2)
    a.add_argument('--skip-replay',action='store_true',help='Only if running KernelReview separately')
    a.add_argument('--fresh',action='store_true',help='Also replay dependencies via leanchecker')
    a.add_argument('--export',choices=['main','extended','both'],help='Export transitive proof terms')
    a.add_argument('--checker',action='append',choices=['nanoda_bin','lean4lean','leanchecker-paranoid'])
    a.add_argument('--bin',type=Path,help='Directory containing the optional independent checkers')
    args=a.parse_args()
    os.chdir(ROOT)
    if args.integrity_only:
        integrity()
        return
    if args.jobs < 1:
        sys.exit('Please use a positive number of jobs.')
    if args.checker and not args.export:
        sys.exit('Pass --export main, --export extended or --export both')
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs))
    if not env.get('LEAN_PATH'):
        sys.exit('Please run via lake env after building Erdos1183.Universal')
    if not args.out:
        parent = ROOT/'.lake'/'validation'
        parent.mkdir(parents=True,exist_ok=True)
        out = Path(tempfile.mkdtemp(prefix='run-',dir=parent))
    else:
        out = args.out.resolve()
        out.mkdir(parents=True,exist_ok=True)
        if any(out.iterdir()):
            sys.exit('Please choose a fresh output directory.')
    print('Validation directory',out,flush=True)
    (out/'validation').mkdir()
    env['LEAN_PATH'] = str(out) + os.pathsep + env['LEAN_PATH']
    lean = ['lean', '-j'+str(args.jobs)]
    prefix = Path(subprocess.check_output(['lean','--print-prefix'],env=env,text=True).strip())
    run(['lean','--version'],env)
    for name,names in MODULES.items():
        f = Path('validation')/(name+'.lean')
        obj = out/f.with_suffix('.olean')
        run([*lean,'-o',obj,f],env,expect_decl=names)
    run([*lean,'-o',out/'validation'/'All.olean','validation/All.lean'],env)
    if not args.skip_replay:
        run([*lean,'--run','validation/KernelReview.lean','Erdos1183.Universal',*REPLAY],env)
    if args.fresh:
        run([prefix/'bin'/'leanchecker','--fresh','Erdos1183.Universal'],env)
    for kind, module, needed in [('main','Erdos1183.Universal',TARGETS),
                                 ('extended','validation.All',TARGETS+BONUS)]:
        if args.export not in (kind,'both'):
            continue
        export=out/(kind+'.ndjson')
        run([prefix/'bin'/'leanexport',module,'--',*needed],env,out=export)
        inspect=[sys.executable,'validation/inspect_export.py',export]
        for name in needed:
            inspect += ['--need',name]
        run(inspect,env)
        for checker in args.checker or ():
            cmd=[sys.executable,'validation/external.py',checker,export,'--jobs',args.jobs]
            if args.bin:
                cmd += ['--bin',args.bin]
            if checker=='nanoda_bin':
                for name in needed:
                    cmd+=['--print-decl',name]
            run(cmd,env)
    print('All requested checks completed successfully.',flush=True)


if __name__ == '__main__':
    main()

