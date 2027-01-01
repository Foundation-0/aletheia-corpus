#!/usr/bin/env python3
"""Check a leanexport proof with a separate Lean type checker."""
from pathlib import Path
import argparse, hashlib, json, os, subprocess, tempfile

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checker', choices=['nanoda_bin','leanchecker-paranoid','lean4lean','con-ron','con-leche'])
    parser.add_argument('export', type=Path)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--bin', type=Path)
    parser.add_argument('--print-decl', action='append', default=[],
        help='Ask nanoda to print a named declaration as well')
    args = parser.parse_args()
    p = args.export.resolve(strict=True)
    bindir = args.bin or Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin'
    exe = bindir / args.checker
    if not exe.is_file():
        raise SystemExit(f'{exe.name} unavailable in {bindir}')
    if args.jobs < 1:
        raise SystemExit('use a positive job count')
    sha = hashlib.sha256()
    with p.open('rb') as f:
        for block in iter(lambda: f.read(1<<20), b''):
            sha.update(block)
    print(f'{args.checker}  {p.name}  {p.stat().st_size} bytes  SHA256 {sha.hexdigest()}', flush=True)
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs), RAYON_NUM_THREADS=str(args.jobs))
    with tempfile.TemporaryDirectory() as tmp:
        if args.checker == 'nanoda_bin':
            config = Path(tmp)/'check.json'
            settings = dict(export_file_path=str(p), use_stdin=False,
                permitted_axioms=['propext','Classical.choice','Quot.sound'],
                unpermitted_axiom_hard_error=True, nat_extension=True,
                string_extension=True, print_success_message=True,
                pp_to_stdout=True, pp_declars=args.print_decl, pp_options={'proofs':False})
            config.write_text(json.dumps(settings),encoding='utf-8')
            opts = [config]
        elif args.checker == 'leanchecker-paranoid':
            opts = ['--from-export',p]
        elif args.checker == 'lean4lean':
            opts = ['--import',p]
        else:
            opts = ['--verified',f'--jobs={args.jobs}','--progress=5000',p]
        result = subprocess.run([exe,*opts],env=env)
        print(f'{args.checker} returned {result.returncode}',flush=True)
        raise SystemExit(result.returncode)
if __name__=='__main__':
    main()

