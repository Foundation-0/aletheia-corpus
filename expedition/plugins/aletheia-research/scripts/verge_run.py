#!/usr/bin/env python3
"""Run an independently installed Foundation-0/verge checkout."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

CLONE = 'git clone https://github.com/Foundation-0/verge.git ~/Projects/verge'
M3 = 'verge/lean_motif_scanner.py'
M9 = 'verge/lean_axiom_pruner.py'


def resolve(explicit=None):
    selected = explicit or os.environ.get('VERGE_REPO')
    home = Path.home()
    candidates = [Path(selected).expanduser()] if selected else [home / 'Projects/verge', home / 'Projects/expedition/scratch/portals/verge_foundation0/pr28_mathlib', home / 'Projects/expedition/scratch/portals/verge_foundation0/repo']
    return next((p.resolve() for p in candidates if (p / 'verge/__init__.py').is_file() and (p / '.git').exists()), None)


def capabilities(repo):
    m3 = repo / M3
    source = m3.read_text(encoding='utf-8') if m3.is_file() else ''
    return {'m3_motif_scanner': m3.is_file(), 'm3_has_use_lake_env': '--use-lake-env' in source, 'm9_axiom_pruner': (repo / M9).is_file(), 'm13_lmi_lakatos': (repo / 'verge/lmi_lakatos.py').is_file() or (repo / 'verge/lean_lmi_lakatos.py').is_file()}


def git(repo, *args):
    p = subprocess.run(['git', '-C', str(repo), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False)
    return p.stdout.strip() if p.returncode == 0 else None


def self_test():
    with tempfile.TemporaryDirectory() as tmp:
        repo = Path(tmp) / 'fake'
        (repo / 'verge').mkdir(parents=True)
        (repo / '.git').mkdir()
        (repo / 'verge/__init__.py').write_text('', encoding='utf-8')
        (repo / M3).write_text('# --use-lake-env\nimport sys\nprint(repr(sys.argv[1:]))\nsys.exit(37)\n', encoding='utf-8')
        caps = capabilities(repo)
        if resolve(str(repo)) != repo.resolve() or not caps['m3_motif_scanner'] or not caps['m3_has_use_lake_env'] or caps['m9_axiom_pruner']:
            raise RuntimeError('capability detection failed')
        p = subprocess.run([sys.executable, '-I', '-B', __file__, '--verge-repo', str(repo / 'missing'), 'status'], capture_output=True, text=True, check=False)
        if p.returncode != 2 or CLONE not in p.stderr:
            raise RuntimeError('missing checkout did not fail closed')
        p = subprocess.run([sys.executable, '-I', '-B', __file__, '--verge-repo', str(repo), 'motif-scan', '--timeout', '17'], capture_output=True, text=True, check=False)
        if p.returncode != 37 or p.stdout.strip() != "['--timeout', '17']":
            raise RuntimeError('module forwarding failed')
        p = subprocess.run([sys.executable, '-I', '-B', __file__, '--verge-repo', str(repo), 'axiom-prune'], capture_output=True, text=True, check=False)
        if p.returncode != 2 or 'PR #27' not in p.stderr:
            raise RuntimeError('missing pruner did not fail closed')
        live = resolve()
        if live is not None:
            capabilities(live)
    print('self_test: PASS')
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verge-repo')
    parser.add_argument('--self-test', action='store_true')
    subs = parser.add_subparsers(dest='command')
    status = subs.add_parser('status')
    status.add_argument('--json', action='store_true')
    subs.add_parser('motif-scan', add_help=False)
    subs.add_parser('axiom-prune', add_help=False)
    args, rest = parser.parse_known_args()
    if args.self_test:
        if args.command or rest:
            parser.error('--self-test takes no command or extra arguments')
        return self_test()
    if not args.command:
        parser.error('choose a command')
    repo = resolve(args.verge_repo)
    if repo is None:
        print('Verge checkout not found; set --verge-repo or VERGE_REPO, or run: ' + CLONE, file=sys.stderr)
        return 2
    if args.command == 'status':
        if rest:
            parser.error('unrecognized arguments: ' + ' '.join(rest))
        data = {'repo_path': str(repo), 'branch': git(repo, 'branch', '--show-current'), 'head_sha': git(repo, 'rev-parse', 'HEAD'), 'capabilities': capabilities(repo)}
        print(json.dumps(data, sort_keys=True) if args.json else json.dumps(data, sort_keys=True, indent=2))
        return 0
    script = M3 if args.command == 'motif-scan' else M9
    if not (repo / script).is_file():
        print('Missing ' + script + '; use Verge PR #28 (m3) or PR #27 / feat/m9-v2-axiom-pruning (m9).', file=sys.stderr)
        return 2
    module = 'verge.lean_motif_scanner' if args.command == 'motif-scan' else 'verge.lean_axiom_pruner'
    code = 'import runpy,sys; sys.path.insert(0,sys.argv.pop(1)); runpy.run_module(sys.argv.pop(1),run_name="__main__")'
    return subprocess.call([sys.executable, '-I', '-B', '-c', code, str(repo), module, *rest])


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (OSError, UnicodeError, RuntimeError) as exc:
        print('verge_run: ' + str(exc), file=sys.stderr)
        sys.exit(2)
