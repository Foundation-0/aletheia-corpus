"""Run in the artifact root. Arguments are script paths, one group per script."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import ast, sys, hashlib, subprocess
out=Path('evidence')
def replay(file):
    file=Path(file)
    tree=ast.parse(file.read_bytes())
    nodes=list(ast.walk(tree))
    scans=dict(bare_assert=[n.lineno for n in nodes if isinstance(n,ast.Assert)],
        float_literal=[n.lineno for n in nodes if isinstance(n,ast.Constant) and isinstance(n.value,(float,complex))],
        true_division=[n.lineno for n in nodes if isinstance(n,(ast.BinOp,ast.AugAssign)) and isinstance(n.op,ast.Div)],
        float_ctor=[n.lineno for n in nodes if isinstance(n,ast.Name) and n.id=='float'],
        absolute_paths=[n.lineno for n in nodes if isinstance(n,ast.Constant) and isinstance(n.value,str) and n.value.startswith(('/','C:\\'))])
    results=[str(file),str(scans)]
    first=None
    for mode,opts in [('base','-I -B'),('opt','-I -O -B'),('warn','-I -B -W error')]:
        r=subprocess.run(['python3',*opts.split(),file.name],cwd=file.parent,capture_output=True)
        base=str(out/file.stem)+'.'+mode
        Path(base+'.out').write_bytes(r.stdout)
        Path(base+'.err').write_bytes(r.stderr)
        if first is None: first=r.stdout
        results.append(f'python3 {opts} {file.name} RC={r.returncode} bytes={len(r.stdout)} stdout_sha256={hashlib.sha256(r.stdout).hexdigest()} identical={first==r.stdout} stderr_bytes={len(r.stderr)}')
        if r.returncode or r.stderr or first!=r.stdout: raise ValueError(results,r.stderr)
    print(*results,sep='\n',flush=True)
    (out/(file.stem+'.replay')).write_text('\n'.join(results)+'\n')
with ThreadPoolExecutor(2) as pool: list(pool.map(replay,sys.argv[1:]))
