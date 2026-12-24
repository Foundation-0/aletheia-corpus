"""Compare three interpreters' outputs and check the exact Python core."""
import ast
import hashlib
import subprocess
import sys
from pathlib import Path

out = Path(__file__).resolve().parent
for name in sys.argv[1:]:
    p = Path(name).resolve()
    tree = ast.parse(p.read_text())
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert) or (isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))) or (isinstance(node, ast.Name) and node.id in ('float', 'complex')):
            raise ValueError((p, node.lineno))
    runs = [subprocess.check_output([sys.executable, '-I', '-B', *args, str(p)], cwd=p.parent)
            for args in ([], ['-O'], ['-W', 'error'])]
    if len(set(runs)) != 1:
        raise ValueError(p)
    (out / (p.stem + '.out')).write_bytes(runs[0])
    print(p.name, '3/3', hashlib.sha256(runs[0]).hexdigest())
