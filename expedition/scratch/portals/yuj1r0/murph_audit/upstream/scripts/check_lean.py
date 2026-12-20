"""Small source convention check in addition to Lean's dependency audit."""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parents[1]
modules = sorted((root / 'Formality').glob('*.lean'))
barrel = (root / 'Formality.lean').read_text()
missing = [m.stem for m in modules if f'import Formality.{m.stem}' not in barrel]
if missing:
    sys.exit('Modules missing from the project import file ' + ', '.join(missing))
public = 0
for path in modules + [root / 'Formality.lean', root / 'Audit.lean']:
    src = path.read_text()
    public += len(re.findall(r'^theorem\s', src, flags=re.M))
    for n, line in enumerate(src.splitlines(), 1):
        if re.search(r'\b(sorry|admit|sorryAx|native_decide)\b|^\s*(?:(?:private|protected)\s+)?axiom\b', line):
            sys.exit(f'{path.name} line {n} violates the no-placeholder source convention.')
print(f'{len(modules)} modules, {public} explicit public theorem declarations, source scan passed.')
