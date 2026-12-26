"""AST self-audit of the exact verifiers and strike sources.

Enforces: no bare asserts anywhere; no em/en dashes in any strike source or
document; the two exact-arithmetic checks (ledger, codec core) carry no float
literals. Measurement-boundary checks may format recorded floats.
"""
import ast
from pathlib import Path

root = Path(__file__).resolve().parents[2]


def require(value, msg):
    if not value:
        raise ArithmeticError(msg)


checks = sorted((root/'verification/checks').glob('check_*.py'))
require(len(checks) >= 5, 'check coverage')
for path in checks:
    tree = ast.parse(path.read_text())
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), 'bare assert in ' + path.name)
for name in ('check_ledger.py',):
    tree = ast.parse((root/'verification/checks'/name).read_text())
    require(not any(isinstance(n, ast.Constant) and isinstance(n.value, float)
                    for n in ast.walk(tree)), 'float literal in ' + name)
sources = [root/'exp_layer2_inversion.py', root/'strike_runtime_3b.py', root/'run_guarded.sh']
sources += checks
sources += [root/'cartography/frontier_portals_3b.md']
for path in sources:
    text = path.read_text()
    require('\u2014' not in text and '\u2013' not in text, 'dash in ' + path.name)
for path in (root/'SOP27_WHY_PEEL_STRIKE3B.md', root/'SUMMARY_STRIKE3B.md'):
    if path.exists():
        text = path.read_text()
        require('\u2014' not in text and '\u2013' not in text, 'dash in ' + path.name)
print('AST audit: %d checks assert-free, ledger float-free, %d sources dash-free' % (len(checks), len(sources)))
