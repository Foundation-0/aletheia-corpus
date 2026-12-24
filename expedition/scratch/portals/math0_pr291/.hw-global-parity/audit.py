"""Compare Lean's loaded modules to each core import closure and its saved manifest."""
import os
from pathlib import Path
import re

root = 'HasseWeilGlobalParityDraft'
p = Path('..')
real = p / '.hw-realaxis'
zeros = p / '.hw-zeros'
parity = p / '.hw-parity'

def modules(path):
    lines = path.read_text().splitlines()
    assert all(m.startswith('OAI.') for m in lines) and len(lines) == len(set(lines)), path
    return set(lines)

loaded = modules(Path(root + '.oai'))
assert len(loaded) == 1378
graph = {}
for line in Path('imports.tsv').read_text().splitlines():
    mod, *imports = line.split('\t')
    graph[mod] = set(imports)

def closure(mod):
    todo, seen = [mod], set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(m for m in graph[name] if m.startswith(('OAI.', 'HasseWeil')))
    return {m for m in seen if m.startswith('OAI.')}

assert graph[root] - {'Init'} == {'HasseWeilParityDraft', 'HasseWeilRealAxisDraft'}
assert closure(root) == loaded
print(root, len(loaded), 'unique OAI imports in the reloaded environment')
for draft, folder in [('FEDraft', real), ('ParityDraft', parity), ('ZerosDraft', real),
                      ('RealAxisDraft', real)]:
    name = 'HasseWeil' + draft
    assert closure(name) == loaded == modules(folder / (name + '.oai')), name
    print(name, 'compiled closure and cached manifest both match all 1378 imports')
rat = modules(real / 'HasseWeilRat.oai')
assert rat == modules(zeros / 'HasseWeilRat.oai') == modules(parity / 'HasseWeilRat.oai')
assert len(rat) == 1405 and loaded < rat
assert not any(m.endswith(('.Energy.Analytic', '.HasOrder', '.WeakBSD')) for m in loaded)
print('0 outside the 1405 HasseWeilRat imports. No Energy.Analytic, HasOrder or WeakBSD.')

source = (p / (root + '.lean')).read_text()
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', source)
names = re.findall(r'^theorem (\w+)', source, re.M)
assert len(set(names)) == len(names) == 14
checks = Path('Signatures.lean').read_text()
assert names == re.findall(r'^#check \(@(\w+) E e hbsd\b', checks, re.M)
assert names == re.findall(r'^(\w+) E\b', Path('Signatures.log').read_text(), re.M)
assert 'All compiled declarations checked' in Path('CheckImports.log').read_text()
axs = re.sub(r',\s+', ', ', Path('Axioms.log').read_text()).splitlines()
assert axs == [f"'Math0.HasseWeilGlobalParity.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
print('13 requested signatures and cardinal-rank companion checked. All 14 axiom lists match exactly.')
oai = Path(os.environ['W']) / '.lake/packages/bsd-further/OAI/NumberTheory/BSD/WeakBSD.lean'
for name, file in [('WeakBSD', 'BSD'), ('HasMeromorphicContinuation', 'HasseWeil')]:
    pattern = rf'^def {name}\b.*\n +.*$'
    def statement(path):
        return re.search(pattern, path.read_text(), re.M)[0]
    assert statement(oai) == statement(p / 'scout_fc' / (file + '.lean')) == statement(Path('Signatures.lean'))
print('Both upstream definitions match the statements used in the Lean equivalence test.')
assert not Path(root + '.compile.log').read_text()
assert 'leanchecker RC=0' in Path(root + '.leanchecker.log').read_text()
print('Strict compilation produced no diagnostics. leanchecker RC=0.')
