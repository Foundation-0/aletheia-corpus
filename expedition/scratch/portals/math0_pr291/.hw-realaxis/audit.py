from pathlib import Path
import os, re

modules = {}
for name in ["HasseWeilRat", "HasseWeilFEDraft", "HasseWeilZerosDraft", "HasseWeilRealAxisDraft"]:
    lines = Path(name + ".oai").read_text().splitlines()
    modules[name] = set(lines)
    assert len(lines) == len(modules[name])
    assert all(line.startswith('OAI.') for line in lines)
    print(name, len(lines), 'unique OAI modules')
    if name != "HasseWeilRealAxisDraft":
        assert modules[name] == set((Path(os.environ["Z"])/(name+".oai")).read_text().splitlines())
target = modules["HasseWeilRealAxisDraft"]
assert len(target) == 1378
assert target == modules["HasseWeilFEDraft"] == modules["HasseWeilZerosDraft"]
assert len(modules["HasseWeilRat"]) == 1405 and target < modules["HasseWeilRat"]
assert all("weakbsd" not in m.lower() for m in target)
print("Exact set match with FE and Zeros. No imports outside HasseWeilRat. No WeakBSD.")
source = Path("../HasseWeilRealAxisDraft.lean").read_text()
assert not re.search(r'\b(sorry|admit|axiom)\b',source)
names = re.findall(r'^theorem (\w+)', source, re.M)
assert len(set(names)) == len(names) == 16
assert names == re.findall(r'^#check \(@(\w+) E e :', Path("Signatures.lean").read_text(), re.M)
ax = set(re.sub(r",\s+", ", ", Path("Axioms.log").read_text()).splitlines())
assert ax == {f"'Math0.HasseWeilRealAxis.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names}
print("All 16 signatures and #print axioms outputs checked. No placeholders or additional axioms.")
