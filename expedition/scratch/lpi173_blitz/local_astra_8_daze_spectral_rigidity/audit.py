import re
import sys
from pathlib import Path

work = Path(sys.argv[1])
modules = sys.argv[2:]
allowed = {"propext", "Classical.choice", "Quot.sound"}
if set(modules) != {p.stem for p in Path(".").glob("*.lean")}:
    raise SystemExit("Module list disagrees with sources")
count = 0
for mod in modules:
    body = Path(mod + ".lean").read_text()
    names = [mod+"."+x for x in re.findall(r"^theorem (\w+)", body, re.M)]
    commands = re.findall(r"^#print axioms (\S+)$", body, re.M)
    found = []
    for line in (work / (mod+".axioms")).read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if not m or set(m[2].split(", ")) - allowed:
            raise SystemExit(line)
        found.append(m[1])
    if not names or names != commands or found != names:
        raise SystemExit("Incomplete theorem audit for " + mod)
    count += len(names)
print("Audited", count, "theorems across", len(modules), "modules")
