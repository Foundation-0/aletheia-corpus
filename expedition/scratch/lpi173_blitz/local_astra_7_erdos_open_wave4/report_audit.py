from pathlib import Path
import re
import sys

source = "\n".join(Path(f"{m}.lean").read_text(encoding="utf-8")
                   for m in ("Erdos700", "Examples700"))
public = ["Erdos700." + name for name in re.findall(r"^theorem (\S+)", source, re.M)]
reports = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(public) != 29 or len(reports) != len(public):
    raise SystemExit("Unexpected theorem count")
for name, line in zip(public, reports):
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    if not match or match[1] != name or not set(match[2].split(", ")) <= allowed:
        raise SystemExit(line)
print("Checked all 29 public theorem reports")
