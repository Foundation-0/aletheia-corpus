import json
from pathlib import Path

diff = json.loads(Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json").read_text())
print("=== UPDATED VERSIONS (4) ===")
print(json.dumps(diff["updated_versions"], indent=2))

print("\n=== ENTRY.JSON FIELDS FOR 5 SELECTED ===")
for sub in sorted(Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_pulse2_texts").iterdir()):
    if not sub.is_dir():
        continue
    ej = json.loads((sub / "entry.json").read_text())
    print(f"--- {sub.name} ---")
    print("  keys:", list(ej.keys()))
    print("  id:", ej.get("id"), "v:", ej.get("version"), "first_reg:", ej.get("first_registered_on"), "submitted:", ej.get("submitted_at"))
    print("  source:", ej.get("source"))
    print("  license:", ej.get("license"), "trust:", ej.get("trust"))
    frm = ej.get("formalization", {})
    print("  toolchain:", frm.get("lean_toolchain"), "axioms:", frm.get("permitted_axioms"))
    print("  classification:", ej.get("classification"))
    ver = ej.get("verification", {})
    print("  verification keys:", list(ver.keys()))
    if isinstance(ver.get("checkers"), list):
        print("  checkers:", [(c.get("name"), c.get("status") or c.get("outcome")) for c in ver["checkers"]])
    elif "checks" in ver:
        print("  checks:", ver["checks"])
    else:
        print("  ver:", json.dumps(ver)[:300])
