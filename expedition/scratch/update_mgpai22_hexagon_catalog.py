import json
from pathlib import Path

root = Path.home() / ".cache/aletheia-work/mgpai22_hexagon_reduced/math-sprint"
cat_path = root / "catalog.json"
data = json.loads(cat_path.read_text(encoding="utf-8"))

new_audits = [
    "HexagonForms.reduced_representatives",
    "HexagonForms.no_diag_mod_three",
    "HexagonForms.diag_nine_descent",
    "HexagonForms.bijection_reduced",
    "HexagonForms.identity_reduced",
    "_private.Audit.0.expanded_identity_reduced",
]

found = False
for row in data["results"]:
    if row.get("id") == "hexagon-forms":
        found = True
        audit_names = row["audit_names"]
        for name in new_audits:
            if name not in audit_names:
                audit_names.append(name)
        ra = row.setdefault("reduced_axioms", {})
        ra["HexagonForms.no_diag_mod_three"] = ["propext", "Quot.sound"]
        print("UPDATED_CATALOG_HEXAGON_FORMS audit_names=", len(audit_names), "reduced_axioms=", sorted(ra.keys()))
        break

if not found:
    raise RuntimeError("hexagon-forms entry not found in catalog.json")

cat_path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
