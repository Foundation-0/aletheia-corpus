import hashlib
import json
from pathlib import Path

root = Path.home() / ".cache/aletheia-work/mgpai22_hexagon_reduced/math-sprint"
lean_report = json.loads((Path.home() / "Projects/expedition/scratch/mgpai22_hex_lean_report.json").read_text(encoding="utf-8"))
ver_path = root / "verification.json"
ver_data = json.loads(ver_path.read_text(encoding="utf-8"))
ver_data["results"]["hexagon-forms"]["lean"] = lean_report["results"]["hexagon-forms"]["lean"]
ver_path.write_text(json.dumps(ver_data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

sha_path = root / "SHA256SUMS"
existing_lines = [line.strip() for line in sha_path.read_text(encoding="utf-8").splitlines() if line.strip()]
rel_paths = set()
for line in existing_lines:
    parts = line.split("  ", 1)
    if len(parts) == 2:
        rel_paths.add(parts[1])
rel_paths.add("results/hexagon-forms/lean/HexagonForms/Reduced.lean")

out_lines = []
for rel in sorted(rel_paths):
    p = root / rel
    if not p.is_file():
        raise FileNotFoundError(f"Missing file listed in SHA256SUMS: {rel}")
    h = hashlib.sha256(p.read_bytes()).hexdigest()
    out_lines.append(f"{h}  {rel}")

sha_path.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
print(f"UPDATED verification.json + SHA256SUMS ({len(out_lines)} entries)")
