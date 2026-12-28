"""Keep raw numbers and stage fields intact. Standardise the public board label."""
from pathlib import Path
import json
root=Path("deliverable/results")
for path in sorted(root.glob("*.nvml.json")):
    data=json.loads(path.read_text())
    if "board" in data:
        if data["capability"]!=[8,6] or data["board"] not in {"Laptop GPU, SM 86","NVIDIA GeForce RTX 3080 Laptop GPU"}:
            raise ValueError(path)
        data["board"]="Laptop GPU, SM 86"
        path.write_text(json.dumps(data,indent=2,allow_nan=False)+"\n")
    raw=path.with_name(path.name.replace(".nvml.json",".json"))
    if raw.stat().st_size>40000:
        obj=json.loads(raw.read_text())
        small=json.dumps(obj,separators=(",",":"),allow_nan=False)+"\n"
        if obj!=json.loads(small):raise ValueError(raw)
        raw.write_text(small)
