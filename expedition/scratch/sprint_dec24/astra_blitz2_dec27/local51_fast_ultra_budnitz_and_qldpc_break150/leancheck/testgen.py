import json
from pathlib import Path
from old import six, eight
print(Path("Pairs.lean").read_text())
print("namespace Pairs\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000")
for key, record in list(json.loads(Path("../deliverable/data/witnesses.json").read_text()).items())[:1]:
 w,p,*args = record["spec"]
 a,pi,h = ([[tuple(q) for q in row] for row in six(*args)],[(j+9)%18 for j in range(18)],[0]*18) if w == 6 else eight(*args)
 print(f"def {key} : Code := ⟨{p}, {list(zip(pi,h))}, {a}⟩")
 for field in ["X","Z","dualX","dualZ"]:
  print(f"def {key}_{field} : Row := {[divmod(q,p) for q in record[field]]}")
 d = len(record["X"])
 print(f"theorem {key}_certificate : {key}.certified {d} {key}_X {key}_Z := by")
 print(f"  apply Code.sound (dx := {key}_dualX) (dz := {key}_dualZ)")
 print("  decide +kernel")
 print(f"#print axioms {key}_certificate")
print("end Pairs")
