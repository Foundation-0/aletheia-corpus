from pathlib import Path
import json,hashlib,os,sys
slot=sys.argv[1]
r=Path("deliverable/results")
record=json.loads((r/(slot+".json")).read_text())
sel=json.loads((r/"selection.json").read_text())["result"]
work=Path(os.environ["WORK_CACHE_DIR"])
if slot=="M2+R":
    if sel["readout_selected"] or sel["best"]==slot: raise ValueError("eligible")
elif slot=="BEST":
    if not any(row["ppl"]>json.loads((r/"M2.json").read_text())[k]["ppl"] for k,row in record.items()):raise ValueError("keep")
else:raise ValueError("unknown")
for k,v in record.items():
    p=work/(slot+"_"+k+".logits")
    with p.open('rb') as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=v["sha256"]:raise ValueError("mismatch")
    print(slot,k,p.stat().st_size,"hash verified")
    p.unlink()
