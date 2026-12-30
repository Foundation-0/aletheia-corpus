"""Reconstruct the five states from the grad head and frozen gains in a fresh interpreter."""
import sys, os
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import pilot_a2_stage1_v1_1 as p
from safetensors.numpy import load_file
p.require(os.environ["CUDA_VISIBLE_DEVICES"]=="", "CPU only")
d=p.read_json(p.ROOT/"decision.json")
replay=p.read_json(Path(__file__).with_name("measured.json"))
p.require(p.canonical(d)==p.canonical(dict(replay,seconds=d["seconds"],preregistration=p.preregistration())),
          "measured decision mismatch")
f=p.read_json(p.ROOT/"freeze.json",d["freeze_sha256"])
loaded=p.load_models(f)
grad=loaded[p.GRAD]
fixed=p.fixed_projection(p.byte_ids())
result={}
for name in ["cal",*p.CFG["selection_order"]]:
    receipt = None if name=="cal" else p.read_json(p.ROOT/(name+".json"),d["receipts_sha256"][name])
    path=p.feature_path(name)
    p.require(p.file_hash(path)==(f["calibration_sha256"] if receipt is None else receipt["features_sha256"]),"features")
    h=load_file(str(path))["hidden"].reshape(-1,p.M["hidden"])
    terms=p.readout_terms(h,fixed,grad["A"])
    for arm,cold in loaded.items():
        state=p.state_for(grad["A"],grad["B_folded"],f["models"][arm])
        expected=p.logits(terms,state["B_folded"])/state["temperature"]
        actual=p.logits(p.readout_terms(h,fixed,cold["A"]),cold["B_folded"])/cold["temperature"]
        p.finite(expected,actual)
        if receipt:
            p.require(p.digest(actual.astype("<f4",copy=False).tobytes())==receipt["logits_sha256"][arm],"logits hash")
        result.setdefault(p.FILES[arm],{})[name]=float(p.np.abs(expected-actual).max())
peak=max(max(r.values()) for r in result.values())
p.require(peak<=p.GATE["max_abs_diff"] and len(result)==5,"reload drift")
print(p.canonical(dict(status="PASS",decision_exact=True,heldout_logit_hashes=15,
                       max_abs_logit_diff=peak,by_file=result)))
