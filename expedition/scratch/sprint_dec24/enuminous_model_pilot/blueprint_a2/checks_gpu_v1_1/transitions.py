"""Diagnostic only. Decompose changes to the frozen grad decisions on saved features."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import pilot_a2_stage1_v1_1 as p
from safetensors.numpy import load_file
np=p.np
f=p.read_json(p.ROOT/"freeze.json")
grad=p.load_models(f)[p.GRAD]
fixed=p.fixed_projection(p.byte_ids())
out={}
for k in p.CFG["selection_order"]:
    r=p.read_json(p.ROOT/(k+".json"))
    features=load_file(str(p.feature_path(k)))
    h=features["hidden"].reshape(-1,p.M["hidden"])
    terms=p.readout_terms(h,fixed,grad["A"])
    def states(arm):
        state=p.state_for(grad["A"],grad["B_folded"],f["models"][arm])
        raw=p.logits(terms,state["B_folded"])
        t=state["temperature"][0]
        p.require(p.digest((raw/t).astype("<f4").tobytes())==r["logits_sha256"][arm],"hash")
        c,w=p.decisions(raw,features["labels"].ravel(),t)
        p.require(p.counts_for_rows(raw,features["labels"],t).tolist()==r["rows"][arm],"row drift")
        return c.astype(int)+2*w
    ref=states(p.GRAD)
    out[k]={}
    for a in p.ENDPOINTS:
        ids=[n for n in f["models"] if n.startswith(a)]
        vals=[states(n) for n in ids]
        matrices=[np.bincount(3*ref+v,minlength=9).reshape(3,3) for v in vals]
        points=np.array([0,1,-2])
        shifts=sum((points[v]-points[ref]).reshape(128,128).sum(axis=1) for v in vals)
        out[k][a]=dict(mean_transitions=np.mean(matrices,axis=0).tolist(),points=float(shifts.sum()/len(ids)),
                       loss_rows=int((shifts<0).sum()),win_rows=int((shifts>0).sum()),tie_rows=int((shifts==0).sum()))
print(p.canonical(out))
