"""Read the frozen study counts without changing the run or selecting any new models."""
from pathlib import Path
import sys,statistics as st
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import pilot_a2_stage1_v1_1 as p
import zoo_replay_a2_v1_1 as z
f=p.read_json(p.ROOT/"freeze.json")
study={k:p.read_json(p.ROOT/(k+".json")) for k in p.CFG["selection_order"]}
cs={k:p.contrasts(p.STUDIES[k],v["rows"]) for k,v in study.items()}
d,_=z.evaluate_studies(cs,*z.external_modules())
print("Counts only, pending measured replay")
print(d["outcome"],d["paired_joint_positive"])
for a,x in d["endpoints"].items():
    print(a,x["macro_gain"],x["TURTLE"],x["turtle_input"]["invariant_score"],x["lineage_status"],x["qualifying_lineages"])
    for k,v in cs.items():
        print(k,[(q,r["gain"],r["lower"],r["delta_false"],r["delta_coverage"]) for q,r in v["comparisons"][a].items()])
for ctrl,x in d["paired_macro_gains"].items():
    print(ctrl,"mean/SD",st.mean(x),st.stdev(x),"min/max",min(x),max(x),"wins",sum(v>0 for v in x))
def u(rows):
    return sum(c-2*w for c,w in rows)/16384
for a in [p.TREATMENT,p.UNIFORM,p.DET]:
    model_names=[n for n in f["models"] if n.startswith(a)]
    print(a)
    for k,r in study.items():
        pairs=[(u(r["shared_temperature_rows"][n]),u(r["rows"][n])) for n in model_names]
        print(k,st.mean(v[0] for v in pairs),st.mean(v[1] for v in pairs),st.mean(y-x for x,y in pairs))
    vals=[st.mean(u(r["rows"][n]) for r in study.values()) for n in model_names]
    print("macro",st.mean(vals),st.stdev(vals) if len(vals)>1 else 0)
    for n in model_names:
        if f["models"][n]["temperature"]!=1.5:
            print(n, f["models"][n]["temperature"],sum(round(16384*(u(r["rows"][n])-u(r["shared_temperature_rows"][n]))) for r in study.values()))
