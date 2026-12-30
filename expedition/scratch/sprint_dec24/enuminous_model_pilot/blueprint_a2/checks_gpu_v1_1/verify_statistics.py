"""Cross-check the measured contrasts from row counts with resampling multiplicities."""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import pilot_a2_stage1_v1_1 as p
import numpy as np
d=p.read_json(p.ROOT/"decision.json")
diffs={q:np.zeros(20,dtype=np.int64) for q in (p.GRAD,p.UNIFORM)}
for name,lock in p.STUDIES.items():
    r=p.read_json(p.ROOT/(name+".json"))["rows"]
    a={arm:np.array([r[f"{arm}_{j:02d}"] for j in range(20)]) if arm in (p.TREATMENT,p.UNIFORM)
       else np.repeat([r[arm]],20,axis=0) for arm in (*p.ENDPOINTS,*p.COMPARATORS)}
    study=d["studies"][name]
    indices=np.random.Generator(np.random.PCG64(lock["seed"])).integers(128,size=(2000,128))
    multiplicity=np.array([np.bincount(x,minlength=128) for x in indices])
    for arm,values in a.items():
        p.require(values.shape==(20,128,2),"shape")
        c,w=map(int,values.sum(axis=(0,1)))
        den=327680
        p.require(study["metrics"][arm]==dict(utility=(c-2*w)/den,coverage=(c+w)/den,false=w/den),"metrics")
    for arm in p.ENDPOINTS:
        for control in p.COMPARATORS:
            delta=a[arm]-a[control]
            pts=delta@np.array([1,-2])
            row=pts.sum(axis=0)
            resampled=multiplicity@row
            pair=study["comparisons"][arm][control]
            p.require(int(row.sum())/den==pair["gain"] and int(np.partition(resampled,49)[49])/den==pair["lower"],"bounds")
            p.require(int(delta[:,:,1].sum())/den==pair["delta_false"] and int(delta.sum())/den==pair["delta_coverage"],"safety")
            if arm==p.TREATMENT and control in diffs:
                seed=pts.sum(axis=1)
                p.require(seed.tolist()==study["seed_gain_points"][control],"seeds")
                diffs[control]+=seed
for key,values in diffs.items():
    p.require((values/49152).tolist()==d["paired_macro_gains"][key],"macro")
both=np.flatnonzero((diffs[p.GRAD]>0)&(diffs[p.UNIFORM]>0)).tolist()
p.require(len(both)==d["paired_joint_positive"],"joint wins")
print(json.dumps(dict(status="PASS",study_arm_metrics=15,paired_bounds=18,paired_safety_deltas=36,
                      joint_seed_ids=both,seed_delta_points={k:v.tolist() for k,v in diffs.items()})))
