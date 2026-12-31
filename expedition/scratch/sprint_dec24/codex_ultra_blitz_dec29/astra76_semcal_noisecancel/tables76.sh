#!/usr/bin/env bash
# Rebuild the numeric appendix from the verified artifacts. No CUDA or live inference.
set -euo pipefail
cd "$(dirname "$0")"
CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B - <<'PY'
import json
from pathlib import Path
def read(name):
    return json.loads(Path(name).read_bytes())
plan=read("PREREGISTRATION_GPU76.json")
s=read("phase2/SUMMARY.json")
e=read("phase2/ENERGY.json")
fit=read("phase2/FIT.json")["fit"]
a=read("AUDIT76.json")
cc=read("CROSSCHECK76.json")
names=["Primary","No delta","MGC3","FIXED"]
arms=[plan[k] for k in ("primary","ablation","reference","additional_control")]
doc,short,edit,ood="DOC-FRAME-72","T1-T3","edit_stress","OOD-58"
lengths=["OOD-"+str(n) for n in plan["lengths"]]
groups=[doc,"T1","T2","T3",short,edit,ood]+lengths
def table(head,rows):
    print("| "+" | ".join(head)+" |")
    print("|"+"---|"*len(head))
    for row in rows:
        print("| "+" | ".join(map(str,row))+" |")
    print()
def fraction(v):
    return str(v["correct"])+"/"+str(v["n"])
def score(arm,g):
    return s["groups"][arm+"/"+g]
print("""# ASTRA-76 numeric appendix

All columns use the same tapes and forward observations. Each arm replays the same integer ordering rule. Counts are full answer hits unless labeled otherwise. Edits belong to T1–T3 and each length belongs to OOD-58.

## Answer counts
""")
table(["Population"]+names,[[g]+[fraction(score(arm,g)) for arm in arms] for g in groups+["DOC-reversed"]])
print("## Scrambled controls\n")
table(["Population"]+names,[[g]+[fraction(score(arm,"Scrambled_Null/"+g)) for arm in arms] for g in groups])
print("## DOC diagnostics\n")
table(["Count"]+names,[[k]+[s["doc"][arm][k] for arm in arms] for k in s["doc"][arms[0]]])
print("Order flips compare the same query under reversed candidate presentation. Correct flips count pairs, out of 36, where both answers track the change in framing. Isolated results look only at the competing key.\n")
print("## Paired effect of adding context differences\n")
table(["Suite","Primary","No delta","Gains","Losses","Net"],[[g]+[d[k] for k in ("primary","without_delta","gain","loss","net")] for g,d in cc["delta_vs_no_delta"].items()])
print("Gains are correct only with the full head. Losses are correct only without the three delta features. Both models were fitted separately.\n")
print("## Edge decisions\n")
print("Each cell counts actions matching the gold action, over reachable edges with that gold action.\n")
rows=[]
for g in (doc,short,edit,ood):
    for gold in ("BINDING_WRITE","BINDING_RETRACT","NONBINDING"):
        counts=[a["groups"][arm][g] for arm in arms]
        if counts[0].get("gold_"+gold,0):
            rows.append([g,gold]+[str(v.get(gold+"_to_"+gold,0))+"/"+str(v["gold_"+gold]) for v in counts])
table(["Suite","Gold"]+names,rows)
print("### OOD true writes by genre and role\n")
by_form=a["ood_reachable_by_form"]
table(["Slice"]+names,[[key]+[str(by_form[arm][key].get("BINDING_WRITE",0))+"/"+str(by_form[arm][key]["n"]) for arm in arms] for key in sorted(by_form[arms[0]])])
print("### Mean measured changes in Yes minus No logits\n")
print("These are descriptive statistics for candidate edges. Empty context gives zero by definition. The last columns count correct actions and include the effect of refitting the slopes and intercepts.\n")
table(["Suite / truth / context","N","Assert","Nonbind","Revoke","Primary","No delta","Changed"],
      [[key,d["n"]]+[f"{x:+.3f}" for x in d["mean_delta"]]+[d["primary"],d["ablation"],d["actions_changed"]]
       for key,d in sorted(cc["paired_edges"].items()) if not key.endswith("/all")])
print("## Seven-way partition of every original miss\n")
for i,k in enumerate(a["causes"],1):
    print(f"{i}. `{k}`")
print()
for label,arm in zip(names,arms):
    print(f"### {label}\n")
    table(["Population","Misses"]+list(map(str,range(1,8))),
          [[g,d["n"]-d["hit"]]+[d[c] for c in a["causes"]] for g in groups for d in [a["groups"][arm][g]]])
print("## Synthetic validation\n")
print("Each fit minimizes penalized training loss. The star denotes the lowest validation NLL for that arm. Gradients are measured before exporting the weights to FP32.\n")
table(["Arm","λ","Correct / 210","Mean NLL","Steps","Max abs gradient"],
      [[label,r["l2"]+(" ★" if r["l2"]==fit[arm]["chosen"] else ""),r["val_correct"],f'{r["val_nll"]:.8f}',r["steps"],f'{r["gradient_inf"]:.3g}']
       for label,arm in zip(names[:2],arms[:2]) for r in fit[arm]["grid"]])
print("## Board power and latency\n")
print("The meter records GPU board power only. Energy per token uses logical tape tokens. Rows overlap and must not be summed. The combined row includes original, reversed, and scrambled primary intervals.\n")
table(["Suite","N","ms / query","W","J / token","tokens / J","Wh"],
      [[g,d["queries"],f'{d["mean_ms"]:.3f}',f'{d["nvml_avg_power_w"]:.3f}',f'{d["energy_j_per_tok"]:.7g}',f'{d["energy_tok_per_j"]:.2f}',f'{d["energy_wh_run"]:.6f}'] for g in groups+["all_primary"] for d in [e["groups"][g]]])
print("### Peak memory per OOD length in bytes\n")
table(["Tokens","PyTorch allocated","PyTorch reserved","NVML board used"],
      [[n]+[d[k] for k in ("allocated","reserved","nvml")] for n,d in sorted(a["telemetry"]["ood"].items(),key=lambda item:int(item[0]))])
PY
