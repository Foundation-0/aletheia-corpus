"""Check the run and attach manual judgments keyed by completion token hash."""
from pathlib import Path
import hashlib
import json
import math
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


here = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
root = Path.home() / "hf-releases/nanbeige4.3-3b-spheremap-v2"
require(work.parent == root, "Invalid R1 work directory")
data = json.loads((work/"run.json").read_text())
bf, ih = "bf16_streaming", "tier2_cuda_metal_ih4"
mib = int((work/"post_exit").read_text())
require(0 <= mib < 50, "GPU memory remained allocated")
require(data["model_sha256"] == (work/"post_sha").read_text().split()[0], "Checkpoint digest changed")
before = (work/"before").read_bytes()
require(before == (work/"after").read_bytes(), "Weight inventory changed")
require(str(here).encode() not in before, "Checkpoint found in staging")
data.update(post_exit_vram_mib=mib,model_sha256_after=data["model_sha256"],
    guard="host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420",
    weights_check=dict(expedition_new_or_changed=0,code_directory_weights=0,
        inventory_matches=len(before.splitlines()),path_size_mtime_sha256=hashlib.sha256(before).hexdigest(),
        extensions=json.loads((here/"metrics/weights_check.json").read_text())["extensions"]))
data["prompt_rubric"] = [
    "Only the integer 42", "Derive x = 7 briefly", "Complete correctly typed Python primality function rejecting n <= 1",
    "No with one sentence explaining the disjoint sets", "Two accurate sentences connecting outlier spreading to lower 4-bit error"]
data["verdict_basis"] = "Judge the delivered answer after </think> within 96 tokens. No credit for unfinished reasoning. Triple repetition recorded separately."
review = json.loads((work/"review.json").read_text()) if (work/"review.json").exists() else {}
c = data["comparison"]
count = len(data["protocol"]["dialogue_ids"])-1
require(c["compared_tokens"] == count >= 200 and c["top1_pct"] == 100*c["top1_matches"]/count, "Incorrect top-1 totals")
lines = ["# Nanbeige4.3-3B · RTX 3080 Laptop GPU · official chat template",
    f"Four held-out messages, {count} next tokens including system and role markers, cached chunks ≤8. Cross-entropy and KL in nats.",
    "", "| Model | Cross-entropy | PPL | Top-1 agreement % | KL from BF16 | Logit RMSE |",
    "|---|---:|---:|---:|---:|---:|"]
power, verdicts = [], []
for arm,label in [(bf,"BF16 streaming"),(ih,"Tier 2 IH-4")]:
    r = data["arms"][arm]
    s = r["corpus"]
    require(s["scored_tokens"] == count and math.isclose(math.exp(s["nll"]),s["perplexity"]), "Invalid perplexity or token count")
    require(r["post_cleanup_allocated_bytes"] == r["nan_logits"] == r["inf_logits"] == 0, "Nonfinite logits or incomplete teardown")
    metrics = "100 | 0 | 0" if arm==bf else f"{c['top1_pct']} | {c['mean_kl_reference_to_candidate']} | {c['logit_rmse']}"
    lines.append(f"| {label} | {s['nll']} | {s['perplexity']} | {metrics} |")
    v = r["nvml_telemetry"]
    require(len(r["examples"]) == 5 and v["generated_tokens"] == sum(len(x["token_ids"]) for x in r["examples"].values()), "Incomplete generation totals")
    trace = v["trace"]
    duration = v["seconds"]
    require(trace[0][0] <= 0 < duration <= trace[-1][0], "Unbracketed power samples")
    energy = 0
    for (a,p,*_), (b,q,*_) in zip(trace, trace[1:]):
        require(b>a, "Non-monotonic timestamps")
        lo,hi = max(a,0),min(b,duration)
        energy += (hi-lo)*(p+(q-p)*((hi+lo)/2-a)/(b-a))
    for value,expected in [(v["energy_wh_run"],energy/3600),(v["energy_j_per_tok"],energy/v["generated_tokens"]),
                           (v["energy_tok_per_j"],v["generated_tokens"]/energy),(v["nvml_avg_power_w"],energy/duration)]:
        require(math.isclose(value,expected,rel_tol=1e-7), "Energy integration mismatch")
    power.append(f"| {label} | {v['generated_tokens']} | {v['nvml_avg_power_w']} | {v['energy_j_per_tok']} | {v['energy_tok_per_j']} | {v['energy_wh_run']} | {r['peak_sampled_board_mib']} | {r['peak_allocated_mib']} |")
    decisions = []
    for key,x in r["examples"].items():
        require(0<len(x["token_ids"])<=96, "Invalid completion length")
        if not x["final_answer"]:
            decision,reason = "FAIL","No final answer before the token cap." if x["stop"]=="length" else "No final answer before EOS."
        else:
            digest = hashlib.sha256(json.dumps(x["token_ids"]).encode()).hexdigest()
            decision,reason = review[digest]
        require(decision in ["PASS","FAIL"] and reason, "Missing review")
        x.update(verdict=decision,reason=reason)
        decisions.append(decision)
    verdicts.append("| "+label+" | "+" | ".join(decisions)+" |")
lines.extend(["","Greedy, default thinking, 96 new tokens maximum. Only final answers count.",
    "| Model | P1 arithmetic | P2 algebra | P3 Python | P4 logic | P5 prose |","|---|---|---|---|---|---|",*verdicts,
    "","NVML board energy covers the five generations including prefill. BF16 streams six layers.",
    "| Model | Tokens | W | J/tok | tok/J | Wh | Peak board MiB | Peak allocated MiB |",
    "|---|---:|---:|---:|---:|---:|---:|---:|",*power,
    "",f"NaN = 0, Inf = 0 in checked logits. POST_EXIT_VRAM_MIB={mib}. WEIGHTS=0 added or changed in expedition. IH-4 SHA-256 unchanged."])
assessment = json.loads((work/"assessment.json").read_text())
data["assessment"] = assessment
lines.extend([assessment["ppl"],assessment["generation"],f"**{assessment['recommendation']}** for Tier 2 IH-4. "+assessment["reason"],
    "[Chat receipt and NVML traces](metrics/nanbeige43_v2_chat_eval_receipt.json)"])
require(len(lines)<=25, "Findings exceed 25 lines")
payload = (json.dumps(data,indent=2,ensure_ascii=False,allow_nan=False)+"\n").encode()
for path in [root/"chat_eval_receipt.json",here/"metrics/nanbeige43_v2_chat_eval_receipt.json"]:
    path.write_bytes(payload)
    require(path.read_bytes()==payload, "Receipt readback mismatch")
(here/"FINDINGS_CHAT_EVAL.md").write_text("\n".join(lines)+"\n")
