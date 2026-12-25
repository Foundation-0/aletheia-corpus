#!/usr/bin/env python3
"""Offline receipt checks. No model loading, PyTorch, CUDA, or network access."""
import hashlib
import json
import math
from pathlib import Path
import random
import subprocess
import sys


def check(ok, what):
    if not ok:
        raise ValueError(what)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify(path):
    root = Path(__file__).resolve().parent
    r = json.loads(path.read_text())
    check(not r["fixture_only"], "smoke corpus")
    for name, sha in r["sha256"].items():
        if (root/name).is_file():
            check(digest((root/name).read_bytes()) == sha, name)
    for mode in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
        output = subprocess.check_output([sys.executable, *mode, root/"verify_s01_functional_slice_q.py"])
        check(output == (root/"verify_s01_functional_slice_q.out").read_bytes(), mode)
    print("3 modes exact-Q", digest(output))
    groups = r["corpus_ids"]
    def grams(part):
        return {tuple(t[i:i+8]) for key,rows in groups.items() if key.startswith(part)
                for t in rows for i in range(len(t)-7)}
    check(not grams("held") & grams("profile"), "calibration overlap")
    k = r["plan"]["hot_per_layer"]
    rng = random.Random(r["random_seed"])
    trace = r["routing"]
    for i in range(24):
        a,b = (trace["profile_"+p]["layers"][i]["counts"] for p in ("target","reference"))
        v = r["magnitude_squared_norms"][str(i)]
        masks = {arm:layers[str(i)] for arm,layers in r["masks"].items()}
        check(masks["random"] == rng.sample(range(128), k), "random null")
        check(masks["magnitude"] == sorted(range(128), key=lambda e:(-v[e],e))[:k], "magnitude null")
        check(masks["slice"] == sorted(range(128),key=lambda e:(-a[e],b[e],e))[:k], "functional mask")
    scores = r["scores"]
    parts = ("held_target","held_reference")
    for part in parts:
        for key in ("logits_sha256","token_nll"):
            check(scores["all_cold"][part][key]==scores["hybrid"][part][key], "offload parity")
    for key,stats in trace.items():
        ids = list(range(18))+list(range(6,18))*2+list(range(18,24))
        n = sum(len(row)-1 for row in groups[key])
        for i,layer in enumerate(stats["layers"]):
            hist = [sum(stats["applications"][j]["counts"][e] for j,lid in enumerate(ids) if i==lid)
                    for e in range(128)]
            total = sum(hist)
            check(hist==layer["counts"] and total==8*n*ids.count(i), "router histogram")
            h = -sum(x/total*math.log2(x/total) for x in hist if x)
            check(h==layer["entropy_bits"], "entropy")
            coverage = sum(hist[e] for e in r["masks"]["slice"][str(i)])/total
            check(coverage==layer["selected_share"], "coverage")
    for arm in ("all_cold","hybrid","slice","slice_a3","random","magnitude","calibration"):
        for key,stats in scores[arm].items():
            losses = stats["token_nll"]
            check([len(t)-1 for t in groups[key]]==list(map(len,losses)), key)
            nll = math.fsum(sum(losses,[]))/stats["tokens"]
            check(nll==stats["nll"] and math.exp(nll)==stats["ppl"], "NLL/PPL")
            print(arm,key,stats["tokens"],nll,stats["ppl"])
        rows = list(scores[arm].values())
        if arm in ("hybrid","slice","random","magnitude"):
            pre,dec = (r["timings"][arm][p] for p in ("prefill","decode"))
            check(pre["tokens"]==32 and dec["tokens"]==16 and dec["applications"]==48*16, "decode")
            check(sum(dec["expert_h2d_bytes_by_token"])==dec["expert_h2d_bytes"], "decode bytes")
            rows.extend([pre,dec])
        for s in rows:
            if arm in ("slice","slice_a3","random","magnitude"):
                check(s["expert_h2d_bytes"]==s["cold_expert_copies"]==0, "unexpected streaming")
            check(s["peak_vram_gib"]<=6.5, "VRAM")
            check(s["tokens"]/s["seconds"]==s["tok_s"], "time")
            joules = s["nvml_avg_power_w"]*s["seconds"]
            check(s["nvml_samples"]>1 and math.isclose(joules/3600,s["energy_wh_run"])
                  and math.isclose(joules/s["tokens"],s["energy_j_per_tok"])
                  and math.isclose(s["tokens"]/joules,s["energy_tok_per_j"]), "NVML energy")
    check(r["exit_torch_allocated_bytes"]==0, "CUDA cleanup")
    if "exit_nvidia_smi_mib" in r:
        check(r["exit_nvidia_smi_mib"]<50, "exit VRAM")
    if "cached_replay" in r:
        replay = r["cached_replay"]
        check(replay["exit_nvidia_smi_mib"]<50 and replay["exit_torch_allocated_bytes"]==0, "replay exit")
        prior = r["timings"]["hybrid"]
        check(replay["all_cold"]["logits_sha256"] == replay["hybrid"]["logits_sha256"]
              and len(replay["hybrid"]["logits_sha256"])==17, "replay logits")
        check(replay["all_cold"]["ids"]==replay["hybrid"]["ids"]==
              [prior["first_token"], *prior["generated_ids"]], "replay greedy outputs")
        check(sum(prior[p]["expert_h2d_bytes"] for p in ("prefill","decode"))==
              replay["hybrid"]["expert_h2d_bytes"], "replay traffic")
    s01 = scores["slice"]["held_target"]["nll"]
    gates = dict(beat_random=s01<scores["random"]["held_target"]["nll"],
                 beat_magnitude=s01<scores["magnitude"]["held_target"]["nll"],
                 decode_at_least_10=r["timings"]["slice"]["decode"]["tok_s"]>=10,
                 a3_zero_leakage=all(v["changed_logits"]==v["max_abs"]==0 and v["changed_suffix_logits"]>0
                                     for v in r["a3"]["probes"]),
                 lossless_hybrid=True, zero_slice_streaming=True,
                 peak_at_most_7_2_gib=r["run"]["peak_nvml_device_used_bytes"]<=7.2*2**30)
    check(gates==r["gates"], "gate mismatch")
    check(all(gates.values()) or r["verdict"] in ("KILL","PARTIAL/HOLD"), "false pass")
    print("Receipt consistent", r["verdict"], gates)


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("INKLING2_LIVE_VERDICT.json"))
