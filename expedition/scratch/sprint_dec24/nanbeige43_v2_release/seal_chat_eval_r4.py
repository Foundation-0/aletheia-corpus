"""Validate telemetry, tokens and the human review before writing the R4 receipt. CPU only."""
import ast
import hashlib
import json
import math
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


HERE = Path(__file__).resolve().parent
ROOT = Path.home() / "hf-releases/nanbeige4.3-3b-spheremap-v2"
sys.path.insert(0, str(ROOT/"deps"))
from tokenizers import Tokenizer

BF, IH = "bf16_streaming", "tier2_cuda_metal_ih4"
MODES = {"direct": (5, 384), "thinking": (2, 512)}
GUARD = Path.home()/".gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def verify_energy(v, n):
    trace = v["trace"]
    duration = v["seconds"]
    require(trace[0][0] <= 0 < duration <= trace[-1][0], "Unbracketed power samples")
    require(len(trace)-2 == v["sample_count"], "Invalid sample count")
    require(v.get("generated_tokens", v.get("tokens")) == n and v["measured_hz"] >= 80 and v["max_sample_gap_s"] <= 0.2, "Incomplete generation or sampling")
    areas = []
    for (a, p, *_), (b, q, *_) in zip(trace, trace[1:]):
        require(a < b and p >= 0 and q >= 0, "Invalid timestamps or board power")
        lo, hi = max(a, 0), min(b, duration)
        slope = (q-p)/(b-a)
        areas.append((hi-lo)*(2*p + slope*(lo+hi-2*a))/2)
    joules = math.fsum(areas)
    for key, value in dict(nvml_avg_power_w=joules/duration, energy_j_per_tok=joules/n,
                           energy_tok_per_j=n/joules, energy_wh_run=joules/3600).items():
        require(math.isclose(v[key], value, rel_tol=1e-9), key)


def validate(work, data):
    require((work/"status").read_text().strip() == "SUCCESS", "Invalid or incomplete run")
    require((work/"pre_sha").read_bytes() == (work/"post_sha").read_bytes(), "Checkpoint digest changed")
    manifest = json.loads((ROOT/IH/"quant_manifest.json").read_text())
    after = (work/"post_sha").read_text().split()[0]
    require(data["model_sha256"] == after == manifest["model_sha256"], "Checkpoint digest mismatch")
    mib = int((work/"post_exit").read_text())
    require(0 <= mib < 50, "GPU memory remained allocated")
    before = (work/"before").read_bytes()
    require(before and before == (work/"after").read_bytes() and str(HERE).encode() not in before, "Unexpected weight inventory")
    r1_path = HERE/"metrics/nanbeige43_v2_chat_eval_receipt.json"
    require(digest(r1_path) == data["r1_sha256"], "R1 receipt changed")
    r1 = json.loads(r1_path.read_text())
    require(r1["protocol"]["template_sha256"] == data["protocol"]["template_sha256"], "Chat template changed")
    tok = Tokenizer.from_file(str(ROOT/IH/"tokenizer.json"))
    eos = data["protocol"]["eos"]
    require(tok.id_to_token(eos) == "<|im_end|>", "Wrong EOS token")
    for arm in (BF, IH):
        result = data["arms"][arm]
        require(result["post_cleanup_allocated_bytes"] == 0, "Incomplete GPU teardown")
        for key, n in [("decode", 128), ("corpus", 289), ("autoregressive_corpus", 289)]:
            v = result[key]
            verify_energy(v["nvml_telemetry"], n)
            require(v["nan_logits"] == v["inf_logits"] == 0, "nonfinite")
        d = result["decode"]
        require([d["first_token"]] + d["token_ids"] == result["direct"]["examples"]["P3"]["token_ids"][:129], "decode replay")
        for mode, (count, cap) in MODES.items():
            section = result[mode]
            require(section["nan_logits"] == section["inf_logits"] == 0, "Nonfinite logits")
            spec = data["protocol"]["modes"][mode]
            require(len(spec["prompt_ids"]) == len(section["examples"]) == count, "Missing examples or prompts")
            require(spec["max_new_tokens"] == cap, "Wrong token cap")
            n = 0
            for i in range(count):
                key = f"P{i+1}"
                x = section["examples"][key]
                prior = r1["arms"][arm]["examples"][key]
                require(x["prompt"] == prior["prompt"], "Prompt drift")
                prompt = tok.decode(spec["prompt_ids"][i], skip_special_tokens=False)
                original = tok.decode(r1["protocol"]["prompt_ids"][i], skip_special_tokens=False)
                require(prompt == original + ("\n</think>\n\n" if mode == "direct" else ""), "Template prefix drift")
                ids = x["token_ids"]
                require(0 < len(ids) == x["generated_tokens"] <= cap, "Invalid token count")
                require(eos not in ids[:-1] and x["eos_hit"] == (ids[-1] == eos), "EOS mismatch")
                require(x["stop"] == ("eos" if x["eos_hit"] else "length"), "Incorrect stop reason")
                require(x["eos_hit"] or len(ids) == cap, "Unexpected early stop")
                raw = tok.decode(ids, skip_special_tokens=False)
                require(raw == x["completion"], "Completion mismatch")
                final = raw if mode == "direct" else raw.partition("</think>")[2]
                require(final.removesuffix("<|im_end|>").strip() == x["final_answer"], "Final answer mismatch")
                if mode == "thinking":
                    require(x["r1_prefix_matches"] == (ids[:len(prior["token_ids"])] == prior["token_ids"]), "R1 prefix comparison failed")
                triples = [[j, k] for k in range(1, len(ids)//3+1) for j in range(len(ids)-3*k+1)
                           if ids[j:j+k]*3 == ids[j:j+3*k]]
                require(x["triple_repeat"] == bool(triples) and triples == x["triple_repeat_start_width"], "Repeat detection mismatch")
                n += len(ids)
            verify_energy(section["nvml_telemetry"], n)
    data.update(post_exit_vram_mib=mib, model_sha256_after=after,
                guard=f"python3 -I -B {GUARD} --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 --",
                suite_wall_seconds=int((work/"wall_seconds").read_text()),
                weights_check=dict(expedition_new_or_changed=0, code_directory_weights=0,
                    extensions=json.loads((HERE/"metrics/weights_check.json").read_text())["extensions"],
                    inventory_matches=len(before.splitlines()), path_size_mtime_sha256=digest(work/"before")),
                file_sha256={p.name: digest(p) for p in [GUARD, *[HERE/name for name in (
                    "seal_chat_eval_r2.py", "chat_eval.py", "chat_eval_r2.py", "run_chat_eval_r4.sh", "eval_nanbeige43_v2.py",
                    "quantize_nanbeige43_v2.py", "nanbeige_spheremap.py", "seal_chat_eval_r4.py",
                    "chat_eval_r4.py", "test_gemv_r3.py", "test_nanbeige43_v2_release_cpu.py",
                    "verify_nanbeige43_reference.py")]]},
                prompt_rubric=r1["prompt_rubric"])


sys.path.insert(0, str(HERE))
from seal_chat_eval_r2 import check_prime, REVIEW

# Only execute P3 after binding its reviewed completion to the digest.
REVIEW.update({
    # R4 reviews
    "8a5d6c1d3aa444798f83c8b0c7f9ba7c399951690725cca264455723de9e7ca0":
        ("PASS", "Complete typed 6k ± 1 function with increment and return True. The cap truncates an optional example after the closed function fence."),
    "fbb31fb6c690c5c0f97d00dfabb055fc6d09672b150ba888d720e53fd25ba8a9":
        ("PASS", "Subtracts 7, divides by 3, verifies and gives x = 7."),
    "e7b3a64d4e6257e68cfb50118783db727c4178de41c7e7273357e1b8d8b74363":
        ("PASS", "Subtracts 7, divides by 3 and verifies x = 7 by substitution."),
    "964fd7099f0a2b2a7e49ced6e34193fd8ae4455c57652028d0a662e01a64ecd4":
        ("PASS", "Typed function rejects n <= 1, handles 2, and checks odd factors through the square root."),
})


def review(data):
    data["verdict_basis"] = ("R1 rubric applied to delivered final content. A length stop can pass if the requested "
        "answer is complete. Compare semantic correctness, count shared failures separately. Thinking is a separate check.")
    comparison = {}
    for mode, (count, _) in MODES.items():
        section = {}
        for i in range(1, count+1):
            key = f"P{i}"
            pair = [data["arms"][arm][mode]["examples"][key] for arm in (BF, IH)]
            for x in pair:
                sha = hashlib.sha256(x["final_answer"].encode()).hexdigest()
                verdict, reason = REVIEW[sha]
                x.update(verdict=verdict, reason=reason, final_answer_sha256=sha)

                if key == "P3":
                    x["python_check"] = check_prime(x["final_answer"])
                    require((x["python_check"]["failures"] == 0) == (verdict == "PASS"), "Python check and verdict disagree")
            bf_ok, ih_ok = [x["verdict"] == "PASS" for x in pair]
            section[key] = dict(both_correct=bf_ok and ih_ok, shared_failure=not bf_ok and not ih_ok,
                                bf16_pass_ih4_fail=bf_ok and not ih_ok,
                                identical_final_text=pair[0]["final_answer"] == pair[1]["final_answer"])
        comparison[mode] = section
    data["comparison"] = comparison
    totals = {mode: {arm: sum(x["verdict"] == "PASS" for x in data["arms"][arm][mode]["examples"].values())
                     for arm in (BF, IH)} for mode in MODES}
    regressions = [f"{mode}/{k}" for mode, items in comparison.items()
                   for k, pair in items.items() if pair["bf16_pass_ih4_fail"]]
    bf, ih = (data["arms"][key] for key in (BF, IH))
    chat = [x[mode]["examples"][key] for x in (bf, ih) for mode in MODES for key in x[mode]["examples"]]
    data["assessment"] = dict(passes=totals, regressions=regressions,
                              eos_hits=sum(x["eos_hit"] for x in chat),
                              triple_repeats=sum(x["triple_repeat"] for x in chat))
    gates = dict(numerical=data["parity"]["passed"],
                 chat_ppl=all(ih[k]["perplexity"] < 1.05*bf[k]["perplexity"] for k in ("corpus","autoregressive_corpus")),
                 direct=not regressions and comparison["direct"]["P3"]["both_correct"]
                        and totals["direct"][IH] >= totals["direct"][BF],
                 thinking=totals["thinking"][IH] == 2,
                 no_repeats=not any(x["triple_repeat"] for x in chat),
                 finite=True, memory=ih["peak_sampled_board_mib"] < 3584)
    for name in ("direct", "decode"):
        a, b = [x[name]["nvml_telemetry"] for x in (bf, ih)]
        gates[name+"_faster"] = b["tok_s"] > a["tok_s"]
        gates[name+"_lower_energy"] = b["energy_j_per_tok"] < a["energy_j_per_tok"]
    data["assessment"].update(gates=gates, verdict="READY_FOR_AUDIT" if all(gates.values()) else "HOLD",
                              failed_gates=[k for k,v in gates.items() if not v])


def parity_checks(work, data):
    parity = json.loads((work/"parity.json").read_text())
    require(parity["runtime_sha256"] == data["runtime_sha256"] == digest(HERE/"nanbeige_spheremap.py"), "runtime")
    require(parity["passed"] == (int((work/"parity_status").read_text()) == 0), "exit mismatch")
    parity["summary"] = {}
    for dtype in ("torch.float32", "torch.bfloat16"):
        rows = [r for r in parity["cases"] if r["dtype"] == dtype]
        require(len(rows) == len({(r["name"], r["m"]) for r in rows}) == 620, "missing cases")
        for row in rows:
            cos = min(row["min_cos"], row.get("tiled_min_cos",1))
            err = max(row["max_abs"], row.get("tiled_max_abs",0))
            ok = (cos > 0.999999 and err < 1e-4 if dtype == "torch.float32"
                  else cos > 0.99999 and row["max_oracle_ulp"] <= 1)
            require(ok == row["passed"], "gate mismatch")
        entry = dict(cases=len(rows), failures=sum(not r["passed"] for r in rows),
                     max_abs=max(max(r["max_abs"], r.get("tiled_max_abs",0)) for r in rows),
                     min_cos=min(min(r["min_cos"],r.get("tiled_min_cos",1)) for r in rows))
        if dtype == "torch.bfloat16":
            entry.update(outputs=sum(r["outputs"] for r in rows),
                         over_one_ulp=sum(r["over_one_ulp"] for r in rows),
                         worst=max(rows, key=lambda r:r["max_oracle_ulp"]),
                         by_kind={k:dict(failures=sum(not r["passed"] for r in rows if r["kind"]==k),
                                         outputs_over=sum(r["over_one_ulp"] for r in rows if r["kind"]==k))
                                  for k in (2,8)})
        parity["summary"][dtype] = entry
    data["parity"] = parity
    checks = {}
    replay = json.loads((HERE/"metrics/bf16_replay.json").read_text())
    for mode, flags in zip(("base","opt","warn"),("-I -B","-I -O -B","-I -B -W error")):
        cpu = digest(work/f"cpu-{mode}.json")
        ref = json.loads((work/f"ref-{mode}.log").read_text().splitlines()[-1])
        require(cpu == digest(HERE/"metrics/r4_cpu.json") and ref["matches_streaming"]
                and ref["corpus"] == replay["corpus"] and ref["post_cleanup_allocated_bytes"] == 0, "replay failed")
        checks[flags] = dict(cpu_sha256=cpu, reference=ref, post_exit_mib=int((work/f"ref-{mode}.mib").read_text()))
    files = list(HERE.glob("*.py"))
    bare = sum(isinstance(node, ast.Assert) for file in files for node in ast.walk(ast.parse(file.read_text())))
    require(bare == 0 and all(v["post_exit_mib"] < 50 for v in checks.values()), "release hygiene")
    data.update(three_modes=checks, bare_asserts=bare, parity_post_exit_mib=int((work/"parity.mib").read_text()))
    r2 = HERE/"metrics/nanbeige43_v2_chat_eval_r2_receipt.json"
    data["historical"] = dict(r2_sha256=digest(r2), direct={})
    for arm,r in json.loads(r2.read_text())["arms"].items():
        stats = dict(r["direct"]["nvml_telemetry"])
        stats.pop("trace")
        stats.update(tok_s=stats["generated_tokens"]/stats["seconds"], peak_sampled_board_mib=r["peak_sampled_board_mib"])
        data["historical"]["direct"][arm] = stats


if __name__ == "__main__":
    work = Path(sys.argv[1]).resolve()
    data = json.loads((work/"run.json").read_text())
    validate(work, data)
    parity_checks(work, data)
    review(data)
    out = HERE/"metrics/nanbeige43_v2_chat_eval_r4_receipt.json"
    out.write_text(json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False)+"\n")
    print(data["assessment"])
    print(data["weights_check"])
    for result in data["arms"].values():
        print(result["direct"]["examples"]["P3"]["python_check"])
