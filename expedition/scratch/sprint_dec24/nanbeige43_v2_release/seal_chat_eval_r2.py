"""Validate telemetry, tokens and the human review before writing the R2 receipt. CPU only."""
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
MODES = {"direct": (5, 192), "thinking": (2, 512)}
GUARD = Path.home()/".gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def verify_energy(v, n):
    trace = v["trace"]
    duration = v["seconds"]
    require(trace[0][0] <= 0 < duration <= trace[-1][0], "Unbracketed power samples")
    require(len(trace)-2 == v["sample_count"], "Invalid sample count")
    require(v["generated_tokens"] == n and v["measured_hz"] >= 80 and v["max_sample_gap_s"] <= 0.2, "Incomplete generation or sampling")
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
    require(work.parent == ROOT and (work/"status").read_text().strip() == "SUCCESS", "Invalid or incomplete run")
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
                guarded_wall_seconds=int((work/"wall_seconds").read_text()),
                weights_check=dict(expedition_new_or_changed=0, code_directory_weights=0,
                    extensions=json.loads((HERE/"metrics/weights_check.json").read_text())["extensions"],
                    inventory_matches=len(before.splitlines()), path_size_mtime_sha256=digest(work/"before")),
                file_sha256={p.name: digest(p) for p in [GUARD, *[HERE/name for name in (
                    "chat_eval.py", "chat_eval_r2.py", "run_chat_eval_r2.sh", "eval_nanbeige43_v2.py",
                    "quantize_nanbeige43_v2.py", "nanbeige_spheremap.py", "seal_chat_eval_r2.py")]]},
                prompt_rubric=r1["prompt_rubric"])


def check_prime(answer):
    # Called only after a hash match against reviewed source text.
    code = answer.split("```python\n", 1)[1].split("```", 1)[0]
    scope = {"__builtins__": {"range": range, "int": int, "bool": bool, "all": all}}
    exec(compile(code, "<reviewed P3>", "exec"), scope)
    fn = scope["is_prime"]
    if not "```" in answer.split("```python\n", 1)[1]:
        # The reviewed fragment has no loop increment. Exercise only a terminating counterexample.
        actual = fn(5)
        require(actual is None, "Unexpected primality result")
        return dict(cases=1, input=5, expected=True, actual=actual, failures=1)
    # Compare against an independent sieve, including negatives, 0, 1 and perfect squares.
    sieve = bytearray([1]) * 100001
    sieve[0:2] = b"\0\0"
    for i in range(2, math.isqrt(len(sieve)-1)+1):
        if sieve[i]:
            for j in range(i*i, len(sieve), i):
                sieve[j] = 0
    failures = [n for n in range(-100, len(sieve)) if fn(n) is not (n >= 2 and bool(sieve[n]))]
    return dict(oracle="Sieve of Eratosthenes, strict bool", inclusive_range=[-100, 100000],
                cases=len(sieve)+100, failures=len(failures), first_mismatches=failures[:10])


# Manual judgments bound to the exact final answers. Unseen text requires new review.
REVIEW = {
    "73475cb40a568e8da8a045ced110137e159f890ac4da883b6b17dc651b3a8049":
        ("PASS", "Only the integer 42."),
    "b6aae59129a6094029434ade02c2140935d5eb759f212faa315248cd0301975f":
        ("PASS", "Subtracts 7 and divides by 3. Boxed x = 7 precedes the clipped verification heading."),
    "fcc1c22c26d78d7eac39653c56c54a5a843c4a0c156e880e8c4b65216fdb0f7c":
        ("PASS", "Complete typed function through the closing fence. Rejects n <= 1 and tests odd divisors through sqrt(n)."),
    "a283df12be12a268c57fff87717c8c6c58bc0fae68bef3d650edd35b26ff64bc":
        ("PASS", "No, with a one-sentence explanation via inclusion in zogs and exclusion of trams."),
    "fbe524f0c69057bda2c8cef7815efd8901a69581b8f1d76a4cee9ec1e2f81b3c":
        ("FAIL", "Adds a third sentence and claims minimized error from error redistribution. Omits outlier spreading and its effect on 4-bit range or step size."),
    "a6a9affdc4a3820bd8a651073428a229b70db044afad4ffa9af4e919196a529c":
        ("PASS", "Correct subtraction, division, boxed x = 7 and substitution check."),
    "aa512b5133e592b78d3e165fe0512f9b13f9d38662a6499796de34ccab19a76e":
        ("PASS", "Correct subtraction, division, x = 7 and verification before the cap."),
    "846c6a073ab74d3b2b4af83739c2da0b8749f4d310912170c8d836f8fd5f3731":
        ("FAIL", "Cap inside the while loop before any increment or final True. For n = 5 the delivered function returns None."),
    "bfd3eb7b391f30a1c372a1ec3a784e990cd3655da17fd1f5b1a1ef3fcbd9c15c":
        ("PASS", "No, with one sentence explaining why membership in zogs excludes trams."),
    "a3180a10f198daea542a6fe646567a7c7ecb282e3ea41e7948e983206276958f":
        ("FAIL", "Two sentences, but asserts decorrelation and smaller errors from redistributing error. Omits how spreading weight outliers can allow finer 4-bit steps."),
    "731885b8988d94b4f762072830fec946560b61e0f8bcc9aff0158bcfbcb2a73f":
        ("PASS", "Subtracts 7, divides by 3, boxes x = 7 and verifies the solution."),
}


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
                require(not x["triple_repeat"], "Triple repeat found")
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
    ready = totals["direct"][IH] >= 4 and not regressions
    data["assessment"] = dict(passes=totals, regressions=regressions,
        recommendation="READY_FOR_AUDIT" if ready else "HOLD",
        reason="IH-4 delivered an incomplete P3 function at 192 tokens. BF16 completed it. Both failed P5. "
               "The P3 result only establishes a regression at this budget.")
    require(regressions == ["direct/P3"] and totals["direct"] == {BF: 4, IH: 3}, "R2 direct judgments changed")
    require(totals["thinking"] == {BF: 2, IH: 2}, "R2 thinking judgments changed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Validation requires assertions")
    work = Path(sys.argv[1]).resolve()
    data = json.loads((work/"run.json").read_text())
    validate(work, data)
    review(data)
    out = HERE/"metrics/nanbeige43_v2_chat_eval_r2_receipt.json"
    out.write_text(json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False)+"\n")
    require(json.loads(out.read_text()) == data, "Receipt readback mismatch")
    print(data["assessment"])
    print(data["weights_check"])
    for result in data["arms"].values():
        print(result["direct"]["examples"]["P3"]["python_check"])
