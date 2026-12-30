"""Guarded 2-minute chat-template coherence curve diagnostic (Blueprint D v1.0).

Read-only on blueprint_d/ and the frozen export; results go to $TMPDIR only.
Uses the exact 6 PROMPTS from why_peel_gpu.py with tokenizer.apply_chat_template.
"""
import importlib.util
import json
import os
from pathlib import Path
import re
import time

import torch
from transformers import AutoTokenizer, DynamicCache

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("why_peel_gpu_diag", HERE / "why_peel_gpu.py")
wpg = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(wpg)

BASE = wpg.BASE
EXPORTED = wpg.EXPORTED
PROMPTS = wpg.PROMPTS
DIAG25 = [13, 14, 15]
DIAG24 = wpg.DIAG24_MASK
L2 = wpg.L2_MASK
SHORT = wpg.SHORT_MASK
ARMS = [
    ("teacher_28l", None, BASE),
    ("diag25_drop_13_14_15", DIAG25, BASE),
    ("diag24_drop_12_13_14_15", DIAG24, BASE),
    ("l2_norm_22l", L2, BASE),
    ("shortgpt_22l", SHORT, BASE),
    ("model_rsi_det_22l", None, EXPORTED),
]


def generate_all(model, tokenizer, tag):
    out = {}
    t0 = time.monotonic()
    for key, prompt in PROMPTS:
        text = tokenizer.apply_chat_template(
            [{"role": "user", "content": prompt}],
            tokenize=False, add_generation_prompt=True,
        )
        inputs = tokenizer(text, return_tensors="pt").to("cuda:0")
        with torch.inference_mode():
            seq = model.generate(
                **inputs, do_sample=False, max_new_tokens=160,
                pad_token_id=tokenizer.eos_token_id, use_cache=True,
                cache=DynamicCache(),
            )
        new = seq[0, inputs["input_ids"].shape[1]:]
        completion = tokenizer.decode(new, skip_special_tokens=True)
        out[key] = dict(completion=completion, new_tokens=int(new.numel()))
        print(f"GEN {tag} {key}: {completion!r}", flush=True)
    out["_seconds"] = round(time.monotonic() - t0, 2)
    return out


def extract_python(text):
    fence = re.search(r"```(?:python|py)?[^\n]*\n(.*?)```", text, re.S | re.I)
    body = fence.group(1) if fence else text
    m = re.search(r"^[ \t]*def\s+count_vowels\b", body, re.M)
    if not m:
        return None
    lines = body[m.start():].splitlines()
    collected = [lines[0]]
    for line in lines[1:]:
        if line.strip() and not line[0].isspace():
            break
        collected.append(line)
    return "\n".join(collected)


def check_python(text):
    code = extract_python(text)
    if code is None:
        return False, "no count_vowels function"
    ns = {}
    try:
        exec(compile(code, "<diag>", "exec"), ns)
        fn = ns["count_vowels"]
        cases = [("hello", 2), ("AEIOU", 5), ("bcdfg", 0), ("", 0),
                 ("Python 3.11!", 1), ("aAaEeIiOoUu", 11)]
        for s, expected in cases:
            if fn(s) != expected:
                return False, f"wrong on {s!r}: got {fn(s)!r} expected {expected}"
        return True, "executable and passes 6 cases"
    except Exception as exc:  # noqa: BLE001
        return False, f"{type(exc).__name__}: {exc}"


def check_arithmetic(text):
    t = text.replace(",", "")
    ok = bool(re.search(r"\$4\b", t)) and not re.search(r"\$1[0-9]\b|\$[5-9]\b", t)
    return ok, "has $4" if ok else "missing $4 or wrong amount"


def check_factual(text):
    t = text.lower()
    ok = "rayleigh" in t
    return ok, "mentions Rayleigh scattering" if ok else "no Rayleigh scattering"


def check_logic(text):
    t = text.lower()
    ok = "sam" in t and "not a librarian" in t
    return ok, "'Sam is not a librarian'" if ok else "missing Sam is not a librarian"


def check_summary(text):
    t = text.lower()
    facts = {
        "council": ("council" in t),
        "bike lane": ("bike lane" in t or "bike path" in t),
        "main street": ("main street" in t),
        "400 signatures": ("400" in t),
        "april": ("april" in t),
    }
    # Reject obvious fabrications / copied prompt boilerplate
    bad_words = ("construction begins in may", "500 signatures", "300 signatures",
                 "rejected", "denied", "approved by the mayor")
    bad = any(w in t for w in bad_words)
    # Count sentences crudely; prompt asks for one sentence
    sents = [s for s in re.split(r"(?<=[.!?])\s+", text.strip()) if s.strip()]
    one_sentence = len(sents) == 1
    ok = all(facts.values()) and not bad and one_sentence
    detail = ("all 5 facts, 1 sentence" if ok else
              f"facts={facts} bad={bad} sentences={len(sents)}")
    return ok, detail


def check_formatting(text):
    lines = [ln.strip() for ln in text.strip().splitlines() if ln.strip()]
    numbered = re.compile(r"^([123])\s*[.)]\s*(.+)$")
    ok_lines = []
    for ln in lines:
        m = numbered.match(ln)
        if m:
            ok_lines.append((int(m.group(1)), m.group(2).strip().lower()))
    order = [n for n, _ in ok_lines]
    colors = " ".join(c for _, c in ok_lines)
    ok = (order == [1, 2, 3] and len(lines) == 3
          and all(c in colors for c in ("red", "blue", "yellow")))
    return ok, f"lines={len(lines)} numbers={order}" + ("" if ok else " (not exact 1-3 primary colors)")


CHECKS = {
    "arithmetic": check_arithmetic,
    "python": check_python,
    "factual": check_factual,
    "logic": check_logic,
    "summary": check_summary,
    "formatting": check_formatting,
}


def score_arm(transcripts):
    """2 = fully passes strict check, 1 = partial/substantive near-miss, 0 = fails."""
    rows = {}
    for key, _ in PROMPTS:
        text = transcripts[key]["completion"]
        passed, detail = CHECKS[key](text)
        rows[key] = dict(passed=passed, detail=detail)
    # Conservative partial credit (1) only for near-misses defined per prompt.
    t_py = transcripts["python"]["completion"]
    code = extract_python(t_py)
    py_has_def = code is not None and ("def " in code) and ("lower" in code or "in 'aeiou'" in code or 'in "aeiou"' in code)
    if not rows["python"]["passed"] and py_has_def:
        rows["python"]["score"] = 1
        rows["python"]["detail"] += "; partial: plausible function present"
    t_ar = transcripts["arithmetic"]["completion"].replace(",", "")
    if not rows["arithmetic"]["passed"] and re.search(r"\b4\b", t_ar) and "change" in t_ar.lower():
        rows["arithmetic"]["score"] = 1
        rows["arithmetic"]["detail"] += "; partial: states 4 but not as $4"
    t_fa = transcripts["factual"]["completion"].lower()
    if not rows["factual"]["passed"] and ("scatter" in t_fa or "wavelength" in t_fa or "blue light" in t_fa):
        rows["factual"]["score"] = 1
        rows["factual"]["detail"] += "; partial: scattering/wavelength mention"
    t_lo = transcripts["logic"]["completion"].lower()
    if not rows["logic"]["passed"] and ("sam" in t_lo) and ("librarian" in t_lo) and ("punctual" in t_lo):
        rows["logic"]["score"] = 1
        rows["logic"]["detail"] += "; partial: mentions Sam/librarian/punctual"
    t_su = transcripts["summary"]["completion"].lower()
    if not rows["summary"]["passed"] and all(k in t_su for k in ("council", "bike lane", "main street")):
        rows["summary"]["score"] = 1
        rows["summary"]["detail"] += "; partial: core event present but missing facts or multi-sentence"
    t_fo = transcripts["formatting"]["completion"]
    if not rows["formatting"]["passed"] and all(c in t_fo.lower() for c in ("red", "blue", "yellow")):
        rows["formatting"]["score"] = 1
        rows["formatting"]["detail"] += "; partial: right colors, imperfect numbering/lines"
    for key, row in rows.items():
        row.setdefault("score", 2 if row["passed"] else 0)
    rows["_total"] = sum(r["score"] for r in rows.values() if isinstance(r, dict))
    return rows


def main():
    torch.set_num_threads(4)
    torch.cuda.set_per_process_memory_fraction(0.85, 0)
    tokenizer = AutoTokenizer.from_pretrained(str(BASE), local_files_only=True, trust_remote_code=False)
    assert tokenizer.chat_template is not None
    transcripts = {}
    scores = {}
    with torch.inference_mode():
        model, engine = wpg.load_engine(BASE)
        for tag, mask, _ in ARMS[:5]:
            if mask is not None:
                wpg.set_model(engine, mask, {})
            transcripts[tag] = generate_all(model, tokenizer, tag)
            scores[tag] = score_arm(transcripts[tag])
            print(f"SCORE {tag}: {scores[tag]['_total']}/12", flush=True)
        del engine, model
        torch.cuda.empty_cache()
        exported, exported_engine = wpg.load_engine(EXPORTED)
        assert exported.config.num_hidden_layers == 22
        tag = "model_rsi_det_22l"
        transcripts[tag] = generate_all(exported, tokenizer, tag)
        scores[tag] = score_arm(transcripts[tag])
        print(f"SCORE {tag}: {scores[tag]['_total']}/12", flush=True)
        del exported, exported_engine, tokenizer
        torch.cuda.empty_cache()
    result = dict(
        settings=dict(do_sample=False, max_new_tokens=160, dtype="bfloat16",
                      trust_remote_code=False, chat_template=True, use_cache=True),
        transcripts=transcripts, scores=scores,
    )
    out = Path(os.environ["TMPDIR"], "chat_coherence_diag.json")
    out.write_text(json.dumps(result, indent=1))
    print("RESULT_FILE", out, flush=True)
    wpg.detach_report("chat_diag")


if __name__ == "__main__":
    main()
