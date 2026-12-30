"""Blueprint D deterministic rubric with namespaced Python execution."""
import re

from common_e import CFG
from mbpp_sandbox import verify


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


def check_python(text):
    code = extract_python(text)
    if code is None:
        return False, "no count_vowels function"
    cases = [("hello", 2), ("AEIOU", 5), ("bcdfg", 0), ("", 0),
             ("Python 3.11!", 1), ("aAaEeIiOoUu", 11)]
    tests = [f"assert count_vowels({argument!r}) == {expected!r}" for argument, expected in cases]
    passed = verify(code, tests)
    return passed, "six deterministic execution cases"


PROMPTS = CFG["chat"]["prompts"]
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
