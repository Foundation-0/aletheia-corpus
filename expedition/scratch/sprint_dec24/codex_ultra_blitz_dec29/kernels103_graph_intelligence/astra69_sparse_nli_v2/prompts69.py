"""Five frozen clause-only questions, in scoring order."""
AXES = ("attrib", "hypo", "pos", "revoke", "negate")
QUESTIONS = (
    "Does this sentence quote, cite, or report another person, letter, diary, note, record, rumour, or outside source rather than stating something directly in the narrator's own voice?",
    "Is this sentence hypothetical, conditional, speculative, uncertain, a wish, or an open question rather than stating an actual fact?",
    "Setting aside who said it or whether it is hypothetical, does the sentence state that {y} currently holds or just took the role of {x}'s {r}?",
    "Setting aside who said it or whether it is hypothetical, does the sentence state that {y}'s role as {x}'s {r} ended, stopped, was revoked, or that {y} stepped down or was dismissed?",
    "Does the sentence deny, reject, or rule out that {y} is {x}'s {r} (for instance saying 'not {y}', 'never', 'no longer', or that someone else holds the role)?",
)
PROMPTS = tuple(
    "<|im_start|>system\nUse only the given sentence. Answer Yes or No.<|im_end|>\n"
    "<|im_start|>user\nSentence: {clause}\n" + q + "<|im_end|>\n<|im_start|>assistant\n"
    for q in QUESTIONS
)
ANSWERS = [[prefix+v for prefix in ("", " ") for v in (w, w.lower(), w.upper())]
           for w in ("Yes", "No")]

def zero_shot(q):
    a,h,p,r,n=q
    e=min(-a,-h)
    return [min(e,p,-n,-r), min(e,r), min(e,n), max(a,h,min(-p,-r,-n))]
