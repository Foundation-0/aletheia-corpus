"""Literal text, including chat delimiters, fixed before cue audit."""
OPTIONS = [
    "Classify the speaker's commitment regarding the central relationship.\nA = valid at present\nR = valid in the past and since discontinued\nN = insufficient evidence for either conclusion\nConsider the meaning of the entire sentence. Choose A, R or N.\nSentence: {clause}",
    "Read carefully: {clause}\nWhat does the author establish about the relationship?\nA. It holds at present.\nR. It once held and has since ceased.\nN. The author does not establish either of these.\nRespond with one letter.",
    "Sentence: {clause}\nDecide the actual status of the underlying relationship based on this sentence. Resolve the scope of any negation.\nA: current fact\nR: past fact, since discontinued\nN: anything else, including denial, speculation or hearsay\nSelect one letter."
]
DIRECTION = "Read this sentence: {clause}\nWhich interpretation matches the direction of the relationship, irrespective of its truth?\nA. {src} has {dst} as {rel}.\nB. {dst} has {src} as {rel}.\nChoose A or B."
def wrap(s):
    return "<|im_start|>user\n"+s+"<|im_end|>\n<|im_start|>assistant\n"
