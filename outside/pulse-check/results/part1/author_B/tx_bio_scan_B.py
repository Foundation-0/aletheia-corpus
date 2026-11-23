"""Counts only: keyword-stem hit counts per transcript file, and hits per MB."""
import os, re, sys, json
ROOT = sys.argv[1]
TD = os.path.join(ROOT, "transcripts")
STEMS = {"cancer": r"(?i)\bcancer\w*", "tumor": r"(?i)\btumou?r\w*", "oncolog": r"(?i)\boncolog\w*",
         "carcinoma": r"(?i)\bcarcinoma\w*", "chemo": r"(?i)\bchemotherap\w*", "metasta": r"(?i)\bmetasta\w*",
         "patient": r"(?i)\bpatient\w*", "clinical": r"(?i)\bclinical\w*", "tcga_like": r"(?i)\b(tcga|oncotree|pembrolizumab|glioma|melanoma|leukemi\w*|lymphoma)\b"}
out = {}
for a in sorted(os.listdir(TD)):
    for fn in sorted(os.listdir(os.path.join(TD, a))):
        t = open(os.path.join(TD, a, fn), "rb").read().decode("utf-8", "replace")
        out[a] = {k: len(re.findall(p, t)) for k, p in STEMS.items()}
        out[a]["MB"] = round(len(t) / 1e6, 1)
print(json.dumps(out, sort_keys=True))
