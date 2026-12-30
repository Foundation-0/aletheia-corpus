import json, sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).parent))
from peel_a import GAINS, STUDIES, REL, BASE_A, byte_class
import pilot_a_stage1 as pilot
from safetensors.numpy import load_file

A = load_file(str(REL/"grad_only.safetensors"))["A"]
B = load_file(str(REL/"grad_only.safetensors"))["B_folded"]
out = {}
for s in STUDIES:
    rows = pilot.study_inputs(s)
    feats = load_file(str(REL/f"{s}.features.safetensors"))["hidden"].reshape(-1, 1536)
    y = pilot.bytes_xy(rows)[1].reshape(-1)
    H = feats @ A.T
    rec = {}
    for k in range(8):
        rec[str(k)] = dict(mean=float(H[:, k].mean()), sd=float(H[:, k].std()),
                           frac_pos=float((H[:, k] > 0).mean()))
    # k=3 activation by target class (signed mean)
    byc = {}
    for c in sorted(set(byte_class(int(b)) for b in y)):
        m = np.array([byte_class(int(b)) == c for b in y])
        byc[c] = dict(n=int(m.sum()), Ah3_mean=float(H[m, 3].mean()), Ah3_absmean=float(np.abs(H[m, 3]).mean()))
    out[s] = dict(H_stats=rec, a3_by_target_class=byc)
    print(s, "Ah3 mean/sd/fracpos:", rec["3"], " byclass:", byc)
(BASE_A/"why_peel_a"/"probe_a3.json").write_text(json.dumps(out, indent=1))
