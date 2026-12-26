from pathlib import Path
import sys
src,dest=map(Path,sys.argv[1:])
s=(src/'verify_results.py').read_text()
def replace(start, end, val):
    global s
    i=s.index(start)
    s=s[:i]+val+s[s.index(end,i):]
s=s.replace('l2_factored_supersymbol','l2_supersymbol')
replace('    "lhsq_random','\n)', '''    "lhsq_anon_spatial",
    "alpha_lru_only",
    "alpha_lru_l2",''')
s=s.replace('    by_arm = {}','''    by_arm = {}
    alpha = meta["arms"][ARMS[-1]]
    trials = alpha["calibration"]
    best = min(trials, key=lambda t: (t["bits"], t["f"], t["k"]))
    require((alpha["f"], alpha["k"]) == (best["f"], best["k"]), "selection")
    for t in trials:
        close(t["bits"], t["macro_bits"] + t["miss_bits"])
    for field in ("closed", "k", "f", "misses", "hits", "reset", "calibration"):
        require(alpha[field] == meta["arms"][ARMS[4]][field], "pointer control")
    opened = alpha["hits"] + alpha["misses"]
    require(0 < opened <= meta["l1"][1], "open tokens")
    close(alpha["hit_rate"], alpha["hits"] / opened)
    close(alpha["miss_rate"], alpha["misses"] / opened)
    if name == "grammar":
        require(alpha["misses"] == 4096 and 6*2048 <= alpha["hits"] <= 12*2048, "bindings")
    else:
        require(meta["l1"] == [2987207,233462] and meta["raw_sha256"][1] ==
                "f119becbb5de0f350bc964691bfc2e65f43a5ed0e78f4aa95e39bbb3a3360ad1", "source split")''')
s=s.replace('== int(spatial) * meta["l1"][1],','''== (alpha["misses"] if arm in ARMS[4:] else int(spatial)*meta["l1"][1])
                and r["header_bits"] == 64 + meta["literal_bits"],''')
s=s.replace('        ok = mean(diffs) >= margin','''        needed = arm in (ARMS[:4] if name == "grammar" else (ARMS[0], ARMS[1], ARMS[3]))
        require(needed == pair["required"], "gate scope")
        ok = mean(diffs) > 0 and mean(diffs) >= margin''')
s=s.replace('        passed &= ok','        if needed:\n            passed &= ok')
s=s.replace('        ("runtime",','        ("codec", "verify_alpha_lru_exact_q.py"),\n        ("runtime",')
replace('    g = run["corpora"]','    require(run["gate_b"]','''    require("3080" in run["device"] and run["seeds"] == SEEDS, "device and seeds")
    flop_target = {64:2138088407040,208:8774316195840}[width]
    require(all(r["flops"] == flop_target for r in run["runs"]), "compute target")
    c = run["corpora"]["cpython"]["arms"][ARMS[-1]]
    close(c["ratio"],run["gate_a"]["cpython_ratio"])
    close(c["hit_rate"],run["gate_a"]["cpython_hit_rate"])
    a = c["ratio"] <= 0.72 and c["hit_rate"] >= 0.5
    require(run["gate_a"]["passed"] == a, "gate A")
    b = check_corpus(run, "grammar", 0.05, params)
    b &= check_corpus(run, "cpython", 0, params)
''')
(dest/'verify_results.py').write_text(s)
