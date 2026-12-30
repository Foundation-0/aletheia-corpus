"""Frozen schedule and exact finite seed-level decisions. No selectable thresholds."""
import math
import statistics

SEEDS = (1601,1607,1609,1613,1619,1621,1627,1637)
ENDPOINTS = ("T2/64","T2/128","T3/32")
CASES = ("T1/3","T2/32",*ENDPOINTS)
CONTROLS = ("A","B","D","C")
FAMILY = len(ENDPOINTS)*len(CONTROLS)
MEMORY_LIMIT = 4*1024**3
FULL = dict(seeds=SEEDS, updates=256, warmup=16, batch=96, test=384)
SMOKE = dict(seeds=SEEDS[:2], updates=4, warmup=1, batch=24, test=48)
REPEATS = 2


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def paired(deltas, n):
    # Exact upper-tail sign test against improvement of at most two points.
    # Ties are non-wins. No permutations or tokens counted as seeds.
    wins = sum(50*d > n for d in deltas)
    trials = len(deltas)
    numerator = sum(math.comb(trials,k) for k in range(wins,trials+1))
    denominator = 2**trials
    return dict(delta_hits=deltas, mean_delta=sum(deltas)/(n*trials), wins=wins,
                p_sign=numerator/denominator, family_corrected=min(1,FAMILY*numerator/denominator),
                significant=trials >= 3 and 20*FAMILY*numerator <= denominator
                and 50*sum(deltas) > n*trials)


def assess(records, timings, smoke, telemetry):
    schedule = SMOKE if smoke else FULL
    seeds,n = schedule["seeds"],schedule["test"]
    arms = ("F",*CONTROLS)
    index = {(r["seed"],r["arm"],r["case"]):r for r in records}
    expected = {(seed,arm,case) for seed in seeds for arm in arms for case in CASES}
    check(set(index) == expected and len(records) == len(expected), "incomplete accuracy grid")
    for row in records:
        for key in ("hits","scrambled"):
            check(len(row[key]) == 4 and all(type(v) is int and 0 <= v <= n for v in row[key]),
                  "bad counts")
    null = {}
    for case in CASES:
        classes = {"T1":2,"T2":24,"T3":4}[case[:2]]
        for arm in arms:
            hits = sum(sum(index[s,arm,case]["scrambled"]) for s in seeds)
            total = 4*n*len(seeds)
            null[case+"/"+arm] = dict(accuracy=hits/total, chance=1/classes,
                                      within_3pp=100*abs(classes*hits-total) <= 3*total*classes)
    null_ok = all(item["within_3pp"] for item in null.values())
    t1 = [index[s,"F","T1/3"] for s in seeds]
    gram_ok = all(row["gram_hits"] == [n//2]*4 for row in t1)
    oracle_ok = all(row["core_hits"] == [n]*4 for row in t1)
    learned = min(min(row["hits"]) for row in t1)
    separation = gram_ok and oracle_ok and 20*learned >= 19*n
    comparisons = {}
    for case in ENDPOINTS:
        for arm in CONTROLS:
            deltas = [min(index[s,"F",case]["hits"]) - min(index[s,arm,case]["hits"]) for s in seeds]
            comparisons[case+"/"+arm] = paired(deltas,n)
    beats_main = all(v["significant"] for k,v in comparisons.items() if k[-1] in "ABD")
    vs_random = [v for k,v in comparisons.items() if k.endswith("/C")]
    specificity = all(v["significant"] for v in vs_random)
    if any(v["mean_delta"] <= 0 for v in vs_random):
        specific_status = "FANO_SPECIFICITY_FALSIFIED"
    elif not specificity:
        specific_status = "INSUFFICIENT_EVIDENCE"
    else:
        specific_status = "PASS"
    time_index = {(r["seed"],r["arm"],r["task"]):r["ms_per_step"] for r in timings}
    expected_times = {(s,a,t) for s in seeds for a in arms for t in ("T1","T2","T3")}
    check(set(time_index) == expected_times and len(timings) == len(expected_times) and
          all(math.isfinite(v) and v > 0 for v in time_index.values()), "incomplete timing grid")
    ratios = {t:statistics.median(time_index[s,"F",t]/time_index[s,"A",t] for s in seeds)
              for t in ("T1","T2","T3")}
    hardware_ok = False
    if not smoke:
        check(telemetry["nvml_samples"] >= 2 and telemetry["exit_allocated_bytes"] == 0,
              "missing telemetry or memory retained")
        check(all(math.isfinite(telemetry[k]) and telemetry[k] > 0 for k in
                  ("nvml_avg_power_w","energy_j_per_tok","energy_wh_run","peak_allocated_bytes",
                   "peak_reserved_bytes","nvml_board_peak_bytes")), "invalid telemetry")
        hardware_ok = ("RTX 3080" in telemetry["board"] and
                       max(telemetry["peak_allocated_bytes"],telemetry["peak_reserved_bytes"],
                           telemetry["nvml_board_peak_bytes"]) < MEMORY_LIMIT
                       and max(ratios.values()) <= 1.10)
    # assess() is reached only after sealed R4, structural checks, finite
    # outcomes, cleanup, and identical replay digests have all succeeded.
    gates = {"KG-1":"PASS", "KG-2":"PASS" if separation else "KILL",
             "KG-3":"SMOKE_ONLY" if smoke else ("PASS" if beats_main and null_ok else "KILL"),
             "KG-4":"SMOKE_ONLY" if smoke else specific_status,
             "KG-5":"UNMEASURED_CPU" if smoke else ("PASS" if hardware_ok else "KILL")}
    return dict(gates=gates, stage1_pass=not smoke and all(v == "PASS" for v in gates.values()),
                scrambled_null=null, null_ok=null_ok, t1=dict(gram_only=gram_ok,core=oracle_ok,
                learned_min=learned/n), paired=comparisons, specificity_diagnostic=specific_status,
                median_candidate_to_mha_ms_ratio=ratios)
