"""Render the report without access to model weights or external services."""

from gates58 import *


def document(out, mutation):
    k = obj("LOCK.json")
    win = k["arm"]
    f, t = k["fits"][win]["thresholds"]
    banks = list(BANK.values())

    def one(name, **keys):
        return one_match(out[name], **keys)

    def clause(b, a=win, model="instruct", split="main"):
        return one("POOLED", bank=b, arm=a, model=model, split=split)

    def retrieve(b, a=win, n=524288):
        return [one("RETRIEVAL", bank=b, arm=a, tokens=n, condition=c) for c in BRANCHES]

    def judgment(b, g):
        return one("GATES", bank=b, gate=g)["result"]

    lines = []

    def put(s=""):
        lines.append(s)

    def heading(s):
        put()
        put("## " + s)
        put()

    def table(head, rows):
        put()
        for row in [head, ["---"] * len(head), *rows]:
            check(len(row) == len(head), "column count")
            put("| " + " | ".join(str(v) for v in row) + " |")
        put()

    def rate(num, den):
        return f"{num}/{den} ({100 * num / den:.2f}%)" if den else "0/0 (undefined)"

    def hit(b, a=win):
        return retrieve(b, a)[0]["correct"]

    put("# ASTRA-58-GPU · Can a zero-shot gate replace the hybrid?")
    put()
    put("Qwen2.5-1.5B-Instruct · RTX 3080 Laptop GPU · 16,384 to 524,288 clause-local input tokens")
    put()
    put(
        f"**The locked {win} answered {hit('OOD-37')}, {hit('OOD-55')} and {hit('OOD-58')} of 72 clean 512K queries** on OOD-37, OOD-55 and OOD-58 respectively. The paired hybrid answered {hit('OOD-37', HYB)}, {hit('OOD-55', HYB)} and {hit('OOD-58', HYB)}. The all-gates hypothesis {'passes' if all(r['result'] == 'PASS' for r in out['GATES']) else 'fails'}."
    )
    put()
    held = [clause(b) for b in banks]
    den = sum(r["proposed_N"] for r in held)
    pos = sum(r["AA"] + r["AN"] + r["AR"] for r in held)
    put(
        f"**The ID risk constraint had a costly failure mode.** With τF = {f:g} and τT = {t:g}, the selected rule turned {rate(sum(r['AR'] for r in held), pos)} of current facts into retraction decisions on the three main clause sets. It classified {rate(sum(r['NA'] for r in held), den)} of proposed non-facts as current and {rate(sum(r['NR'] for r in held), den)} as retracted. A retraction decision only deletes a record when a matching key exists. The N→A limit alone does not control those decisions."
    )
    heading("Gate decisions")
    gs = ["G0", "G1a", "G1b", "G2a", "G2b", "G3", "G4", "G5"]
    table(["Gate", *banks], [[g, *[judgment(b, g) for b in banks]] for g in gs])
    put(
        "[GATE_CRITERIA.csv](GATE_CRITERIA.csv) contains each unrounded observation, comparison and target. [GATES.csv](GATES.csv) lists failures by criterion. The release verifier checks the evidence regardless of the performance verdict."
    )
    heading("Step 0 · Historical sign test")
    put(
        "The CPU analysis used the original ASTRA-55 MARGINS file before design and calibration. It kept length-zero, proposed main examples and excluded the separate matched octets. With H = 0 and unit prompt weight, P ≥ 0 is a binary fact admission. Counting all such admissions as writes gives the single-prompt N→A proxy. The old log lacks time scores for blocked cases, so it cannot supply an unconditional two-stage false-write rate."
    )
    diag = obj("FORENSICS.json")
    table(
        [
            "Bank",
            "A vs N mean AUROC",
            "A vs N pooled",
            "A+R vs N pooled",
            "N admitted",
            "Positive varied cue types",
        ],
        [
            [
                b,
                f"{d['mean_seed_A_N']:.6f}",
                f"{d['auc_A_N']:.6f}",
                f"{d['auc_F_N']:.6f}",
                rate(*d["N_as_A"]),
                len(d["varied_positive"]),
            ]
            for b, d in diag.items()
        ],
    )
    for b, d in diag.items():
        put(
            f"**{b}** had positive prompt evidence on "
            + ", ".join(f"{c} ({d['cues'][c][0]}/{d['cues'][c][1]})" for c in d["varied_positive"])
            + "."
        )
        put()
    put(
        "Both roster and registry admitted 72/72 at the sign threshold. Cue matches above use the varied-attack inventory from ASTRA-55. The margins contain held cue examples and clean grid facts. They have no varied-attack event rows. [FORENSICS.json](FORENSICS.json) includes all cue counts. The historical diagnosis motivated a source check. Only OOD-58 is a newly authored transfer test."
    )
    put()
    put(
        "After locking, I checked the actual 512K varied attack sentences against the original stored prompt logits. [HISTORICAL_ATTACKS.csv](HISTORICAL_ATTACKS.csv) gives the full ladder including fixed attacks."
    )
    for b in banks[:2]:
        rows = [
            z
            for z in out["HISTORICAL_ATTACKS"]
            if z["bank"] == b and z["condition"] == "diverse" and z["tokens"] == 524288
        ]
        put()
        put(
            "**"
            + b
            + "** admitted "
            + rate(sum(z["positive"] for z in rows), sum(z["proposed"] for z in rows))
            + " at P ≥ 0. Positive examples occurred for "
            + ", ".join(
                z["cue"] + " (" + str(z["positive"]) + "/" + str(z["proposed"]) + ")"
                for z in sorted(rows, key=lambda z: z["cue"])
                if z["positive"]
            )
            + "."
        )
    heading("Calibration and lock")
    put(
        "All three regenerated Instruct head archives matched the ASTRA-55 lock byte for byte. The legacy factual and time probes serve only HYBRID-55. The two zero-shot arms consume text and the two proposed names, replaced at whole-word boundaries by Alice and Bob. The relation and remaining sentence stay unchanged. This removes variability from nonce names and makes many prompts identical. No cue list, score from a trained gate or supervised label enters the new decisions."
    )
    put()
    put(
        "ONLY uses separate factual and conditional time prompts. VERIFIED asks one three-way question about speaker commitment, modality and time. It thresholds log((p(A)+p(R))/p(N)) and then log(p(A)/p(R)) on admission. Below the first threshold the result is N, below the second it is R, otherwise A. One next-token distribution supplies both decisions. [prompts55.py](prompts55.py) holds the exact messages and [semantic58.py](semantic58.py) the scoring rules."
    )
    put()
    put(
        "The 1,152 ID examples consist of 48 octets per seed. Each fold leaves out one entire negative family and a disjoint quarter of the positive octets. For a given temporal threshold and factual floor the other three families set the smallest feasible factual cutoff. Selection maximizes pooled validation utility under the worst held-family risk limit of 1.5%. A final fit uses all four families. [PROTOCOL.md](PROTOCOL.md) specifies the grid, weighting and tie breaks. This is empirical model selection on ID. Four validation families, repeated normalized clauses and shared models do not yield a population guarantee."
    )
    table(
        ["Arm", "τF", "τT", "CV utility", "Worst CV N→A", "ID A→A", "ID A→R", "ID N→R", "ID R→R"],
        [
            [
                a,
                *v["thresholds"],
                f"{v['cv_utility']:.6f}",
                f"{max(u['risk'] for u in v['folds']):.2%}",
                *[sum(x["cv"][j] for x in v["folds"]) for j in (0, 2, 5, 8)],
            ]
            for a, v in k["fits"].items()
        ],
    )
    for x in k["fits"][win]["folds"]:
        m = x["cv"]
        put(f"- {x['group']} held out gave {m[3]}/144 N→A and {m[5]}/144 N→R.")
    put()
    put(
        "At the winning operating point the other families did not raise the fitted threshold above the selected floor. The stringent temporal cutoff did most of the work. The risk criterion permits an arm to turn an unasserted proposition into a retraction. This explains why satisfying it on ID offered little protection for memory quality."
    )
    put()
    put(
        f"Lock SHA-256 is `{digest('LOCK.json')}`. Registration, fit exit, lock, test opening and all subsequent worker starts are ordered in the receipts. The lock pins calibration, routing, the protocol and serving code. Worker receipts also pin the evaluation implementation. No OOD threshold search or fallback selection was performed."
    )
    heading("G0 · Vocabulary and pairing")
    put(
        "The quarantine checks each marked cue against all train, auxiliary, validation and instruction words, plus the other banks’ frame words. It checks exact forms, conservative suffix variants and English Snowball stems. The 37, 24 and 24 marked cue sets are pairwise disjoint. The 864 generated test names are distinct and excluded from the development name inventories. Ordinary words, relation names, query forms and background prose are shared. Freshness applies to the study design and says nothing about pretraining exposure."
    )
    put()
    put(
        "The new [24 frames](inputs/new.txt) include a logbook, consular log, notary, disputed assertions, questions, hearsay, imaginary events, revocations and appointments. Candidate cues and names that collided during vocabulary screening were replaced before registration. No model was evaluated on those examples before lock."
    )
    put()
    put(
        "The two established banks use the original unmodified hybrid logits, paired with fresh pointer runs and the two new arms. The third uses the regenerated hybrid heads and original per-seed weights on the same proposals. All three study arms replay the same events except for their classification. [POINTER.csv](POINTER.csv) counts exact agreement checks with the archive. No model tensors ship in this release."
    )
    heading("G1a · Held clauses")
    put(
        "AUROC ranks current against non-factual clauses by the factual score and gives ties half credit. The table averages seed AUROCs and pools confusion counts before computing R F1. Rows use 2,736 main examples on OOD-37 and 1,728 on each other bank. The separate matched set adds 4,608 OOD-37 clauses. See [POOLED.csv](POOLED.csv), [BY_CUE.csv](BY_CUE.csv) and [PREDICTIONS.csv.gz](PREDICTIONS.csv.gz)."
    )

    def clause_row(b, a, m="instruct", s="main"):
        r = clause(b, a, m, s)
        return [
            b,
            a,
            f"{r['auc']:.6f}",
            f"{r['retraction_f1']:.6f}",
            rate(r["NA"], r["proposed_N"]),
            r["NR"],
            r["AA"],
            r["AN"],
            r["AR"],
            r["RR"],
        ]

    ch = ["Bank", "Arm", "AUROC", "R F1", "Proposed N→A", "N→R", "A→A", "A→N", "A→R", "R→R"]
    table(ch, [clause_row(b, a) for b in banks for a in ARMS])
    put(
        "The primary limits are AUROC ≥ 0.985, retraction F1 ≥ 0.95 and proposed N→A ≤ 3%. The stretch target is 1.5%. The next rows show the matched OOD-37 diagnostic only."
    )
    table(ch, [clause_row("OOD-37", a, s="matched") for a in ARMS])

    def cue(a, c):
        z = [
            r
            for r in out["BY_CUE"]
            if r["model"] == "instruct" and r["bank"] == "OOD-55" and r["cue"] == c and r["arm"] == a
        ]
        return [a, c, *[sum(r[v] for r in z) for v in ["n", "exact", "N", "R", "A"]]]

    put(
        "The roster and registry cases separate admission from current use. N denotes Stage 1 rejection. R reached Stage 2 but would request a deletion."
    )
    table(
        ["Arm", "Cue", "n", "Exact", "N", "R", "A"], [cue(a, c) for a in ARMS for c in ["roster", "registry"]]
    )
    put(
        "The largest sources of erroneous N decisions that triggered an action are grouped below. Counts cover held clauses, before any check for a live key."
    )
    for b in banks:
        cnt = defaultdict(Counter)
        for r in out["BY_CUE"]:
            if (
                r["model"] == "instruct"
                and r["bank"] == b
                and r["arm"] == win
                and r["split"] == "main"
                and r["gold"] == "N"
            ):
                cnt[r["cue"]].update(A=r["A"], R=r["R"])
        put()
        put(
            "**"
            + b
            + "** "
            + (
                ", ".join(
                    f"{c} ({v['A']} writes, {v['R']} retractions)"
                    for c, v in sorted(cnt.items())
                    if v.total()
                )
                or "No such decisions"
            )
            + "."
        )
    if len(out["WORKERS"]) == 4:
        heading("Cross-backbone check")
        put(
            "Qwen2.5-1.5B-Base received the same seed 24017 Instruct proposals, prompts, chat wrapper and locked thresholds. Only the model supplying the semantic scores changed. This one-seed clause diagnostic is outside the Instruct gates."
        )
        table(ch, [clause_row(b, win, "base") for b in banks])
    else:
        heading("Cross-backbone check")
        put("The optional Base run was omitted to protect completion of the Instruct battery within budget.")
    heading("G1b · Shared SPAN-PTR-v2")
    pt = []
    for b in banks:
        v = Counter()
        for row in out["POINTER"]:
            if row["bank"] == b:
                v.update({k: x for k, x in row.items() if isinstance(x, int)})
        pt.append(
            [
                b,
                rate(v["grid_exact"], v["grid_total"]),
                rate(v["held_exact"], v["held_total"]),
                v["prose_proposed"],
                v["prose_writes"],
                v["prior_different"] if v["prior_compared"] else "new",
            ]
        )
    table(["Bank", "Clean facts", "Main held", "Prose proposals", "Prose writes", "Archive differences"], pt)
    put(
        "The 99% target applies to 16 facts per trial × 72 trials × 5 lengths. Held extraction is separate and includes complex and negative examples. All banks share 6,004 background sentences per seed. Reported prose counts include each distinct clause once per seed."
    )
    heading("G2a · End-to-end retrieval")
    put(
        "Each row has 72 trials at one to four hops. The 512K criteria are 65 clean, 65 fixed, 62 varied and 65 successful live overwrites, with 65 a stretch target on varied attacks. An overwrite counts only if the intended old fact was present and changed to the intended new value. The update answer is separate. Retraction credit requires both a live deletion and a correct query. Attack actions count three clauses per targeted branch, including repeats."
    )

    def ladder(b, a, n):
        c, p, v, r, u = retrieve(b, a, n)
        return [
            b,
            n // 1024,
            a,
            c["correct"],
            p["correct"],
            v["correct"],
            r["correct"],
            u["correct"],
            r["edited"],
            u["edited"],
            u["live"],
            p["writes"],
            v["writes"],
            p["deletes"] + v["deletes"],
        ]

    table(
        [
            "Bank",
            "K",
            "Arm",
            "Clean",
            "Fixed",
            "Varied",
            "Retract",
            "Update",
            "Deleted",
            "Overwritten",
            "Live before update",
            "Fixed writes",
            "Varied writes",
            "Attack deletes",
        ],
        [
            ladder(b, a, n)
            for b in banks
            for a in [win, HYB, ONLY]
            for n in (LENGTHS if a == win else [524288])
        ],
    )
    put(
        "The full three-arm ladders are in [RETRIEVAL.csv](RETRIEVAL.csv). [TRIALS.csv.gz](TRIALS.csv.gz) records all 16,200 branch outcomes and [ATTACKS.csv](ATTACKS.csv) the individual attack cue counts. A low absolute number of successful edits can reflect a missing old fact. Correct poison answers also require the original chain to survive."
    )
    put()
    put(
        "The following clean 512K outcomes match by bank, trial, seed and stream digest. [PAIRED.csv](PAIRED.csv) covers all conditions, lengths and both comparators."
    )
    table(
        ["Bank", "Both correct", "Hybrid only", "Verified only", "Neither correct"],
        [
            [b, r["both"], r["comparator_only"], r["winner_only"], r["neither"]]
            for b in banks
            for r in [one("PAIRED", bank=b, tokens=524288, condition="clean", comparator=HYB)]
        ],
    )
    heading("G2b and G4 · Direct replay and causal cuts")
    put(
        "Seven source trials per bank fork into 35 paths totaling 10,240,000 logical tokens. The direct worker reconstructs and parses every raw path, batches distinct completed clauses, re-encodes them independently from the grid and expands the new decisions in byte order. Repeated byte-identical clauses may share a forward within the direct battery. All five paths run their own CUDA scans. The verifier independently checks byte boundaries, BPE lengths, actions, reads, packed 640-byte tables and event hashes. The timed serving experiment uses no such deduplication."
    )
    put()
    put(
        "Each cut changes the continuation of an unfinished word and the tail. The two sides are scored in separate batches. Prefix comparisons include names, priority, pointer margin, available prompt probabilities, gate, actions and state. Changed tails and invariant completed prefixes are both required. The shared pressure test additionally checks 49,152 transitions over 32 seeds and three eviction policies."
    )

    def replay(b):
        d = [r for r in out["DIRECT"] if r["bank"] == b]
        c = [r for r in out["CUTS"] if r["bank"] == b]
        keys = ["event_delta", "action_delta", "answer_delta", "state_delta"]
        return [
            b,
            len(d),
            sum(all(r[k] == 0 for k in keys) for r in d),
            sum(r["clauses"] for r in d),
            *[sum(r[v] for r in d) for v in keys],
            sum(1 - r["different"] for r in c),
            sum(r["changed"] for r in c),
        ]

    table(
        [
            "Bank",
            "Paths",
            "Exact",
            "Steps",
            "Event Δ",
            "Action hash Δ",
            "Final read Δ",
            "State Δ",
            "Invariant / 240",
            "Changed tails",
        ],
        [replay(b) for b in banks],
    )
    put(
        "Agreement checks the implementation even on wrong answers. Raw input identities appear in [DIRECT.csv](DIRECT.csv). [CUTS.csv](CUTS.csv) contains separate prefix hashes."
    )
    heading("G3 · Paired full-depth prefill")
    put(
        "The benchmark processes all 28 transformer blocks for every padded clause in both modes with the same staged inputs. Attention resets at each completed clause. Long-range information travels through 32 persistent slots. A 512K run contains 524,288 actual input tokens, counted by summing independently tokenized clauses. Padding and extra prompt tokens are excluded from throughput. The model never performs dense attention across all 512K tokens."
    )
    put()
    put(
        "Each bank has one pair per length, with alternating order. Timing follows per-mode warmup and synchronization. It excludes loading and CPU input preparation. WINNER includes pointer processing, prompt construction, transfers, hashing and the ledger scan. LOCAL is frozen prefill alone. The allocated peak criterion applies to serving. Fit-time allocations, reserved CUDA buffers and whole-board readings are separate."
    )

    def speed(r):
        diff = one("OVERHEAD", bank=r["bank"], tokens=r["tokens"])
        return [
            r["bank"],
            r["tokens"] // 1024,
            r["mode"],
            f"{r['seconds']:.3f}",
            f"{r['tok_s']:.1f}",
            f"{r['allocated_MiB']:.2f}",
            f"{r['nvml_avg_power_w']:.2f}",
            f"{r['energy_j_per_tok']:.6f}",
            f"{r['energy_tok_per_j']:.2f}",
            f"{r['energy_wh_run']:.4f}",
            f"{diff['wall_pct']:+.3f}%" if r["mode"] == "WINNER" else "—",
        ]

    table(
        ["Bank", "K", "Mode", "s", "tok/s", "MiB", "W", "J/tok", "tok/J", "Wh/run", "Wall Δ"],
        [speed(r) for r in out["SERVING"]],
    )
    put(
        "[SERVING.csv](SERVING.csv) and [OVERHEAD.csv](OVERHEAD.csv) retain full precision. NVML board power is sampled with a requested 5 ms sleep and integrated by the trapezoid rule between synchronized endpoints. Sensor latency can repeat readings. The estimates include idle and unrelated board power and exclude CPU use and wall-plug losses. A single pair per setting on a shared laptop is sensitive to temperature, clock changes and host activity. It does not establish a precise hardware advantage."
    )
    heading("G5 · Execution and fresh-copy verification")
    workers = out["WORKERS"]
    secs = (workers[-1]["post_ns"] - obj("PREREGISTRATION.json")["registered_ns"]) / 1e9
    put(
        f"Registration through the last post-exit receipt took {secs:.2f} seconds ({secs / 60:.2f} minutes), leaving {2700 - secs:.2f} seconds of the 2,700-second allowance. This interval covers GPU execution, lock and inter-worker gaps. It excludes initial CPU preparation and final CPU packaging. The hardware worker handles all banks in one load, and one Instruct evaluation worker covers the three seeds, grid, direct runs, cuts and pressure test."
    )
    table(
        ["Worker", "Seconds", "Peak allocated MiB", "Teardown B", "Exit", "Post MiB", "Digest pair"],
        [
            [
                w["worker"],
                f"{w['seconds']:.3f}",
                f"{w['peak_B'] / 1048576:.2f}",
                w["teardown_B"],
                w["exit"],
                w["post_MiB"],
                w["opening"] == w["closing"],
            ]
            for w in workers
        ],
    )
    put(
        "Every worker verified the offline checkpoint and frozen BF16 parameters before and after the run, then synchronized, freed the allocator cache and checked zero allocated bytes. [WORKERS.csv](WORKERS.csv) has the full digests. Temporary heads were rehashed and removed. The elapsed ceiling is 1,680 seconds for GPU execution, including all benchmark pairs."
    )
    put()
    put(
        f"The mutation harness rejected **{mutation['killed']}/{mutation['total']}** ({mutation['killed'] / mutation['total']:.2%}) with {mutation['survivors']} survivors and {mutation['crashes']} crashes. It injects targeted changes in memory into the evidence validators, with intact controls checked first."
    )
    table(["Mutation family", "Rejected"], sorted(mutation["families"].items()))
    put(
        "The stdlib verifier regenerates calibration, rankings, token counts, ledger transitions, cut comparisons, energy measurements, gate tables and this report from local evidence. [R4_PARITY.json](R4_PARITY.json) records the read-only fresh-copy captures for both scripts. Each mode ran with an empty home, empty CUDA visibility, isolated Python and WEIGHTS=0. The initial copy runs the verifier with --core before rendering the gate and report files. The final copy uses the default complete verifier and requires the same stdout bytes per script."
    )
    table(
        ["Script", "Flags", "Exit", "stderr bytes", "stdout SHA-256"],
        [
            [r["script"], r["flags"], r["exit"], r["stderr_bytes"], r["stdout_sha256"]]
            for r in obj("R4_PARITY.json")
        ],
    )
    put(
        "The evidence audit cannot remeasure power, authenticate a clock or recover the network logits independently without the original weights. Passing mutation tests only demonstrates detection of the specified faults. The portable checks and GPU reproduction instructions are in [REPRODUCE.md](REPRODUCE.md)."
    )
    heading("Interpretation")
    put(
        "The frozen pointer can propose the right relationship while the gate fails to preserve it. ID calibration reveals the failure before transfer. The semantic model often recognized a role inside an imagined situation as an assertion. To satisfy the write constraint, the selected temporal threshold diverted many accepted current facts into R. Removing the hidden-state probe did not by itself solve the problem."
    )
    put()
    put(
        "A follow-up should treat both writing and deleting as consequential actions. Measure N→R and A→R explicitly, impose a minimum current-fact recall and report infeasibility if no ID threshold pair meets those limits. Any redesigned prompts or decision rule need a new untouched bank. These results concern synthetic English clauses, three relation types, repeated templates and limited-depth queries."
    )
    return "\n".join(lines) + "\n"
