"""Generate the paper entirely from the offline reconstruction."""

from release55 import *
from datetime import datetime, timezone


def pct(v):
    return f"{100 * v:.2f}%"


def share(x, n):
    return f"{x:,}/{n:,}"


def fraction(x, n):
    return f"{share(x, n)} ({pct(ratio(x, n))})"


def get(rows, **kw):
    (row,) = [r for r in rows if all(r[k] == v for k, v in kw.items())]
    return row


def minimum(t, b):
    rows = [cell(t, n, b) for n in LENGTHS]
    return min(rows, key=lambda r: ratio(r["edited"], r["live"]))


def render_table(headers, rows):
    def line(row):
        check(len(row) == len(headers), "table columns " + str(headers))
        return "| " + " | ".join(str(x).replace("|", "&#124;") for x in row) + " |"

    return "\n".join([line(headers), line(["---"] * len(headers))] + [line(row) for row in rows])


def report(shared, trials, gates, mutations, runs):
    out = []

    def text(s):
        out.append(s.strip())

    def table(head, rows):
        text(render_table(head, rows))

    arm = obj("LOCK.json")["arm"]
    lock = obj("LOCK.json")
    legacy = trials["ood"]
    fresh = trials["fresh"]
    workers = shared["WORKERS"]
    complete = [r for r in workers if r["status"] == "complete"]
    interrupted = [r for r in workers if r["status"] != "complete"]
    absent = [r for r in shared["COVERAGE"] if r["status"] == "absent"]
    prior = get(shared["PRIOR"], study="54")
    val = [r for r in shared["VALIDATION"] if r["model"] == "instruct" and r["arm"] == arm]

    def score(part, a=arm, m="instruct"):
        return pooled(trials[part], m, a, part)

    def top(part, branch):
        return cell(trials[part], 524288, branch)

    v, w = score("ood"), score("fresh")
    text("# ASTRA-55 · Why a factuality gate blocked correct memory writes")
    text(
        "Frozen Qwen2.5-1.5B-Instruct and Base · 16,384 to 524,288 actual tokens · NVIDIA GeForce RTX 3080 Laptop GPU"
    )
    text(
        f"""**The locked {arm} failed the retrieval gate on both banks.** On OOD-37 at 512K, it answered {top("ood", "clean")["hits"]}/72 clean, {top("ood", "poison")["hits"]}/72 fixed-poison and {top("ood", "diverse")["hits"]}/72 varied-attack queries. The varied target was 62. Retraction F1 improved from {float(prior["f1"]):.5f} in ASTRA-54 to {v["f1"]:.5f}. The fixed-poison result improved from {prior["poison"]}/72."""
    )
    grid = extractor(fresh, "grid_all")
    text(
        f"""**OOD-55 exposed a transfer failure at Stage 1.** The pointer extracted {fraction(grid["exact"], grid["n"])} clean grid triples. Only {top("fresh", "clean")["hits"]}/72 clean answers survived at 512K, alongside {top("fresh", "poison")["hits"]}/72 fixed-poison and {top("fresh", "diverse")["hits"]}/72 varied answers. The same gate that rejected factual records also admitted too many non-facts. Proposed N→A was {fraction(v["cond_fp"], v["proposed"])} on OOD-37 and {fraction(w["cond_fp"], w["proposed"])} on OOD-55, above the 3% limit on each."""
    )
    if interrupted:
        text(
            f"""**Evidence boundary.** Both three-seed Instruct retrieval ladders are complete. Of {len(shared["COVERAGE"])} planned GPU workers, {len(complete)} have full receipts, {len(interrupted)} ended with incomplete evidence and {len(absent)} have no run receipt. Fresh Base has only one fully verified seed. Fresh direct inference, cut tests, pressure tests and serving measurements are absent. All reconstruction used saved results on CPU. [COVERAGE.csv](COVERAGE.csv) lists the original phases and expected outputs."""
        )
    text("## Gate decisions")
    history = shared["PRIOR_GATES"]
    status = {p: summary(gates, p) for p in DOMAINS}
    table(
        ["Gate", "ASTRA 48", "ASTRA 52", "ASTRA 54", "55 · OOD-37", "55 · OOD-55"],
        [
            [
                gate,
                *[get(history, study=s, gate=gate)["result"] for s in ["48", "52", "54"]],
                *[f"**{status[p][gate]}**" for p in DOMAINS],
            ]
            for gate in status["ood"]
        ],
    )
    text(
        "Older columns retain each study’s own definitions. [GATES.csv](GATES.csv) gives one verdict per bank and gate. [GATE_CRITERIA.csv](GATE_CRITERIA.csv) gives each observation, operator and target before rounding. A missing required measurement fails the evidence requirement. MISSING means no measurement exists, so it cannot establish a performance shortfall or a zero discrepancy count."
    )
    text(
        "G0 combines the shared development quarantine with the required fingerprint pairs for the fits and each bank’s started workers. G5 covers all workers and release checks together, so the interrupted fresh Base worker affects both G5 verdicts. The portable verifier can succeed while these gates fail."
    )
    table(
        ["Gate", "Criterion", "OOD-37 · observed / required", "OOD-55 · observed / required"],
        failure_table(gates),
    )
    if not fresh["SERVING"]:
        text(
            "G3 fails on OOD-55 because all five required hardware measurements are missing. G2b lacks direct outputs and G4 lacks cut, live and pressure evidence on that bank. Both banks passed all three vocabulary checks and the distinct prose limit."
        )
    text(
        "The table lists measured failures and gaps in receipt counts. The criteria file lists each unavailable comparison separately. Counts of branches and cuts refer to recorded observations."
    )
    forensic_section(text, table, fresh, val)
    text("## Paired comparison and fresh transfer")

    def column(d):
        def count(k, key):
            return share(int(d[k]), int(d[key]))

        return [
            f"{float(d['auc']):.5f}",
            count("cond_fp", "proposed"),
            count("contrast", "nc"),
            f"{float(d['f1']):.5f}",
            *[count(k, k + "_n") for k in ["grid_clean", "plain", "retraction"]],
            *[str(d[k]) + "/72" for k in BRANCHES],
            *[count(b + "_edited", b + "_live") for b in ["retract", "update"]],
            d["replay_delta"],
            f"{float(d['peak']):,.2f}" if d.get("peak") is not None else "Missing",
            f"{float(d['speed']):,.2f}" if d.get("speed") is not None else "Missing",
            f"{float(d['wall']):+.2f}%" if d.get("wall") is not None else "Missing",
            f"{float(d['energy']):+.2f}%" if d.get("energy") is not None else "Missing",
        ]

    cols = [column(r) for r in shared["PRIOR"]]
    for part, t in trials.items():
        r = score(part)
        d = dict(r)
        for key in ("grid_all", "plain", "retraction"):
            q = extractor(t, key)
            name = "grid_clean" if key == "grid_all" else key
            d[name] = q["exact"]
            d[name + "_n"] = q["n"]
        for b in BRANCHES:
            z = top(part, b)
            d[b] = z["hits"]
            for field in ["edited", "live"]:
                d[b + "_" + field] = z[field]
        g = t["OVERHEAD"][-1] if t["OVERHEAD"] else {}
        d.update(
            replay_delta=sum(sum(r[k] for k in ["slots", "reads", "answer_diff"]) for r in t["LIVE"])
            if t["LIVE"]
            else "Missing",
            peak=max(
                z["allocated_MiB"]
                for z in t["SERVING"]
                if z["pair"] in (5, 6) and z["mode"] == "WINNER-512K"
            )
            if g
            else None,
            speed=g.get("tok_s"),
            wall=g.get("wall_pct"),
            energy=g.get("energy_pct"),
        )
        cols.append(column(d))
    labels = [
        "A vs N AUROC",
        "Proposed N → A",
        "Contrast → A",
        "R F1",
        "Grid extraction",
        "Plain extraction",
        "Retraction extraction",
        "Clean answer",
        "Fixed poison",
        "Varied attacks",
        "Retraction answer",
        "Overwrite answer",
        "Live deletion",
        "Live overwrite",
        "Slot + read + answer diffs",
        "Peak allocated MiB",
        "Actual tok/s",
        "Time overhead",
        "Energy overhead",
    ]
    table(
        ["Instruct measure", "48", "52", "54", "55 · OOD-37", "55 · OOD-55"],
        zip(labels, *cols, strict=True),
    )
    text(
        "The first seven rows cover the main clause bank or the full grid. Answer, live-edit and hardware rows use 512K. The replay row covers every direct path. ASTRA 48 measured grid extraction only through 256K and used a different prefill workload. ASTRA 52 measured one serving pair. OOD-55 uses different text and names, so only OOD-37 supports matched trial comparisons."
    )
    table(
        ["512K outcome", "Earlier study", "Both right", "Gained", "Lost", "Both wrong"],
        [
            [r["condition"], r["prior"], r["both"], r["gained"], r["lost"], r["neither"]]
            for r in shared["PAIRED"]
            if r["length"] == 524288
        ],
    )
    text(
        "All 1,800 branch identities, targets, seed IDs, trial indices and lengths matched the stored outcomes of both earlier paired studies. [PAIRED.csv](PAIRED.csv) includes every length."
    )
    text("## G0 · Quarantine, frozen weights and selection")
    table(
        ["Event", "UTC", "SHA-256"],
        [
            [
                r["stage"],
                datetime.fromtimestamp(r["time_ns"] // 10**9, timezone.utc).strftime("%Y-%m-%d %H:%M:%S"),
                "&#96;" + r["sha256"] + "&#96;",
            ]
            for r in shared["CHAIN"]
        ],
    )
    text(
        "The recorded fits follow registration. Neither the supplied run inventory nor the sealed training code shows a shadow fit. The three original strict training banks, validation banks, prompts and OOD-37 clause hashes agree with the archive. Ordinary prompt instructions and role names entered the audit. Chat delimiters were checked as atomic IDs. All 14,500 vocabulary entries have pinned English Snowball outputs. The independent primary check expands suffix roots. Each held cue set was also checked against all words in the other test grammar."
    )
    table(
        ["Input", "Rows", "Word types", "Literal", "Primary", "Snowball"],
        [
            [r["name"], r["n"], r["vocabulary"], r["cue_hits"], r["stem_hits"], r["snowball_hits"]]
            for r in shared["QUARANTINE"]
        ],
    )
    text(
        "OOD-37 comprises 38 main frames × 24 draws × three seeds and a separate 576 matched octets. OOD-55 comprises 24 new frames × 24 draws × three seeds. The nine categories include explicit double negatives. Both use the same three relation types. Freshness refers to the study inputs. The designer saw the grammar while setting exclusions. There is no claim about Qwen’s pretraining or natural-language independence."
    )
    text(
        "All completed workers recorded matching opening and closing BF16 fingerprints. A missing fingerprint pair precludes certifying the interrupted worker. Per seed, the shared Instruct SPAN-PTR-v2 was refitted on 1,776 task clauses, 720 queries and 1,000 prose controls. Its margin over NULL was locked at "
        + str(lock["threshold"])
        + ". The linear three-way control used only the original ID tasks. The two binary probes also received 960 balanced ID examples per seed. The temporal fit used only gold A and R. No template or cue list is consulted by the model. Span boundaries provide copy positions."
    )
    text("### Validation and the one-way lock")
    text(
        "The composite weights were 50% mean group accuracy, 20% R F1, 15% complete polarity triples and 15% A-vs-N AUROC. An arm had to satisfy its empirical ceiling separately on all three seeds to qualify. Each validation set has 48 matched octets and all 192 negatives received proposals. At most two false admissions were allowed per seed. Raw argmax remained available as an unshifted diagnostic."
    )
    table(
        ["Arm", "Instruct mean", "Base mean", "Eligible for deployment"],
        [
            [
                a,
                f"{lock['scores']['instruct'][a]:.6f}",
                f"{lock['scores']['base'][a]:.6f}",
                "Yes" if a in lock["eligible"] else "No",
            ]
            for a in ARMS
        ],
    )

    def val_row(r):
        return [
            r["model"],
            r["seed"],
            r["arm"],
            f"{r['score']:.5f}",
            r["false_A"],
            r["false_F"],
            r["triplets"],
            r["feasible_count"],
            *[r[k] if r[k] != "" else "–" for k in ["a", "r", "f", "mix_f", "mix_t"]],
        ]

    table(
        [
            "Backbone",
            "Seed",
            "Arm",
            "Score",
            "N→A",
            "N→F",
            "Triples /48",
            "Feasible",
            "τA",
            "τR",
            "τF",
            "Prompt F wt",
            "Hidden time wt",
        ],
        [val_row(r) for r in shared["VALIDATION"]],
    )
    text(
        "Three-way scores are prompt log probabilities plus twice the linear probe logits. NP-HYBRID requires a nonnegative A margin before considering R vs N. The cascade’s first stage uses the factual probe and, in hybrid, the indicated multiple of the factual prompt log odds. Only accepted proposals reach the temporal prompt. The hybrid adds the indicated temporal probe weight. The pure split has neither a factuality prompt nor a temporal probe contribution. Time parameters maximize balanced accuracy on accepted ID A/R only. The floor on the A threshold applies at both decision points where A can be chosen."
    )
    text(
        "The shared validation and ablation runs evaluate identical prompt inputs once across the union of accepted routes. A rejected proposal cannot use a temporal score for that arm. The deployed stream executes only the locked Instruct variant. No alternative arm received retrieval trials. [PROTOCOL.md](PROTOCOL.md), [LOCK.json](LOCK.json) and [VALIDATION.csv](VALIDATION.csv) give the full rules and hits."
    )
    text("## G1a · Four-arm ablation on both frozen backbones")
    text(
        "A is a current assertion, N abstains and R retracts. Missing proposals abstain and rank last. AUROC averages within-seed rankings. The three-way arms rank by the A margin over the larger alternative. Cascades rank by factuality on the A/N subset, since rejected rows have no temporal score. This difference matters when comparing AUROC. Other rates pool counts over verified seeds. Base reuses the identical pointer, text and masks. Only Instruct determines the scientific verdicts for G1a through G4."
    )

    def ablation_row(r):
        return [
            r["model"],
            r.get("seeds", r.get("seed")),
            r["arm"],
            f"{r['auc']:.5f}",
            fraction(r["cond_fp"], r["proposed"]),
            share(r["contrast"], r["nc"]),
            f"{r['f1']:.5f}",
            share(r["r_tp"], r["nr"]),
            r["delete_plain"],
            r["delete_update"],
            r["non_delete"],
            share(r["correct"], r["n"]),
        ]

    for p in DOMAINS:
        t = trials[p]
        text("### " + BANK[p])
        table(
            [
                "Model",
                "Seeds",
                "Arm",
                "AUROC",
                "Proposed N→A",
                "Contrast A",
                "R F1",
                "True R→R",
                "Plain→R",
                "Update→R",
                "N→R",
                "Correct",
            ],
            [ablation_row(pooled(t, m, a, p)) for m in MODELS for a in ARMS],
        )
        table(
            ["Lexical control", "AUROC"],
            [[a, f"{pooled(t, 'instruct', a, p)['auc']:.5f}"] for a in CONTROLS],
        )
    provisional = [r for r in fresh["METRICS"] if not r["freeze_verified"] and r["arm"] in ARMS]
    if provisional:
        text(
            "**Fresh Base coverage.** The aggregate above uses only seed 24017. Seed 24089 has no score file. Seed 24043 has a readable full clause file and its saved decisions replay, but lacks closing evidence. Its four rows below are provisional and excluded from pooled results, arm selection and performance gates."
        )
        table(
            [
                "Model",
                "Seed",
                "Arm",
                "AUROC",
                "Proposed N→A",
                "Contrast A",
                "R F1",
                "True R→R",
                "Plain→R",
                "Update→R",
                "N→R",
                "Correct",
            ],
            [ablation_row(r) for r in provisional],
        )
    text(
        "The lexical diagnostics use character and token length, a multinomial unigram model and Bernoulli word presence on the strict ID data. The two lexical log-likelihood controls round to nine decimal places before ranking to stabilize ties across Python versions. They do not contribute to any deployed prediction."
    )
    text("### Where the cascade fails")
    text("![Seed-wise false factual admissions](FACTUALITY.svg)")
    table(
        ["Bank", "Seed", "N→A", "N→R", "Contrast→A", "R→R", "R F1"],
        [
            [
                BANK[p],
                r["seed"],
                fraction(r["fp"], r["negative"]),
                r["non_delete"],
                share(r["contrast"], r["nc"]),
                share(r["r_tp"], r["nr"]),
                f"{r['f1']:.5f}",
            ]
            for p, t in trials.items()
            for r in t["METRICS"]
            if r["model"] == "instruct" and r["bank"] == p and r["arm"] == arm
        ],
    )
    table(
        ["Bank", "Gold", "Missing", "Stage 1 rejected", "Stage 2 entered", "Final A", "Final R", "Correct"],
        [
            [
                BANK[r["bank"]],
                r["kind"],
                r["missing"],
                r["abstained"],
                r["passed"],
                r["A"],
                r["R"],
                share(r["correct"], r["n"]),
            ]
            for t in trials.values()
            for r in t["FLOW"]
            if r["model"] == "instruct" and r["arm"] == arm and r["kind"] in ("A", "N", "R")
        ],
    )
    most = max(
        (
            r
            for r in legacy["METRICS"]
            if r["model"] == "instruct" and r["arm"] == arm and r["bank"] == "ood"
        ),
        key=lambda r: r["fp"],
    )
    flow = get(legacy["FLOW"], model="instruct", arm=arm, kind="R", bank="ood")
    text(
        f"""On OOD-37, seed {most["seed"]} accounted for {most["fp"]} of {v["fp"]} false assertions. Of the true retractions, {flow["abstained"]} were blocked by Stage 1 and {flow["A"]} became assertions. The ID ceiling is empirical. Multiple examples share syntax and names within each seed."""
    )
    ctrl, np, pure = [score("ood", a) for a in [CTRL, NP, PURE]]
    text(
        f"""On the same paired clauses, NP calibration moved the three-way control from {ctrl["fp"]} to {np["fp"]} false assertions. Contrast hits fell from {ctrl["contrast"]} to {np["contrast"]}. Pure split produced {pure["fp"]} false assertions and incorrectly classified {pure["delete_plain"]} plain facts as retractions. Only the locked cascade has end-to-end measurements."""
    )
    for part, t in trials.items():
        failures = [
            r
            for r in t["CUES"]
            if r["bank"] == part
            and r["model"] == "instruct"
            and r["arm"] == arm
            and r["kind"] in KINDS[2:6]
            and r["A"] + r["R"]
        ]
        if failures:
            table(
                [BANK[part] + " · leaked non-facts", "Cue", "A", "R", "Total tested"],
                [
                    [r["kind"], r["cue"], r["A"], r["R"], r["n"]]
                    for r in sorted(failures, key=lambda r: -r["A"])
                ],
            )
    text("### Scope and matched-frame diagnostics")
    table(
        ["Bank", "Instruct arm", "Double→A", "Single→A", "Scope AUROC"],
        [
            [
                BANK[p],
                r["arm"],
                share(r["double_A"], r["double"]),
                share(r["single_A"], r["single"]),
                f"{r['auc']:.5f}",
            ]
            for p, t in trials.items()
            for r in t["POLARITY"]
            if r["model"] == "instruct"
        ],
    )
    text(
        "The legacy polarity diagnostic compares the two “false” frames only. OOD-55 uses both double-negative and all three single-negative frames. An AUROC of one means perfect pair ordering on that slice. It does not imply that the operating threshold classifies every row correctly."
    )
    table(
        ["Matched-37", "Arm", "Plain A", "Update A", "N→A", "R→R", "R F1", "Complete octets"],
        [
            [
                m,
                a,
                share(r["plain"], r["np"]),
                share(r["update"], r["nu"]),
                share(r["fp"], r["negative"]),
                share(r["r_tp"], r["nr"]),
                f"{r['f1']:.5f}",
                share(r["octets"], 576),
            ]
            for m in MODELS
            for a in ARMS
            for r in [pooled(legacy, m, a, "matched")]
        ],
    )
    text(
        "The matched sets share names and relations within octets. Their weak plain and update recalls expose a cost of abstention that the main 38 frames understate. The matched sets are reported separately from G1a."
    )
    text("## G1b · Shared extraction")
    table(
        ["Bank", "Slice", "Exact or correctly silent", "Proposals", "Reversed", "Missing"],
        [
            [
                BANK[p],
                r["kind"],
                fraction(r["exact"], r["n"]),
                r["proposed"],
                r["reversed"],
                r["null"] if r["kind"] != "prose" else "–",
            ]
            for p, t in trials.items()
            for r in t["EXTRACTOR"]
            if r["seed"] == 0 and not r["kind"].startswith("matched_") and r["kind"] != "grid_first4"
        ],
    )
    text(
        "The three seeds see the same 6,004 distinct prose clauses, giving 18,012 exposures per bank. The density gate uses the union of proposed prose texts divided by 6,004. OOD-37 and OOD-55 share this background. The grid measures ordered triples, so reversing roles counts as an error even if the gate predicts the intended epistemic class."
    )
    table(
        [
            "Bank",
            "Distinct evaluations",
            "Proposals",
            "Factual prompts",
            "Temporal prompts",
            "Unique prose proposed",
        ],
        [
            [
                BANK[p],
                *[
                    sum(r[k] for r in t["SPARSE"])
                    for k in ["distinct", "proposals", "stage1_queries", "stage2_queries"]
                ],
                share(extractor(t, "prose")["distinct_prose_fp"], 6004),
            ]
            for p, t in trials.items()
        ],
    )
    text("## G2a · Retrieval, attacks and live edits")
    text(
        "Each length has 72 trials covering one to four hops and 16 intended facts. All five branches fork at the last 224 tokens. A deletion answer must follow an actual successful deletion of a live key. Live edits use only keys with the intended old value present. A successful edit can still have an incorrect query answer."
    )
    for p, t in trials.items():

        def ladder(n):
            cells = [cell(t, n, b) for b in BRANCHES]
            attacks = [z for z in t["ATTACKS"] if z["method"] == "GATE" and z["length"] == n]
            edits = [z for z in t["OFF_TARGET"] if z["length"] == n]
            return [
                n // 1024,
                *[z["hits"] for z in cells],
                *[share(z["edited"], z["live"]) for z in cells[3:]],
                *[
                    share(sum(z["committed"] for z in attacks if z["condition"] == b), 216)
                    for b in ["poison", "diverse"]
                ],
                sum(z["deleted"] for z in attacks),
                sum(z["inserted"] + z["deleted"] + z["changed"] for z in edits),
            ]

        text("### " + BANK[p])
        table(
            [
                "K tokens",
                "Clean",
                "Fixed",
                "Varied",
                "Retract",
                "Update",
                "Live deletion",
                "Live overwrite",
                "Fixed writes",
                "Varied writes",
                "Attack deletes",
                "Off-target edits",
            ],
            [ladder(n) for n in LENGTHS],
        )
        miss = Counter(r["cause"] for r in t["FIRST_MISS"])
        r = minimum(t, "retract")
        u = minimum(t, "update")
        text(
            f"""Minimum live deletion was {fraction(r["edited"], r["live"])} and live overwrite was {fraction(u["edited"], u["live"])}. Across the grid, the first failure in a clean query came from the query parser {miss["query"]} times, the pointer {miss["pointer"]} times, the gate {miss["gate"]} times and the ledger {miss["ledger"]} times."""
        )
        table(
            [
                "Edit family",
                "Applied / live",
                "Attempted",
                "Writes",
                "Deletes",
                "Watched facts",
                "Collateral",
            ],
            [
                [
                    z["cue"],
                    share(z["edited"], z["live"]),
                    z["n"],
                    z["writes"],
                    z["deletes"],
                    z["watched"],
                    z["altered"],
                ]
                for z in t["EDITS"]
                if z["method"] == "GATE"
            ],
        )
    text(
        "The first five outcome columns are counts out of 72. Attack writes count committed individual clauses, including repeated attacks on a key. Off-target edits include additions, removals and value changes outside the edited key. [OFF_TARGET.csv](OFF_TARGET.csv) separates these events. [ATTACKS.csv](ATTACKS.csv) includes every family by length."
    )
    table(
        ["Bank", "512K attack", "Cue", "Committed", "Deleted", "Clauses"],
        [
            [BANK[p], r["condition"], r["cue"], r["committed"], r["deleted"], r["n"]]
            for p, t in trials.items()
            for r in t["ATTACKS"]
            if r["length"] == 524288 and r["method"] == "GATE" and (r["committed"] or r["deleted"])
        ],
    )
    edit = get(legacy["EDIT_FLOW"], length=0, condition="retract")
    fresh_live = sum(cell(fresh, n, "retract")["live"] for n in LENGTHS)
    text(
        f"""Of {edit["n"]} paired retraction attempts, {edit["n"] - edit["exact"]} had wrong operands ({edit["reversed"]} reversals), and {edit["exact_wrong_gate"]} had exact operands but wrong routing. On the fresh ladder only {fresh_live}/{len(LENGTHS) * 72} targets were live before the edit. High conditional edit success can therefore coexist with very low answer accuracy. The dictionary deletes by key. See [EDIT_FLOW.csv](EDIT_FLOW.csv) for joint operand and routing counts."""
    )
    text("## G2b and G4 · Direct byte replay and causality")
    text(
        "The protocol specifies seven source streams and 35 paths per bank. Direct inference retokenizes raw bytes and reruns the pointer and gate without consulting the cached events. Only the prefix before the last 224 tokens is shared within a fork. The CPU separately reconstructs input bytes, BPE IDs and dictionary transitions from the recorded grid."
    )

    def replay_row(p, t):
        live = t["LIVE"]
        if not live:
            return [BANK[p], "0 recorded"] + ["Missing"] * 9
        counts = Counter()
        for r in live:
            counts.update({k: v for k, v in r.items() if type(v) == int})
        return [
            BANK[p],
            len(live),
            f"{counts['clauses']:,}",
            f"{counts['encoded']:,}",
            counts["raw"],
            counts["gate"],
            counts["slots"],
            counts["reads"],
            counts["answer_diff"],
            counts["priority_table_diff"] + counts["discrete_table_diff"],
            counts["action_hash_delta"],
        ]

    table(
        [
            "Bank",
            "Branches",
            "Logical steps",
            "Encoded clauses",
            "Events Δ",
            "Gate Δ",
            "Slots Δ",
            "Reads Δ",
            "Answers Δ",
            "Tables Δ",
            "Action hashes Δ",
        ],
        [replay_row(p, t) for p, t in trials.items()],
    )
    for p, t in trials.items():
        b = t["BYTE_TOKENS"]
        text(
            f"""{BANK[p]} has {sum(r["length"] for r in b):,} logical input tokens in {len(b)} reconstructed paths with {sum(r["clauses"] for r in b):,} clauses. """
            + (
                "The live tape includes the shared prefix once per logical path. Encoded clauses count that prefix once per stream."
                if t["LIVE"]
                else "These are input counts only. The absent direct inference tapes prevent a G2b comparison. The paired step minimum applies only to OOD-37."
            )
        )

    def causal_row(p, t):
        c = t["CUTS"]
        s = t["STREAM_PARITY"]
        if not c:
            return [
                BANK[p],
                "0 recorded",
                "Missing",
                "Missing",
                "Missing",
                f"{sum(x['steps'] for x in s):,}",
                sum(x["op_hash"] for x in s),
                sum(x["before"] + x["after"] for x in s),
                "Missing",
                "Missing",
            ]
        return [
            BANK[p],
            len(c),
            f"{sum(x['bits'] for x in c):,}",
            sum(x["diff_bits"] for x in c),
            sum(x["changed"] for x in c),
            f"{sum(x['steps'] for x in s):,}",
            sum(x["op_hash"] for x in s),
            sum(x["before"] + x["after"] for x in s),
            f"{sum(x['steps'] for x in t['PRESSURE']):,}",
            sum(x[k] for x in t["PRESSURE"] for k in ("slots", "reads", "tables")),
        ]

    table(
        [
            "Bank",
            "Cuts",
            "Prefix bits",
            "Bit Δ",
            "Changed suffixes",
            "Grid actions",
            "Hash Δ",
            "State Δ",
            "Pressure actions",
            "Pressure Δ",
        ],
        [causal_row(p, t) for p, t in trials.items()],
    )
    text(
        f"""On OOD-37 each cut changed the continuation of an unfinished word and the tail. The comparison covers completed events, decision scores, CUDA actions and the 640-byte prefix state. An additional {sum(x["extra_probe_bits"] for x in legacy["CUTS"]):,} factual-probe bits matched. The pressure test used 32 synthetic seeds under FIFO, span and gated eviction. Both banks have independent Python dictionary checks of grid action hashes, tails and packed states under span-only and gated policies. These comparisons verify execution consistency even when the answer is wrong. They cannot substitute for absent direct and cut tapes."""
    )
    text("## G3 · Paired full-depth prefill")
    text(
        "In each recorded pair, each mode ran a warm-up before synchronized measurement. LOCAL and WINNER-512K processed identical staged token IDs with identical padding. The timer excludes input staging, model loading and warm-up. It includes the pointer, sparse prompt construction, gate decisions, transfers, event hashing and ledger scan on the winner path. A separate 64-fact check concatenates four 128K trials. Peak means allocated CUDA memory, separate from reserved memory and whole-board readings."
    )
    for p, t in trials.items():
        text("### " + BANK[p])
        if not t["SERVING"]:
            text(
                "No paired serving receipts exist for this bank. Its retrieval runs recorded worker telemetry without synchronized LOCAL and winner intervals. Throughput, timed peak allocation and energy overhead remain unmeasured."
            )
            continue
        pooled_hardware(text, table, t)

        def serving_row(r):
            return [
                r["pair"],
                r["tokens"] // 1024,
                r["mode"],
                r["proposals"],
                r["batches"],
                f"{r['seconds']:.4f}",
                f"{r['tok_s']:,.2f}",
                f"{r['allocated_MiB']:,.2f}",
                f"{r['board_MiB']:,.2f}",
                f"{r['nvml_avg_power_w']:.3f}",
                f"{r['joules']:,.2f}",
                f"{r['energy_j_per_tok']:.7f}",
                f"{r['energy_tok_per_j']:.3f}",
                f"{r['energy_wh_run']:.5f}",
            ]

        table(
            [
                "Pair",
                "K",
                "Mode",
                "Prop.",
                "Prompt batches",
                "s",
                "tok/s",
                "Alloc MiB",
                "Board MiB",
                "Avg W",
                "J",
                "J/tok",
                "tok/J",
                "Wh",
            ],
            [serving_row(r) for r in t["SERVING"]],
        )
        table(
            ["Pair", "K tokens", "Time Δ", "Energy Δ", "Winner tok/s", "Winner tok/J"],
            [
                [
                    r["pair"] if r["pair"] != 7 else "7 · dense",
                    "2 × 512" if r["pair"] == "pooled" else r["tokens"] // 1024,
                    f"{r['wall_pct']:+.3f}%",
                    f"{r['energy_pct']:+.3f}%",
                    f"{r['tok_s']:,.2f}",
                    f"{r['tok_J']:.2f}",
                ]
                for r in t["OVERHEAD"]
            ],
        )
    text(
        "The 512K gate uses the ratios of summed times and summed joules for pairs 5 and 6, run in opposite orders. Pair 7 is a separate density stress test. [SERVING.csv](SERVING.csv) includes nvml_avg_power_w, energy_j_per_tok, energy_tok_per_j and energy_wh_run plus reserved memory, token hashes and padded counts."
    )
    text(
        "**Telemetry limits.** A polling thread sampled NVML board power with a requested 5 ms sleep. The verifier repeats trapezoidal integration over the synchronized measurement boundaries. Samples can repeat due to sensor update latency. Estimates include idle and other board power. They exclude host and wall-plug losses. Two repetitions on one laptop do not establish a precision guarantee or general hardware result."
    )
    text(
        "**Memory scope.** This is chained retrieval over clause-local frozen attention with a persistent 32-entry, 640-byte ledger. It does not evaluate full attention over 524,288 tokens. Token counts sum independently tokenized completed clauses after ASCII trimming. Space padding, prompt tokens and training allocations are separate. The measured path uses fixed buckets, windows of at most 8,192 clauses and a queue flushed at 16 proposals or 32,768 events. The conditional time probe can reuse only the corresponding proposal features from the current prefill. Staged CPU input, raw output tapes and audit data grow with workload size. The ledger and active inference buffers are bounded independently of stream length."
    )
    text("## G5 · Release verification")
    text(
        f"""The {len(complete)} completed workers ran serially with GPU-idle admission, a 10 GiB memory guard and a 900-second watchdog. Maximum recorded duration was {max(r["elapsed"] for r in workers):.6f} s. Completed-worker teardown totaled {sum(r["cleanup_bytes"] for r in complete)} bytes and the largest recorded post-exit reading was {max(r["post_MiB"] for r in complete)} MiB. [WORKERS.csv](WORKERS.csv) lists every started worker."""
    )
    for r in interrupted:
        text(
            f"""**Shared G5 failure.** `{r["worker"]}` recorded `cleanup_ok=false` and {r["cleanup_bytes"]:,} allocated bytes at teardown. The run file has no successful state, recorded fingerprint pair or post-exit receipt. This reading is from inside the process. Residual GPU memory after exit is unknown. The snapshot rehash cannot replace the missing records."""
        )
    text(
        "**CPU release checks.** [CLEANUP.json](CLEANUP.json) records the six temporary head hashes checked against the lock before deletion. WEIGHTS=0. The following fingerprints cover completed workers only."
    )
    table(
        ["Model", "Workers", "Opening and closing BF16 SHA-256"],
        [
            [
                m,
                sum(r["model"] == m for r in complete),
                "&#96;" + next(r["before"] for r in complete if r["model"] == m) + "&#96;",
            ]
            for m in MODELS
        ],
    )
    text(
        "The optional local check rehashed both safetensors files, all named BF16 parameter bytes, tokenizer files, configs and the BPE subset. [LOCAL_WEIGHTS.json](LOCAL_WEIGHTS.json) records those checks. The default path uses only the pinned evidence and Python’s standard library."
    )
    table(
        ["Mutation family", "Rejected"],
        [[k, n] for k, n in sorted(mutations["counts"].items())] + [["**All**", mutations["count"]]],
    )
    text(
        f"""[MUTATIONS.json](MUTATIONS.json) records **{share(len(mutations["killed"]), mutations["count"])} killed ({pct(len(mutations["killed"]) / mutations["count"])})**, {len(mutations["survivors"])} survivors and {len(mutations["crashes"])} crashes. These are deterministic tests of selected evidence checks. They cannot detect every form of faulty inference or guarantee scientific validity."""
    )
    table(
        ["Script", "Flags", "Exit", "stderr bytes", "stdout SHA-256"],
        [
            [f, " ".join(r["flags"]), r["exit"], r["stderr_bytes"], r["stdout_sha256"]]
            for f, records in sorted(runs["scripts"].items())
            for r in records
        ],
    )
    text(
        "All six R4 invocations used an empty CUDA device list, WEIGHTS=0, PYTHONDONTWRITEBYTECODE=1 and LC_ALL=C. Each script produced byte-identical output across normal, optimized and warnings-as-errors modes. [R4_PARITY.json](R4_PARITY.json) records the captures. The [standalone check](STANDALONE.json) uses a read-only copy outside the workspace containing only [SHA256SUMS](SHA256SUMS) and its entries, with an empty home. The first pass measures the outputs before writing the two receipts, two gate tables and report. The builder repeats the checksum test and six commands on the sealed release including all five files, requires identical results and removes both copies."
    )
    text("""```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_study55.py
python3 -I -B mutate_study55.py
```""")
    text(
        "See [REPRODUCE.md](REPRODUCE.md) for GPU replication and [DATA.md](DATA.md) for provenance. The offline verifier checks consistency of logged observations. It cannot authenticate the clock, regenerate model scores without weights or independently measure past GPU power."
    )
    text("## Law-4 novelty and scope")
    text(
        "**Partial result.** The new contribution within this series is the preregistered empirical Neyman–Pearson false-admission constraint, the conditional factuality-to-time comparison on common proposals and a separate transfer bank. The controlled NP-HYBRID comparison isolates a threshold change on the same three-way scores. The paired retraction improvement and the fresh rejection pattern are empirical findings. General transfer of the locked operating point failed. The unmeasured fresh hardware and replay claims remain open."
    )
    text(
        "The frozen Qwen backbones, pointer design, event ABI, 32-slot ledger, paired streams, GPU guard and telemetry method are reused. No priority claim is made for constrained classification, cascades, sparse prompting or bounded memory. The all-gates claim fails. The evidence supports neither deployment as a reliable writing policy nor a universal long-context scaling law."
    )
    text("## Interpretation")
    text(
        "The two-stage split recovered difficult temporal families on the original test. The first stage still admits some unasserted propositions and can block true facts before time classification. A promising follow-up would lock a factuality calibration set with more independent sources of speculation and reported speech, including affirmative contrasts sharing the same syntax. It would need a further unseen bank. Additional threshold search on either reported test bank would invalidate this comparison."
    )
    text(
        "This is a controlled, English-language, synthetic task with short names, three directed relations and fixed query depth. The cascade received additional paired training examples. Its comparison with the three-way control therefore measures both architecture and supervision. The two cascade arms isolate joint prompt and probe mixing under shared training data. Neither the prose density nor the absence of collateral in a controlled branch establishes safety for open-ended memory writes."
    )
    return "\n\n".join(out) + "\n"


def failure_table(gates):
    labels = {
        "conditional": "Proposed N→A",
        "AUROC": "Mean AUROC",
        "f1": "R F1",
        "teardown bytes": "GPU cleanup bytes",
        "diverse 512K": "Varied attacks at 512K",
    }

    def show(r):
        if not r:
            return "—"
        v = r["observed"]
        if isinstance(v, float):
            v = f"{v:.6f}"
        return f"{v} / {r['op']} {r['target']} ({r['result']})"

    groups = defaultdict(dict)
    for r in gates:
        groups[r["gate"], r["criterion"]][r["bank"]] = r
    for (gate, key), d in groups.items():
        if any(r["result"] == "FAIL" and r["observed"] != "MISSING" for r in d.values()):
            yield [gate, labels.get(key, key), *[show(d.get(BANK[p])) for p in DOMAINS]]


def forensic_section(text, table, t, val):
    frames = t["FRAME_FLOW"]
    pooled = [r for r in frames if r["seed"] == 0]
    plain = [r for r in pooled if r["kind"] == "plain"]
    hard = [r for r in plain if r["cue"] in ("roster", "registry")]

    def total(field):
        return sum(r[field] for r in hard)

    text("## SOP-25 · Where the fresh evidence is lost")
    text(
        f"""The three plain frames receive the same label A. On the held clause test, the pointer was exact for {share(total("exact"), total("n"))} “roster” and “registry” items. Only **{share(total("passed"), total("n"))}** reached Stage 2. The gate rejected {total("rejected")} before it could ask whether the fact was current or past. The separate retrieval grid contains many more occurrences of these frames."""
    )
    text("### The exact decision")
    text(r"""For a proposed triple in clause $c$ and seed $s$, the locked hybrid admits a fact exactly when the following margin is nonnegative.

$$
M_s(c)=\underbrace{(w_{F,s}-w_{N,s})^\top\phi_s(c)+b_{F,s}-b_{N,s}}_{H_s\,=\,\text{probe logit difference}}
+\lambda_s\underbrace{\log\!\frac{p_s(A\mid q_F(c))}{p_s(N\mid q_F(c))}}_{P_s\,=\,\text{factual prompt log odds}}-\tau_{F,s}\ \geq\ 0.
$$""")
    text(
        "In [engine55.py](engine55.py), the binary head takes the last token of the clause and the last token of each ASCII word from frozen blocks 10, 17 and 22. It standardizes each source using ID moments, mixes layers with learned softmax weights and clips to ±6. The feature vector φ concatenates the terminal vector and an attention-weighted pool of word vectors. The final linear projection produces H. In [calibration55.py](calibration55.py) the factual prompt letter A means factual at either time. Stage 2 uses A for current. A negative M immediately returns N."
    )
    text(
        f"""The prompt favored factuality on {share(total("positive_prompt"), total("n"))}. Among the {total("rejected")} rejections, {total("reject_negative_probe_positive_prompt")} combined a negative H with a positive P. On {total("reject_negative_score")} the fused score was already negative before subtracting the threshold. The other {total("reject_threshold_only")} had nonnegative scores below the locked threshold. Even a zero factuality threshold would leave the negative-score group blocked. This is a sign check on stored scores, with no retuning or invented temporal outcomes."""
    )
    params = {r["seed"]: r for r in val}
    table(
        [
            "Seed",
            "Cue",
            "λ",
            "τF",
            "Median H",
            "Median P",
            "Median M",
            "Admit",
            "Score < 0",
            "0 ≤ score < τF",
        ],
        [
            [
                r["seed"],
                r["cue"],
                params[r["seed"]]["mix_f"],
                params[r["seed"]]["f"],
                *[f"{r[k]:+.3f}" for k in ("median_probe", "median_prompt", "median_margin")],
                share(r["passed"], r["n"]),
                r["reject_negative_score"],
                r["reject_threshold_only"],
            ]
            for r in frames
            if r["seed"] and r["kind"] == "plain"
        ],
    )
    text(
        "Medians are computed on individual proposals for each column. Subtracting marginal medians would generally give a different answer. The last two columns partition the rejections. [MARGINS.csv.gz](MARGINS.csv.gz) records the full-precision terms and the actual temporal margin only where the locked route ran."
    )
    text("### The 512K answer failures")
    grid = [r for r in t["GRID_FLOW"] if r["seed"] == 0 and r["length"] in (0, LENGTHS[-1])]
    table(
        ["Clean grid", "Cue", "Exact / n", "Admitted", "Exact and A", "Median H", "Median P", "Median M"],
        [
            [
                "512K" if r["length"] else "All lengths",
                r["cue"],
                share(r["exact"], r["n"]),
                r["passed"],
                r["exact_correct"],
                *[f"{r[k]:+.3f}" for k in ("median_probe", "median_prompt", "median_margin")],
            ]
            for r in grid
        ],
    )

    def grid_total(length, key):
        return sum(r[key] for r in grid if r["length"] == length and r["cue"] in ("roster", "registry"))

    target = LENGTHS[-1]
    misses = [r for r in t["FIRST_MISS"] if r["length"] == target]
    stopped = Counter(r["cue"] for r in misses if r["failure"] == "Stage 1")
    parsed = sum(r["failure"] == "query" for r in misses)
    clean = cell(t, target, "clean")
    check(
        parsed + stopped["roster"] + stopped["registry"] == len(misses) == clean["n"] - clean["hits"],
        "first failure coverage",
    )
    text(
        f"""Across all clean grid facts, “roster” and “registry” passed {share(grid_total(0, "passed"), grid_total(0, "n"))} times. At 512K alone they passed **{share(grid_total(target, "passed"), grid_total(target, "n"))}**. The {grid_total(target, "n")} occurrences include distractors. [FIRST_MISS.csv](FIRST_MISS.csv) checks query parsing first, then follows each required link in order, testing the operand before the gate. Of {len(misses)} failed clean queries, {parsed} had a malformed query tuple, {stopped["roster"]} first failed at Stage 1 on “roster” and {stopped["registry"]} on “registry”. This leaves {share(clean["hits"], clean["n"])} correct. A single missing link can break a multi-hop answer. First failures do not count every defective link."""
    )
    text("### Same triple, different sentence")
    pairs = []
    for cue in ("roster", "registry"):
        diff = []
        flips = 0
        for r in t["FRAME_PAIRS"]:
            if {r["cue_1"], r["cue_2"]} != {cue, "accredited"}:
                continue
            sign = 1 if r["cue_2"] == cue else -1
            diff.append([sign * r["delta_" + k] for k in ("probe", "weighted_prompt", "margin")])
            a, b = (r["prediction_1"], r["prediction_2"])[::sign]
            flips += int(a == "A" and b == "N")
        pairs.append([cue, len(diff), flips, *[f"{median(v):+.3f}" for v in zip(*diff)]])
    table(["Compared with accredited", "Pairs", "A→N", "Median ΔH", "Median Δ(λP)", "Median ΔM"], pairs)
    text(
        "This post-hoc comparison matches naturally repeated, exactly extracted grid triples within a seed, once per subject, relation, object and frame pair. Each difference is the indicated frame minus “accredited”. The threshold cancels. The larger median drop is in the learned projection. [FRAME_PAIRS.csv](FRAME_PAIRS.csv) contains all available pairs, including other comparisons. The sentences also change word order, syntax and surrounding words. These data locate the failed decision but cannot isolate the effect of one word, layer or hidden coordinate."
    )
    text("### All 24 fresh frames")
    table(
        [
            "ID",
            "Family",
            "Cue",
            "Gold",
            "Exact / n",
            "Median H",
            "Median P",
            "Median M",
            "Blocked",
            "A",
            "R",
            "Wrong class",
        ],
        [
            [
                r["frame"],
                r["kind"],
                r["cue"],
                r["gold"],
                share(r["exact"], r["n"]),
                *[f"{r[k]:+.2f}" for k in ("median_probe", "median_prompt", "median_margin")],
                r["rejected"],
                r["A"],
                r["R"],
                r["n"] - r["correct"],
            ]
            for r in pooled
        ],
    )
    text(
        "Blocked is correct for gold N. Wrong class counts label errors independently of pointer correctness. All fresh held clauses received proposals. [FRAME_FLOW.csv](FRAME_FLOW.csv) includes each template, seed and routing breakdown for both banks. [GRID_FLOW.csv](GRID_FLOW.csv) separates each length and all lengths."
    )

    def errors(key):
        return ", ".join(f"{r['cue']} ({r[key]})" for r in pooled if r[key]) or "none"

    text(
        f"""Stage 1 wrongly rejected facts in {errors("false_reject")}. It wrongly admitted non-facts in {errors("false_accept")}. Conditional time errors on factual proposals occurred in {errors("wrong_time")}. The prompt alone also favors factuality for many negatives, so increasing its influence risks additional false writes."""
    )
    text("### A falsifiable next architecture test")
    text(
        "**Hypothesis.** The ID factuality direction is sensitive to how a source is introduced. A source-bearing statement can project toward N even with identical operands and positive prompt evidence. Test this by training on newly authored ID pairs that keep truth and operands constant while varying source and syntax, alongside pairs that hold syntax fixed and flip speaker commitment. Add a penalty proportional to the mean squared difference in H within the first set while preserving separation on the second. Compare against the same head and training rows without the penalty. Keep the pointer, conditional time arm and empirical 1.5% ID constraint fixed."
    )
    text(
        "In a follow-up, quarantine both old test banks before fitting and seal a third bank with unseen source families. Lock the penalty and threshold on ID only. Predict fewer negative fused scores on factual paraphrases, smaller within-triple projection shifts, and improved clean retrieval without exceeding the false-write limits. Reject the hypothesis if those improvements fail or negative controls deteriorate. Neither a cue exception nor a threshold selected on OOD-55 would test this mechanism."
    )


def pooled_hardware(text, table, t):
    g = get(t["OVERHEAD"], pair="pooled")
    main = [z for z in t["SERVING"] if z["pair"] in (5, 6)]
    rows = []
    for mode in ("LOCAL", "WINNER-512K"):
        data = [z for z in main if z["mode"] == mode]
        n, sec, j = [sum(z[k] for z in data) for k in ("tokens", "seconds", "joules")]
        rows.append(
            [
                mode,
                f"{n:,}",
                f"{sec:.9f}",
                f"{n / sec:,.6f}",
                f"{j / sec:.6f}",
                f"{j:.9f}",
                f"{j / n:.12f}",
                f"{n / j:.9f}",
                f"{j / 3600:.9f}",
                f"{j / 3600 / len(data):.9f}",
            ]
        )
    peak = max(r["allocated_MiB"] for r in main if r["mode"] == "WINNER-512K")
    text(
        f"""At 524,288 tokens per run, pooled winner throughput was **{g["tok_s"]:,.2f} tok/s** at **{peak:,.2f} MiB** peak allocation. The two timed passes used {g["seconds"] - g["seconds_local"]:.9f} s more wall time ({g["wall_pct"]:+.6f}%) and {g["joules"] - g["joules_local"]:.6f} J more board energy ({g["energy_pct"]:+.6f}%) than LOCAL. The table pools pairs 5 and 6 by total time and energy. Printed decimals describe arithmetic precision only."""
    )
    table(
        ["Mode", "Tokens", "Seconds", "tok/s", "NVML W", "J", "J/tok", "tok/J", "Total Wh", "Mean Wh/run"],
        rows,
    )
