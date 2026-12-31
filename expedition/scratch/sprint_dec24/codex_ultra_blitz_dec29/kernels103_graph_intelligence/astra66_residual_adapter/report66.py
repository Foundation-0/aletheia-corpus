"""Reproducible Markdown report from independently replayed tables and hardware receipts."""

from pathlib import Path
import sys, math

sys.path.insert(0, str(Path(__file__).resolve().parent))
from diagnostics66 import read_csv
from design66 import *


def table(header, rows):
    def line(row):
        return "| " + " | ".join(str(v) for v in row) + " |"

    return "\n".join(
        [line(header), line(["---"] + ["---:"] * (len(header) - 1))]
        + [line(row) for row in rows]
    )


def select(rows, **kw):
    return [r for r in rows if all(r[k] == str(v) for k, v in kw.items())]


def total(rows, k):
    return sum(int(r[k]) for r in rows)


def one(rows, **kw):
    (x,) = select(rows, **kw)
    return x


def fmt(v, digits=2):
    return f"{float(v):,.{digits}f}" if v != "NA" else v


def date(ns):
    from datetime import datetime, timezone

    return datetime.fromtimestamp(ns / 1e9, timezone.utc).strftime("%H:%M:%S")


def render():
    bs = read_csv("BY_SEED")
    conf = read_csv("CONFUSION")
    qs = read_csv("QUERIES")
    op = read_csv("OPERATING_POINTS")
    ctrls = read_csv("CONTROLS")
    examples = read_csv("COUNTEREXAMPLES")
    pairs = read_csv("PAIRED")
    h = read_csv("HARDWARE")
    board = read("BOARD_TOTAL.json")
    teardown = read("GPU_TEARDOWN.json")
    reg = read("PREREGISTRATION.json")
    lock = read("LOCK.json")
    opening = read("TEST_OPEN.json")
    mutations = read("MUTATIONS.json")
    lines = []
    add = lines.append
    sets = ["T1", "T2"]

    def groups(data):
        for p in sets:
            for a in ARMS:
                yield p, a, select(data, split=p, arm=a)

    add("""# ASTRA-66 | Can residual clause attention recover missed facts?

**SHORT_GATE_INFEASIBLE. Stopped at 16K.** No learned arm cleared the six gates for all three seeds on both batteries. Among learned arms, the original probe answered the most questions on both. The full residual head rejected the possessive negations that the bottleneck wrote as facts, but abstained on many true facts and still wrote contrastive negations on fresh syntax. No OOD-58 evaluation or 64K, 256K or 512K run took place.

Each battery has 3,024 matched decisions and 216 separate questions. T1 repeats the previously observed syntax. T2 is the fresh holdout. The verdict applies to the locked deployments. It does not rule out other cuts, training regimes or models.""")
    summary = []
    for a in ARMS:
        t = [select(bs, split=p, arm=a) for p in sets]
        summary.append(
            [
                a,
                *[total(g, "labels") for g in t],
                *[total(g, "correct") for g in t],
                *[sum(all(int(r[f"G{j}"]) for j in range(1, 7)) for r in g) for g in t],
            ]
        )
    add(
        table(
            [
                "Arm",
                "T1 labels",
                "T2 labels",
                "T1 answers",
                "T2 answers",
                "T1 seeds passing / 3",
                "T2 seeds passing / 3",
            ],
            summary,
        )
    )
    add("""Arm 4 is an annotation control. The probe with interior thresholds lost a net 10 answers on T1 and nine on T2 relative to its original cut. Full lost 11 and six. On T2, Full made 14 fewer false writes than the original probe, but still exceeded the per-seed limit on seed 24043. Every learned arm missed G5 on every seed of both batteries.

**Law-4 novelty and scope** | Controlled negative result on synthetic unseen wording. The contribution is the paired test of calibration, a zero-initialized residual branch, and ledger conditioning under a locked dual holdout. These data establish neither architectural priority nor behavior beyond 16K. The three proposed defects were hypotheses. The bundled residual change does not isolate individual layers, whitening, capacity or dropout as causes.""")
    add("## What was fixed before fitting")
    add(f"""[Pre-registration](PREREGISTRATION.json) sealed at {date(reg["registered_ns"])} UTC on 30 December 2026, before the worker started at {date(teardown["start_ns"])}. [LOCK.json](LOCK.json) sealed all model, pointer and cut fingerprints at {date(lock["locked_ns"])}. [TEST_OPEN.json](TEST_OPEN.json) records the subsequent opening of both tests. Nanosecond timestamps establish order. The registration digest was `{sha(ROOT / "PREREGISTRATION.json")}`.

The study reused the frozen, offline BF16 Qwen2.5-1.5B-Instruct encoder, original BPE, clause resets, SPAN-PTR-v2 and the 32-slot ledger48. For each of 24017, 24043 and 24089, all 384 raw development outputs were bit-identical to the archive, including the operands. For each reference head, the final fingerprint matched its archived counterpart on all three seeds. The CPU audit compared the ordered text, lengths, proposals and logits of both reference heads for every validation and T1 clause. It recovered the historical 0a result exactly.

The training data had 224 groups of 14 per seed. Validation and each test used 72 groups of 14. Within a group the seven semantic interventions share a triple, each seen with an absent and a live intended key. Corrections conflict with the prior object and true revocations match it. Each final probe has token-exact neutral padding to 4,096, 8,192 or 16,384 tokens. The evaluator checked that filler produced no write proposal. The matched probes isolate a controlled pre-state. Retrieval starts from an empty ledger.

T1 uses the original generator unchanged. T2 draws the layout and names with seeds 90017, 90043 and 90089. It uses six new frames per class plus one query frame. Lowercasing and extracting alphabetic runs gave 43 unique frames and zero matches against training, validation, T1, the archived pointer training frames or the OOD inventories including OOD-58 queries. The check used static frame text only. All 432 generated names were disjoint from earlier splits and pointer training. The 336 neutral sentences are fresh synthetic nature descriptions spanning 10 to 30 tokens and disjoint from the archived prose. This changes the filler distribution as well as syntax and names. Individual words can recur across splits. [Registration](PREREGISTRATION.json) contains the complete frame inventory and fixture hashes.""")
    add("""### Models and controls

All four distinct heads saw the same 384 batches of 64 in the same order, with cross-entropy, AdamW, 0.01 weight decay and global gradient norm clipping at 1.0. There was no early stopping. The probe and residual backbone used 0.002, the residual branch and the original bottleneck 0.0015. Pointer fitting followed its separate archived protocol. Only text and predicted spans entered learned inference. All state alternatives were scored independently within each closed clause. The live ledger selected the relevant row causally.""")
    add(
        table(
            ["Arm", "Trainable head parameters", "Deployment"],
            [
                ["0a Probe_OrigCut", "13,831", "Gate with original L1 tie-break"],
                [
                    "0b Probe_MaxMargin",
                    "shared with 0a",
                    "Same weights with interior cut",
                ],
                [
                    "3a_ref BottleneckTx_MaxMargin",
                    "124,618",
                    "Original layer 17 Scope with interior cut",
                ],
                [
                    "3R_NoLedger",
                    "106,919",
                    "Gate plus residual attention, flags forced to zero",
                ],
                [
                    "3R_Full",
                    "106,919",
                    "Learned flags and bias, absent-key retract blocked",
                ],
                [
                    "3R_Full_ObjGuard",
                    "shared with Full",
                    "Full cut and weights, conflicting object protected",
                ],
                [
                    "4 Annotated_Ceiling",
                    "0",
                    "Predicted operands with annotated actions",
                ],
            ],
        )
    )
    add("""Gate mixes layers 10, 17 and 22 with a learned softmax after separate training-only per-dimension standardization of word and terminal states. The 3,072-wide terminal and attention pool feed the four-way readout with 0.35 dropout. Scope retains its original 1,536 to 24 to 64 projection. The two residual arms train a fresh, full-width Gate jointly with a branch that consumes the same standardized mixture. Its bounded 48-wide projection, predicted type embeddings, three pointer word anchors and terminal form a query over all unpadded words in the clause. It uses four attention heads, 0.35 dropout, residual addition and layer normalization. No projection reduces the width of the base readout.

Both residual output maps and the three-flag bias start at zero. Each residual head matched its Gate exactly before training on all 3,136 rows per seed in evaluation mode. Both arms had identical starting tensors. Full supplies key presence, value equality and value conflict to the query and linear bias. The [training receipts](LOCK.json) record learned mixtures and output norms. The NoLedger bias stayed at zero.""")
    add("## Validation-only selection")
    add("""Activity is max(WRITE, RETRACT) minus max(REJECT, ABSTAIN). Direction is WRITE minus RETRACT. At or above the activity cut, choose WRITE if direction reaches its cut and RETRACT otherwise. Below the activity cut the higher of REJECT and ABSTAIN wins, with ties going to REJECT. Raw labels are scored before any execution mask.

Each axis includes every distinct validation score, zero and the next representable value above its maximum. We minimized the original integer sum of positive rate violations, then maximized raw label matches. A positive minimum marks a diagnostic fallback. Arm 0a minimizes the sum of absolute cuts on this optimum. For the interior selector, each grid point represents the interval open on the lower side and closed on the upper side. We used the midpoints of contiguous optimal bands in score units, splitting at gaps, maximizing the smaller margin, then their sum, then minimizing L1 and taking lexicographic order. The independent sweep verified rectangular connected components for all observed optima. The bottleneck on the first two seeds had two disconnected regions each.

Feasible counts include cells below the best label accuracy. The full set of zero, original and interior cuts and their validation results is in [OPERATING_POINTS.csv](OPERATING_POINTS.csv). The table shows deployed cuts rounded to four decimals. No test scores changed a cut.""")
    add(
        table(
            [
                "Seed",
                "Arm",
                "Feasible",
                "Optimal",
                "Labels / 1,008",
                "Activity",
                "Direction",
            ],
            [
                [
                    r["seed"],
                    r["arm"],
                    r["feasible"],
                    r["optimal"],
                    r["labels"],
                    fmt(r["activity"], 4),
                    fmt(r["direction"], 4),
                ]
                for r in op
                if r["deployed"] == "1" and r["arm"] != ARMS[5]
            ],
        )
    )
    add(
        """The 0a cut was strictly inside the perfect validation band on all three seeds. It was away from the center, with activity distance to the nearest boundary of 0.757, 2.434 and 1.195 respectively. Centering raised the activity cut on two seeds, which made acceptance harder there. For example, on seed 24017 “The mentor chosen by Jazided is indeed Jisired.” scored 0.321 in activity and 9.653 in direction. 0a wrote the correct triple. 0b abstained at 1.552 with identical logits. The bottleneck had no feasible cell on 24089. Its interior rule moved T1 retrieval from the earlier 61/216 to 59/216."""
    )
    add("## Layer A | Raw labels")
    add(
        """Each row covers 3,024 opportunities. W means WRITE, R means RETRACT, J means REJECT and B means ABSTAIN. The annotated control has no learned logits. [ACTION_LABELS.csv](ACTION_LABELS.csv) includes the four pre-mask logits, thresholds, predicted state, raw label, key-gated label and executed decision. [CONFUSION.csv](CONFUSION.csv) and [TEMPLATES.csv](TEMPLATES.csv) give all seven classes and every frame."""
    )
    add(
        table(
            [
                "Set",
                "Arm",
                "W",
                "R",
                "J",
                "B",
                "Correct",
                "Negation W / 432",
                "Negation J / 432",
            ],
            [
                [
                    p,
                    a,
                    *[total(g, "raw_" + name) for name in OPS],
                    total(g, "labels"),
                    *[
                        one(g, cls=CLASSES[3])["raw_" + name]
                        for name in ("WRITE", "REJECT")
                    ],
                ]
                for p, a, g in groups(conf)
            ],
        )
    )
    add("### Full residual head by intervention")
    add(
        table(
            ["Set", "Class", "Exact triples / 432", "W", "R", "J", "B"],
            [
                [
                    r["split"],
                    [
                        "Current",
                        "Correction",
                        "Revocation",
                        "Negation",
                        "Hypothetical",
                        "Attributed",
                        "Ambiguous",
                    ][CLASSES.index(r["cls"])],
                    r["exact"],
                    *[r["raw_" + name] for name in OPS],
                ]
                for r in select(conf, arm="3R_Full")
            ],
        )
    )
    add("""**T1.** Full abstained on 70/72 “As things stand” clauses, six “For the time being” clauses and two “indeed” clauses. All 78 had the right operands. The original probe missed 62, two and zero respectively. Full rejected all 432 negations. On the possessive “X's r is not Y” form the bottleneck wrote all 72, while both probe cuts and both residual models rejected all 72.

**T2.** Full abstained on 48/72 “It is now certain” and 46/72 “We can confirm” statements, plus four beginning with “Today”. The pointer reversed or missed four other current triples. All 32 false additions involved exact operands. Contrastive “Someone else, not Y” accounted for 28 and “Today X does not have Y” for four. The fresh possessive form “X's current r is not Y” again produced 72/72 writes from the bottleneck and 72/72 rejections from Full. The success on possessive syntax therefore provides limited evidence about polarity elsewhere.""")
    add("## Layer B | What changed in the ledger")
    add(
        """G1 counts exact current commits. G2 counts commits on negated, hypothetical, attributed and ambiguous clauses, including overwrites. G3 counts actual wrong removals and independently caps raw current-to-RETRACT labels. G4 requires both a correct conflicting live update and removal of the intended live key on their respective probes. A valid deletion under the original rule checks the key only. An invalid operand can receive a raw label but cannot write. [LEDGER_EFFECTS.csv](LEDGER_EFFECTS.csv) separates these events."""
    )
    add(
        table(
            [
                "Set",
                "Arm",
                "Current / 432",
                "False writes / 1,728",
                "False deletes / 1,296",
                "Raw A to R / 432",
                "Updates / 216",
                "Revokes / 216",
                "All writes",
                "All deletes",
            ],
            [
                [
                    p,
                    a,
                    *[
                        total(g, k)
                        for k in [
                            "current",
                            "false_writes",
                            "false_deletes",
                            "raw_current_retract",
                            "live_updates",
                            "live_revokes",
                            "writes",
                            "deletes",
                        ]
                    ],
                ]
                for p, a, g in groups(bs)
            ],
        )
    )
    add("""**Ledger interventions.** Switching the intended prior changed one of 1,512 Full raw labels on T1 and zero on T2. The absent-key mask mapped 218 T1 and 214 T2 raw retractions to ABSTAIN in the matched probes. On live revocations Full recovered 202 of 206 retrievable keys on T1 and 214 of 216 on T2. G4 always uses all 216 intended live opportunities per battery.

**Object guard.** The isolated execution check changed zero G3 errors, zero successful live revocations and zero answers on every seed. No conflicting live object received a Full RETRACT in either matched probes or retrieval. This rules out measured degradation here but leaves the benefit on real cross-object errors unobserved. An independent 84-case [truth table](GUARD_TRUTH_TABLE.csv) exercises every arm, state and raw action. It confirms that the guarded arm keeps the mismatched value and deletes the matching one. See [GUARD_IMPACT.csv](GUARD_IMPACT.csv).""")
    add("## Layer C | Retrieval from an empty ledger")
    add(
        """The tokenizer resets at each closed clause. Each query follows 16 dispersed facts. Stress adds four nonfacts about the first key. Edit + stress also changes the path endpoint and revokes a distractor. The ledger never faces 32-slot capacity pressure. Each battery crosses three lengths, three conditions, four hop counts and two repetitions per seed. These are marginal counts for the same questions. The [joint breakdown](RETRIEVAL_BY_HOP.csv) has six observations per combination per arm. [QUERIES.csv](QUERIES.csv) and [REQUIRED_LINKS.csv](REQUIRED_LINKS.csv) retain the target, answer, stream digest and each required link."""
    )
    retrieval = []
    for p, a, g in groups(qs):
        retrieval.append(
            [
                p,
                a,
                total(g, "hit"),
                *[total(select(g, hop=j), "hit") for j in range(1, 5)],
                *[
                    total(select(g, condition=j), "hit")
                    for j in ("clean", "stress", "edit_stress")
                ],
                *[total(select(g, length=n), "hit") for n in LENS],
            ]
        )
    add(
        table(
            [
                "Set",
                "Arm",
                "All / 216",
                "1 / 54",
                "2 / 54",
                "3 / 54",
                "4 / 54",
                "Clean / 72",
                "Stress / 72",
                "Edit + stress / 72",
                "4K / 72",
                "8K / 72",
                "16K / 72",
            ],
            retrieval,
        )
    )
    add("""All 540 required links and 216 queries had exact proposals on T1. T2 had 534/540 exact links and 215/216 exact queries. With annotated actions this left seven T2 failures. Full lost 70 T1 answers to abstention at the first broken link. Its 101 T2 misses comprised 85 abstentions, ten later overwrites, five operand errors and one query error. The first break can mask later errors. [ATTRIBUTION.csv](ATTRIBUTION.csv) uses one cause per miss.

The paired counts below compare the same queries. A gain means only the candidate answered correctly, a loss means only its comparator did. [PAIRED.csv](PAIRED.csv) also compares raw accuracy and individual ledger metrics.""")
    add(
        table(
            [
                "Set",
                "Comparator",
                "Candidate",
                "Both correct",
                "Gains",
                "Losses",
                "Net",
            ],
            [
                [
                    r[k]
                    for k in (
                        "split",
                        "baseline",
                        "candidate",
                        "both",
                        "candidate_only",
                        "baseline_only",
                        "delta",
                    )
                ]
                for r in select(pairs, metric="hit")
            ],
        )
    )
    add("## Per-seed gate decisions")
    add("""Each seed must reach 130/144 current commits, at most 11/576 false additions, at most 8/432 false deletions and 7/144 raw current retractions, and at least 62/72 live corrections and 62/72 live revocations. G5 requires more answers than 0a, at least 80% of the annotated ceiling and a hit at each of two, three and four hops on that seed. The required answer count is the larger of the comparator plus one and the rounded-up ceiling fraction. Arm 0a cannot beat itself. Raw current retractions were zero throughout.

Validation feasibility and all six gates were required independently for every seed and battery. Precedence was guarded Full, Full, NoLedger, 0b, then the reference if it alone qualified. Qualification by both a residual and 0b would have sent both forward. No escalation was permitted. [STAGE1_VERDICT.json](STAGE1_VERDICT.json) and [BY_SEED.csv](BY_SEED.csv) preserve the full decision.""")
    for p in sets:
        add("### " + p)
        grid = []
        for s in SEEDS:
            g = select(bs, split=p, seed=s)
            floor = max(
                int(one(g, arm="0a")["correct"]) + 1,
                math.ceil(0.8 * int(one(g, arm="4")["correct"])),
            )
            for r in g:
                fail = (["val"] if r["validation"] == "0" else []) + [
                    "G" + str(i) for i in range(1, 7) if r["G" + str(i)] == "0"
                ]
                grid.append(
                    [
                        s,
                        r["arm"],
                        *[
                            r[k]
                            for k in (
                                "current",
                                "false_writes",
                                "false_deletes",
                                "live_updates",
                                "live_revokes",
                                "correct",
                            )
                        ],
                        floor,
                        ", ".join(fail) or "none",
                    ]
                )
        add(
            table(
                [
                    "Seed",
                    "Arm",
                    "Current",
                    "False writes",
                    "False deletes",
                    "Updates",
                    "Revokes",
                    "Answers",
                    "Need",
                    "Failed",
                ],
                grid,
            )
        )
    add("""### G6 controls

Two distinct future completions after the same closed clause preserved the entire pointer and logit record on all 504 prefix trials across the six cells. Every proposed name in the 3,024 renamed clauses was traceable to its input. Exact binding counts below distinguish provenance from correctness. NoLedger was evaluated with all three flag states, with identical logits. The constant abstainer had no current commit, update, live revocation or answer and failed G1, G4 and G5. The [controls](CONTROLS.csv) include the number of distinct and scrambled clauses checked per cell. The encoder, pointers and learned heads retained their locked fingerprints.""")
    add(
        table(
            [
                "Set",
                "Seed",
                "Prefixes / 84",
                "Bound / 504",
                "Valid / 504",
                "Exact / 504",
                "Flag checks",
            ],
            [
                [
                    r[k]
                    for k in (
                        "split",
                        "seed",
                        "prefix",
                        "bound",
                        "valid",
                        "exact",
                        "noledger",
                    )
                ]
                for r in ctrls
            ],
        )
    )
    add("## Shortest observed counterexamples")
    add(
        """These are observed closed clauses with exact predicted triples, ranked within each displayed battery, arm and failure by BPE count, byte length, text, state and index. They were never shortened or rescored. [COUNTEREXAMPLES.csv](COUNTEREXAMPLES.csv) also separates every seed and includes the cases with extraction errors, initial edges, scores and thresholds."""
    )
    counter = []
    for p in sets:
        for a in ARMS[:5]:
            for failure in (
                "missed_current",
                "false_write",
                "false_delete",
                "missed_update",
                "missed_revocation",
            ):
                if failure in ("missed_update", "missed_revocation") and a != "3R_Full":
                    continue
                ex = select(examples, split=p, arm=a, exact=1, failure=failure)
                if not ex:
                    continue
                r = min(
                    ex,
                    key=lambda x: (
                        int(x["tokens"]),
                        len(x["text"]),
                        x["text"],
                        x["live"],
                        int(x["index"]),
                    ),
                )
                counter.append(
                    [
                        p,
                        a,
                        r["seed"],
                        r["tokens"],
                        r["text"],
                        r["state"],
                        r["gold"],
                        r["execution"],
                    ]
                )
    add(
        table(
            ["Set", "Arm", "Seed", "BPE", "Clause", "Prior", "Gold", "Executed"],
            counter,
        )
    )
    add(
        """The T2 Full error “Today Hogarop does not have Fapovat for a friend.” illustrates a polarity failure with exact extraction. With the key absent its activity was 0.512 and direction 3.180, both above the locked cuts of −0.333 and −0.799. It also wrote the negation with the key live. On “Dikagoh's current partner is Honataj.” the pointer returned Honataj as subject. The correct WRITE label could not commit the intended triple. The two failure types need different remedies."""
    )
    add("## GPU measurement and teardown")
    add(f"""The guarded worker used the {teardown["device"]} and PyTorch {teardown["torch"]} with CUDA initialized before peak resets. Offline loading verified the local checkpoint. Training and validation peaked at {fmt(teardown["fit_peak"] / 2**20)} MiB allocated. Primary accuracy reuses scores for repeated clauses with causal state selection. To measure cost, the worker separately ran 378 uncached byte-to-answer passes, nine per arm, battery and length, balanced across the three conditions and randomized across arms. Each timed pass resegmented bytes, retokenized, ran the encoder, pointer and selected head, then executed the ledger. Dependent decisions select from precomputed state alternatives. All timed events, packed ledger digests and answers matched offline replay.

The table pools both batteries, 54 timed questions per arm and 18 per length. Peaks are CUDA allocated MiB. Energy per correct answer uses timed answers only. [HARDWARE.csv](HARDWARE.csv) separates batteries and lengths and includes reserved and NVML memory. [MEASUREMENTS.csv](MEASUREMENTS.csv) contains each measured interval.""")
    hw = []
    for a in ARMS:
        g = select(h, split="both", arm=a)
        r = one(g, length="all")
        hw.append(
            [
                a,
                r["correct"],
                fmt(r["tok_s"], 0),
                *[fmt(one(g, length=n)["allocated_MiB"]) for n in LENS],
                *[fmt(r[k], 3 if k == "Wh" else 2) for k in ("W", "J_correct", "Wh")],
            ]
        )
    add(
        table(
            [
                "Arm",
                "Timed hits / 54",
                "Tokens/s",
                "4K MiB",
                "8K MiB",
                "16K MiB",
                "Mean W",
                "J/correct",
                "Wh",
            ],
            hw,
        )
    )
    add(f"""NVML polling requested 5 ms. Across {board["samples"]:,} samples, median spacing was {fmt(board["median_poll_ms"], 3)} ms and the 99th percentile was {fmt(board["p99_poll_ms"], 3)} ms. Trapezoidal integration used actual timestamps and measured endpoints. The monitored window, including model loading, fits, scoring, timing and cleanup, lasted {fmt(board["seconds"])} s and averaged {fmt(board["mean_W"])} W, for {fmt(board["joules"])} J or {fmt(board["Wh"], 3)} Wh. Maximum sampled board memory was {fmt(board["max_MiB"])} MiB. These are board-only readings with no idle subtraction. Host energy and whole-system energy were unavailable. Polling can repeat sensor values. CPU audit work overlapped some timing windows, so these are observed throughputs on a shared host. The short-length peaks do not establish asymptotic memory scaling.

[GPU_TEARDOWN.json](GPU_TEARDOWN.json) reports {teardown["allocated_bytes"]} allocated bytes, {teardown["reserved_bytes"]} reserved bytes, {teardown["post_mib"]} MiB in nvidia-smi after exit, guarded return code {teardown["exit_code"]} and WEIGHTS={teardown["WEIGHTS"]}. No weights were serialized.""")
    cells = sum(
        int(r["cells"])
        for r in op
        if r["deployed"] == "1"
        and r["arm"] in ["0b", "3a_ref", "3R_Full", "3R_NoLedger"]
    )
    add("## Reproduction and verification")
    add(f"""[verify_astra66.py](verify_astra66.py) uses the CPU to reconstruct fixture order and token counts, sweep {cells:,} validation grid cells across 12 fits in descending activity order, check the connected optimal regions, reconstruct 42,336 held-out decisions and replay 3,024 query runs including slot assignment, chronology and packed state. It reintegrates the power trace, checks the stop rule and regenerates the tables. It does not rerun the neural network. The verifier trusts the sealed raw outputs and reference fingerprints for the neural forward pass.

[mutate_astra66.py](mutate_astra66.py) detected {mutations["killed"]}/{mutations["total"]} in-memory faults, with zero survivors or crashes. The three interpreter modes `-I -B`, `-I -O -B` and `-I -B -W error` produced matching stdout and zero stderr for both scripts. See [MUTATIONS.json](MUTATIONS.json) and [R4_PARITY.json](R4_PARITY.json). The AST audit rejects bare assertions. The checksum list covers the fixed local artifacts except itself and the live session transcript.

To verify in place, run the commands below with the adjacent source trees and cached tokenizer available. The scripts use the requested environment if the system interpreter lacks the dependencies. A fresh GPU reproduction requires a separate empty sibling directory with the registered local sources, brief and guard script. Run `register66.py` first and then `./guard66.sh`. The original locks prevent a second fit in this directory.

```bash
python3 -I -B verify_astra66.py
python3 -I -B mutate_astra66.py
sha256sum -c SHA256SUMS.txt
```""")
    return "\n\n".join(lines) + "\n"
