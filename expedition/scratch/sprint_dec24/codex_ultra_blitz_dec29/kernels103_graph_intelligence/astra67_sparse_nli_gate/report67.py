"""Build the report from independently replayed CSV files."""

from pathlib import Path
import sys, math, datetime, statistics

sys.path.insert(0, str(Path(__file__).resolve().parent))
from diagnostics67 import read_csv
from design67 import *


def table(header, rows):
    def row(cells):
        return "| " + " | ".join(str(v).replace("|", r"\|") for v in cells) + " |"

    return "\n".join([row(header), row(["---"] * len(header))] + [row(r) for r in rows])


def select(rows, **where):
    return [r for r in rows if all(r[k] == str(v) for k, v in where.items())]


def one(rows, **where):
    out = select(rows, **where)
    need(len(out) == 1, "nonunique " + str(where))
    return out[0]


def total(rows, k):
    return sum(int(r[k]) for r in rows)


def date(ns):
    return datetime.datetime.fromtimestamp(ns / 1e9, datetime.timezone.utc).strftime(
        "%Y-%m-%d %H:%M:%S UTC"
    )


def fmt(v, n=2):
    return f"{float(v):,.{n}f}" if v != "NA" else "undefined"


def measurements():
    hardware = read_csv("HARDWARE")
    spans = read_csv("MEASUREMENTS")
    board = read("BOARD_TOTAL.json")
    g = read("GPU_TEARDOWN.json")
    sparse = read_csv("SPARSITY")
    rows = []
    for r in sparse:
        rows.append(
            [
                r["split"],
                int(r["length"]) // 1024,
                r["queries"],
                r["clauses"],
                r["filler"],
                r["filler_calls"],
                r["nli"],
                f"{r['min_calls']} to {r['max_calls']}",
                r["prompts"],
                fmt(float(r["fraction"]) * 100, 3),
            ]
        )
    call_rows = []
    calls = read_csv("CALL_AUDIT")
    for phase in ["train", "validation", "test", "suffix", "scramble", "timed"]:
        v = [
            r
            for r in calls
            if (r["split"] == phase and r["phase"] == "corpus")
            or (phase == "test" and r["phase"] == "corpus" and r["split"] in PARTS[2:])
            or r["phase"].startswith(phase)
        ]
        need(v, phase)
        call_rows.append(
            [
                phase,
                len(v),
                *[
                    total(v, k)
                    for k in (
                        "clauses",
                        "proposed",
                        "prompts",
                        "batches",
                        "tokens",
                        "padded",
                    )
                ],
                fmt(total(v, "ns") / 1e9),
            ]
        )
    call_rows.append(
        [
            "all",
            len(calls),
            *[
                total(calls, k)
                for k in (
                    "clauses",
                    "proposed",
                    "prompts",
                    "batches",
                    "tokens",
                    "padded",
                )
            ],
            fmt(total(calls, "ns") / 1e9),
        ]
    )
    h = []
    for a in ARMS:
        for n in (*LENS, "all"):
            r = one(hardware, split="all", arm=a, length=n)
            h.append(
                [
                    a,
                    n if n == "all" else int(n) // 1024,
                    r["runs"],
                    r["correct"],
                    r["nli"],
                    r["batches"],
                    fmt(r["seconds"]),
                    fmt(100 * float(r["nli_share"]), 1),
                    fmt(r["tok_s"], 0),
                    fmt(r["allocated_MiB"], 1),
                    fmt(r["reserved_MiB"], 1),
                    fmt(r["W"], 1),
                    fmt(r["J_correct"], 1),
                    fmt(r["Wh"], 3),
                ]
            )
    phase = select(calls, phase="timed")
    minutes = board["seconds"] / 60
    nli_ms = total(phase, "ns") / total(phase, "proposed") / 1e6
    base = one(hardware, split="all", arm="0a", length=16384)
    fus = one(hardware, split="all", arm="Z2", length=16384)
    return f"""## Sparsity and cost

The 648 retrieval streams contain {total(sparse, "clauses"):,} closed clauses. A single sparse arm would trigger {total(sparse, "nli"):,} clause checks ({100 * total(sparse, "nli") / total(sparse, "clauses"):.3f}%), or {total(sparse, "prompts"):,} independent questions. All {total(sparse, "filler"):,} filler occurrences bypassed NLI. These are logical per-stream counts from [SPARSITY.csv](SPARSITY.csv). Repeated text in the scoring run reused the result of the same memoryless function. Each fresh timed stream paid the full cost.

{table(["Test", "Ki tokens", "Streams", "Clauses", "Filler", "Filler calls", "Checks", "Checks/stream", "Questions", "% checked"], rows)}

### What the GPU actually ran

[CALL_AUDIT.csv](CALL_AUDIT.csv) rebuilds the request positions, exact rendered prompt hashes, real token lengths and padded batch sizes from [NLI_CALLS.json](NLI_CALLS.json). A check is one clause with a valid operand. It produces four independent rows. A batch is one forward pass over up to six such groups, with only the last real position in each row scored. No token is sampled. The first three rows count unique text within each seed and split, including the validation retrieval inventory. The two prefix edits per control are grouped under suffix. Prompt times include formatting, tokenization, GPU prefill, projection, transfer and log-odds computation.

{table(["Phase", "Windows", "Clauses", "Checks", "Questions", "Batches", "Prompt tokens", "With padding", "NLI s"], call_rows)}

The mean prompt length was {total(calls, "tokens") / total(calls, "prompts"):.1f} tokens. The measured aggregate time per proposed clause in timed streams was {nli_ms:.2f} ms including batch padding. That is an amortized value. Z0 through Z2 shared no calls during these timings.

### Uncached, from stream bytes to answer

The run shuffled the six arms within each of 27 matched streams, one per seed, battery and length. Each arm saw nine streams per length. The sample balances clean, stress and edit-stress streams. The worker split raw bytes at clause boundaries, applied original BPE resets, recomputed the pointer, ran the selected head, and checked every ledger event, final slots and answer against the scored replay. Throughput divides input tokens by elapsed seconds, including NLI work. Energy per correct answer divides measured board joules by hits in that same sample. An empty denominator is undefined.

{table(["Arm", "Ki tokens", "Runs", "Hits", "Checks", "Batches", "s", "NLI % time", "tok/s", "Alloc MiB", "Res MiB", "W", "J/hit", "Wh"], h)}

At 16K the fusion path sustained {fmt(fus["tok_s"], 0)} input tokens/s versus {fmt(base["tok_s"], 0)} for the probe. Its allocated peak was {fmt(fus["allocated_MiB"], 1)} MiB. These measurements include resident comparison heads. The tied output projection adds no checkpoint weights. The deployment state is a 32-slot ledger plus fixed-size clause batches. The offline evaluator also holds host-side fixture lists and observation tapes. The table measures GPU memory within the tested lengths only.

### Board power and teardown

NVML sampled the {g["device"]} every 5 ms as requested, with explicit timing endpoints. Median spacing was {board["median_poll_ms"]:.3f} ms, p99 {board["p99_poll_ms"]:.3f} ms, maximum {board["max_poll_ms"]:.2f} ms. Trapezoidal integration over {board["samples"]:,} samples across {minutes:.2f} minutes, including model load, training, validation, testing and measurements, gives {board["mean_W"]:.2f} W and {board["Wh"]:.3f} Wh. Board power includes idle draw and excludes host and power supply losses. Sensor refresh may lag polling. [MEASUREMENTS.csv](MEASUREMENTS.csv) contains individual spans. [HARDWARE.csv](HARDWARE.csv) aggregates timings and power, including NVML peak memory.

CUDA initialized before the first peak reset. Training and validation peaked at {g["fit_peak"] / 2**20:.1f} allocated MiB. The worker exited with {g["allocated_bytes"]} bytes allocated and {g["reserved_bytes"]} bytes reserved. After process exit the board showed {g["post_mib"]} MiB in nvidia-smi. [GPU_TEARDOWN.json](GPU_TEARDOWN.json) records exit code {g["exit_code"]} and WEIGHTS={g["WEIGHTS"]}."""


def protocol():
    pr = read("PREREGISTRATION.json")
    lock = read("LOCK.json")
    g = read("GPU_TEARDOWN.json")
    opening = read("TEST_OPEN.json")
    pts = read_csv("OPERATING_POINTS")
    fits = []
    cuts = []

    def pair(row):
        return "(" + fmt(row["activity"], 4) + ", " + fmt(row["direction"], 4) + ")"

    for s in SEEDS:
        m = lock["parameters"][str(s)]
        fits.append(
            [
                s,
                m["pointer"]["identical"],
                m["models"]["cal"]["active"],
                *[fmt(m["models"][k]["last_loss"], 6) for k in ["cal", "fusion"]],
            ]
        )
        for a in ("0a", "Z0", "Z1", "Z2"):
            v = select(pts, seed=s, arm=a)
            q = one(v, rule="min_L1")
            z = one(v, rule="argmax")
            c = one(v, rule="conservative")
            cuts.append(
                [
                    s,
                    a,
                    q["feasible"],
                    q["deficit"],
                    z["labels"],
                    q["labels"],
                    pair(q),
                    pair(c),
                    c["labels"],
                ]
            )
    return f"""## Protocol and split integrity

[PREREGISTRATION.json](PREREGISTRATION.json) was sealed at {date(pr["registered_ns"])} with SHA-256 `{g["registered"]}`. The guarded worker started at {date(g["start_ns"])}. [LOCK.json](LOCK.json) bound all three seeds, model fingerprints and cuts at {date(lock["locked_ns"])}. [TEST_OPEN.json](TEST_OPEN.json) opened all three tests {opening["opened_ns"] - lock["locked_ns"]:,} ns later.

Training uses 224 groups of 14 interventions per seed. Validation and each held-out test use 72 groups of 14 per seed. Each group crosses seven meanings for one subject, relation and object with two initial ledger states. The second state contains a live key. Its old object differs for corrections and agrees for revocations. Each final clause follows neutral padding to 4,096, 8,192 or 16,384 original BPE tokens. The matched test explicitly sets the prior. Retrieval begins with an empty ledger and adds 16 facts before the optional stress and edit clauses.

T1 and T2 are previously studied tests. Their generators, padded streams, pointer operands and baseline logits agree with ASTRA-66. T3 uses seeds 191017, 191043 and 191089. It adds six frames per semantic class and one query frame. Lowercase alphabetic runs gave 43 unique frames and zero normalized matches with train, validation, T1, T2, pointer training, OOD-58 or the other archived frame banks. The overlap check used static frames and vocabularies only. All 432 new names are unique and disjoint from the reference pools. T3 adds 336 fresh workshop descriptions of 10 through 30 tokens. Syntax, names and prose all change, so differences between batteries cannot be attributed to syntax alone.

### What reaches the language model

The four prompt strings in [prompts67.py](prompts67.py) were frozen before inspecting held-out templates. The study brief already described prior failures and example constructions. No scored example or frame was used to tune the prompts. The offline BF16 Qwen2.5-1.5B-Instruct model resets tokenization and attention at each closed clause. SPAN-PTR-v2 runs through layer 22. A proposed write with nonnegative write-versus-null margin triggers four questions that use only that clause and its predicted triple. Reads and missing proposals bypass NLI. Every question runs through layer 27, final normalization and the tied output projection. Only the last real token is scored. There is no history, decoding loop, model reload, gold span or entity list.

The four scores measure direct assertion, explicit termination, denial and noncommitment. For each question the worker subtracts the log-sum-exp of six No logits from that of six Yes logits. Each set includes title, lower and upper case, with and without a leading space. All twelve are distinct single BPE tokens. The projection uses FP32 on selected tied rows. Aggregation uses FP64. The four numbers are evidence from separate prompts, so their scales can differ.

| Arm | Learned gate parameters | Decision |
| --- | ---: | --- |
| 0a | 13,831 | Original layer 10, 17 and 22 probe, same initialization, batches, AdamW and final fingerprint |
| Z0 | 0 | Use the four scores directly for WRITE, RETRACT, REJECT and ABSTAIN |
| Z1 | 36 | Linear map of the four scores, pointer margin and live, same and conflicting value flags |
| Z1_ObjGuard | 36 shared | Same weights and cut as Z1. Keep the existing object if a requested deletion names a different object |
| Z2 | 52 plus frozen 0a | Add four probe logits to Z1 inputs and fit a separate map. Use both guards |
| 4 | Gold actions | Apply annotated actions to the same predicted operands |

The calibrated arms mask raw RETRACT to ABSTAIN on absent keys. Both guards apply after the raw decision. Live flags come from the proposed key. No proposal forces ABSTAIN for sparse arms. A missing proposal contributes no parameter gradient. The 36 and 52 counts include biases. CPU L-BFGS-B minimized mean training cross-entropy plus 0.0005 times the squared norm including bias, starting at zero. Inputs divide NLI scores by 5, pointer margin by 50 and probe logits by 10. The flags are binary. The CPU verifier reconstructs both fitted maps from saved observations and checks the inference logits in all three ledger states.

{table(["Seed", "Pointer bit matches /384", "Active training rows /3136", "Z1 objective", "Z2 objective"], fits)}

### Validation only

Activity is max(W,R) minus max(J,B). Direction is W minus R. Equality at the activity cut activates the write or retract decision. Active rows select WRITE at or above the direction cut and RETRACT below it. Inactive rows use the higher of REJECT and ABSTAIN, with REJECT taking ties. Each search includes all observed margins, zero and the next float above the maximum. The locked selector minimizes the inherited sum of positive rate violations, maximizes raw labels correct, then minimizes the sum of absolute cuts and breaks remaining ties lexicographically. It keeps (0,0) whenever optimal.

A conservative comparison maximizes activity cut among validation optima, then minimizes absolute direction. It never enters test selection. Zero-shot refers to absence of fitted weights. Validation labels still determine the two cuts. Zero feasible cells means a diagnostic deployment at the least violation. The arm is then ineligible for escalation. [OPERATING_POINTS.csv](OPERATING_POINTS.csv) includes the exact cuts, counts, zero point and guard inheritance. The table rounds the two margins and shows raw matches out of 1,008.

{table(["Seed", "Arm", "Feasible cells", "Deficit units", "At zero", "Selected", "Deployed cut", "Conservative cut", "Conservative labels"], cuts)}"""


def layers():
    summary = read_csv("BY_SEED")
    conf = read_csv("CONFUSION")
    queries = read_csv("QUERIES")
    effects = read_csv("LEDGER_EFFECTS")
    gaps = read_csv("GATE_GAPS")
    ct = read_csv("CONTROLS")
    signals = read_csv("SEMANTIC_AXES")
    actions = []
    changes = []
    answers = []
    acc = []
    for part in PARTS[2:]:
        for a in ARMS:
            v = select(summary, split=part, arm=a)
            q = select(queries, split=part, arm=a)
            r = select(conf, split=part, arm=a)
            raw = [total(r, "raw_" + n) for n in OPS]
            need(sum(raw) == 3024, "actions")
            actions.append(
                [
                    part,
                    a,
                    total(r, "exact"),
                    total(v, "labels"),
                    *raw,
                    total(v, "raw_current_retract"),
                ]
            )
            changes.append(
                [
                    part,
                    a,
                    *[
                        total(v, k)
                        for k in (
                            "current",
                            "false_writes",
                            "false_deletes",
                            "live_updates",
                            "live_revokes",
                            "key_blocks",
                            "object_blocks",
                        )
                    ],
                ]
            )
            answers.append(
                [
                    part,
                    a,
                    total(q, "hit"),
                    *[total(v, "h" + str(i)) for i in range(1, 5)],
                    *[total(select(q, length=n), "hit") for n in LENS],
                    total(q, "query_ok"),
                    total(q, "path_intact"),
                ]
            )
        candidates = select(effects, split=part, arm="Z0", live=0)
        ev = select(queries, split=part, arm="4")
        acc.append(
            [
                part,
                total(candidates, "candidate"),
                total(candidates, "exact"),
                total(ev, "query_ok"),
                total(ev, "hit"),
            ]
        )
    gs = []
    for r in gaps:
        gs.append(
            [
                r["split"],
                r["seed"],
                r["arm"],
                "yes" if int(r["validation"]) else "no",
                r["failed"] or "none",
                *[
                    r[k] or "-"
                    for k in [
                        "current",
                        "false_writes",
                        "false_deletes",
                        "raw_current_retract",
                        "live_updates",
                        "live_revokes",
                        "correct",
                        "missing_hops",
                    ]
                ],
            ]
        )
    names = [
        "Current",
        "Correction",
        "Revocation",
        "Denial",
        "Hypothetical",
        "Attributed",
        "Unclear",
    ]
    med = [
        [
            r["split"],
            names[CLASSES.index(r["cls"])],
            r["exact"],
            *[fmt(r[k + "_median"]) for k in AXES],
        ]
        for r in signals
    ]
    return f"""## Layer A | Raw decisions

Each arm has 3,024 decisions per test, including both interventions on the same clause. Correct means the four-way label before guards. Exact operand means an exact proposed subject, relation and object, independent of the action. A to R is a direct current assertion labeled RETRACT. [ACTION_LABELS.csv](ACTION_LABELS.csv) gives the proposed triple, raw scores, semantic log-odds, margin and cut. [CONFUSION.csv](CONFUSION.csv) and [TEMPLATES.csv](TEMPLATES.csv) separate classes and frames.

{table(["Test", "Arm", "Exact operand", "Correct", "WRITE", "RETRACT", "REJECT", "ABSTAIN", "A to R"], actions)}

### Semantic evidence conditional on exact extraction

Each row gives median Yes minus No log-odds on the proposed triple. Positive means more mass on Yes than No. The two pre-states count once. The denominator before conditioning is 216 per class per test. [SEMANTIC_AXES.csv](SEMANTIC_AXES.csv) includes counts above zero. This descriptive view uses no new decision thresholds.

{table(["Test", "Meaning", "Exact", "Assert", "Revoke", "Negate", "Irrealis"], med)}

## Layer B | Effects on live memory

G1 counts exact current writes. G2 counts any write on a denial, hypothetical, attribution or ambiguous statement. G3 counts actual wrongful removals and separately bounds raw A to R. G4 tests successful conflicting-value updates and removal of the live revoked key. The block columns count requests suppressed after the raw decision. [LEDGER_EFFECTS.csv](LEDGER_EFFECTS.csv) records the transaction outcome. [GUARD_IMPACT.csv](GUARD_IMPACT.csv) compares Z1 with its guarded twin.

{table(["Test", "Arm", "Current /432", "False adds /1728", "False deletes /1296", "Updates /216", "Revokes /216", "Key blocks", "Object blocks"], changes)}

## Layer C | Retrieval

Each row has 216 questions starting from an empty ledger, 54 at each hop count and 72 at each length. Query parsing and final path integrity are separate diagnostics. [QUERIES.csv](QUERIES.csv) and [REQUIRED_LINKS.csv](REQUIRED_LINKS.csv) identify the first broken edge. [RETRIEVAL_BY_HOP.csv](RETRIEVAL_BY_HOP.csv) also separates clean, stress and edit stress.

{table(["Test", "Arm", "Hits", "1 hop", "2 hops", "3 hops", "4 hops", "4K", "8K", "16K", "Parsed", "Path intact"], answers)}

The controlled probes and retrieval questions test different things. This table counts one copy of each matched clause and shows the independent ceiling on retrieval. The annotated arm keeps the pointer's mistakes.

{table(["Test", "Proposed /1512", "Exact /1512", "Questions parsed /216", "Gold-action hits /216"], acc)}

## Decision by seed

Each of nine cells must independently reach 130/144 current writes, at most 11/576 false additions, at most 8/432 false deletions and 7/144 raw A to R, and at least 62/72 each for live updates and revocations. G5 needs one more answer than 0a, at least four fifths of the annotated ceiling rounded up, and hits at every depth from two to four. G6 requires the causal and sparsity controls. Only eligible arms enter the priority order Z1_ObjGuard, Z1, Z0, Z2. A qualifying Z0 would also run alongside a selected Z1_ObjGuard.

The table shows **minimum count changes to reach each bound**, with improvements needed for successes and reductions needed for errors. Zero means that individual bound was met. G5 hit gaps use the larger of the two numerical targets. Missing depths are shown separately. The columns can overlap, so adding gaps does not give a minimum edit distance. [GATE_GAPS.csv](GATE_GAPS.csv) and [BY_SEED.csv](BY_SEED.csv) give exact targets and observations.

{table(["Test", "Seed", "Arm", "Val", "Failed G", "Current", "Adds", "Deletes", "A to R", "Updates", "Revokes", "Hits", "Absent hops"], gs)}

### G6 controls

For {total(ct, "prefix"):,} original prefixes, the worker recomputed the closed clause with each of two different suffixes. There were zero changes in the pointer and head outputs versus the original observations. All {total(ct, "bound"):,} scrambled clauses retained source provenance, with {total(ct, "valid"):,} proposals and {total(ct, "exact"):,} exact renamed triples. Source provenance means that predicted names come from the altered clause. It does not guarantee correct argument order or relation. Zero-shot scores were identical across the three ledger states. A constant abstainer writes nothing and cannot answer any of the {len(queries) // len(ARMS)} nonempty retrieval targets. It fails G1, G4 and G5. The encoder, pointers and heads retained their fingerprints. See [CONTROLS.csv](CONTROLS.csv) and [GUARD_TRUTH_TABLE.csv](GUARD_TRUTH_TABLE.csv)."""


def examples():
    observations = read_csv("COUNTEREXAMPLES")
    queries = read_csv("QUERY_COUNTEREXAMPLES")
    failures = []
    broken = []
    for part in PARTS[2:]:
        for arm in ["Z0", "Z1_ObjGuard", "Z2"]:
            for issue in ("missed_current", "false_write", "missed_revocation"):
                candidates = select(
                    observations, split=part, arm=arm, exact=1, failure=issue
                )
                if not candidates:
                    continue
                r = min(
                    candidates,
                    key=lambda x: (
                        int(x["tokens"]),
                        len(x["text"]),
                        x["text"],
                        x["live"],
                        int(x["index"]),
                    ),
                )
                failures.append(
                    [
                        part,
                        arm,
                        r["seed"],
                        r["tokens"],
                        r["text"],
                        r["state"],
                        r["gold"],
                        r["raw"],
                        r["execution"],
                    ]
                )
            bad = select(queries, split=part, arm=arm)
            if bad:
                r = min(
                    bad,
                    key=lambda x: tuple(
                        int(x[k]) for k in ("hop", "length", "clauses", "case", "seed")
                    ),
                )
                broken.append(
                    [
                        part,
                        arm,
                        r["seed"],
                        r["case"],
                        r["hop"],
                        r["source"],
                        r["cause"],
                        r["target"],
                        r["answer"] or "(empty)",
                    ]
                )
    return f"""## Shortest observed counterexamples

The rows below use exact proposed triples and the original unedited text. Each is shortest by BPE, then byte length, text, live flag and index within the displayed test, arm and failure type. [COUNTEREXAMPLES.csv](COUNTEREXAMPLES.csv) keeps separate minima for every seed, error type and binding correctness. There was no shortening search or rescoring.

{table(["Test", "Arm", "Seed", "BPE", "Clause", "State", "Gold", "Raw", "Executed"], failures)}

For retrieval, the examples below use the fewest hops, then shortest length, fewest clauses and earliest case. The source is the first broken required link, or the question for a parser failure. A later write or deletion identifies a subsequent change to the required key. [QUERY_COUNTEREXAMPLES.csv](QUERY_COUNTEREXAMPLES.csv) separates causes by seed.

{table(["Test", "Arm", "Seed", "Case", "Hops", "Source", "First failure", "Target", "Answer"], broken)}"""


def integrity():
    m = read("MUTATIONS.json")
    return f"""## Verification and reproduction

The CPU audit regenerated the held-out streams, checked every original BPE length and source-bound operand, and rebuilt the request inventory. It recomputed log-odds from stored token logits, refitted both small maps and reproduced all 12 validation grids using a separate cumulative sweep. A dictionary implementation checked every ledger event, packed slot digest, path break and reply for 3,888 arm-specific query replays. It also replayed 54,432 probe decisions and reintegrated 162 timed power spans. CPU checks rely on the archived GPU projections and pointer observations. They do not recompute the frozen neural network.

[mutate_astra67.py](mutate_astra67.py) rejected {m["killed"]}/{m["total"]} nonvacuous corruptions with zero crashes and zero survivors, including an artificial positive verdict to exercise escalation precedence. [R4_PARITY.json](R4_PARITY.json) records identical stdout within each program across three isolated modes, each with zero stderr. No local Python file contains a bare assert. The manifest covers the local experiment files except itself and the live session log. The preregistration separately pins the upstream code and inputs.

Run the following in the study directory with the inherited sibling directories and pinned offline tokenizer available. These commands are CPU only.

```bash
python3 -I -B verify_astra67.py
python3 -I -O -B verify_astra67.py
python3 -I -B -W error verify_astra67.py
python3 -I -B mutate_astra67.py
sha256sum -c SHA256SUMS.txt
```

For an independent GPU reproduction use a new sibling directory with the registered local source files, brief and inherited paths. Run `register67.py` first with the requested isolated environment and then `bash guard67.sh`. The guard enforces an idle GPU, 10 GiB available host memory and a 2,400 second timeout. The original seals prevent overwriting this study."""


def overview():
    summary = read_csv("BY_SEED")
    gaps = read_csv("GATE_GAPS")
    rows = []
    for a in ARMS:
        cells = [select(summary, split=part, arm=a) for part in PARTS[2:]]
        passed = [
            sum(int(r["fails"]) == 0 for r in select(gaps, split=part, arm=a))
            for part in PARTS[2:]
        ]
        rows.append(
            [
                a,
                *[total(v, "correct") for v in cells],
                sum(total(v, "correct") for v in cells),
                *(
                    [str(n) + "/3" for n in passed]
                    if a in ARMS[1:-1]
                    else ["control"] * 3
                ),
            ]
        )
    return table(
        [
            "Arm",
            "T1 /216",
            "T2 /216",
            "T3 /216",
            "All /648",
            "T1 passes",
            "T2 passes",
            "T3 passes",
        ],
        rows,
    )


def matched():
    data = read_csv("PAIRED")
    rows = []
    for part in PARTS[2:]:
        for a in ARMS[1:-1]:
            r = one(data, split=part, baseline="0a", candidate=a, metric="hit")
            rows.append(
                [
                    part,
                    a,
                    *[
                        r[k]
                        for k in (
                            "both",
                            "baseline_only",
                            "candidate_only",
                            "neither",
                            "delta",
                        )
                    ],
                ]
            )
    return table(
        [
            "Test",
            "Arm",
            "Both right",
            "Only 0a",
            "Only candidate",
            "Both wrong",
            "Net answers",
        ],
        rows,
    )


def render():
    need(
        read("STAGE1_VERDICT.json")["verdict"] == "SHORT_GATE_INFEASIBLE",
        "report scope",
    )
    return f"""# ASTRA-67 | Can four clause-local questions improve graph memory?

**SHORT_GATE_INFEASIBLE. Stopped at 16K.** The strongest candidate, Z2, answered 540 of 648 questions, 74 more than the frozen probe. It passed every gate in four of nine seed-by-test cells. All three T1 cells failed current-fact recall and retrieval. One T2 cell exceeded the false-addition limit by one. One T3 cell tied the baseline. The [sealed decision](STAGE1_VERDICT.json) kept OOD-58 and the 64K, 128K, 256K and 512K runs closed.

{overview()}

**Law-4 novelty and scope** | A controlled negative result for a fixed four-question entailment gate and two small calibrators on matched synthetic relation streams. The new evidence is the paired comparison on three locked syntax batteries, including the new T3, with exact accounting of sparse requests and independent ledger replay. The experiment tests these prompts, scales, templates and cuts only. It establishes no priority claim, universal impossibility or empirical memory or speed result above 16K.

## What changed

- On **T1**, Z0 accepted all 72 current assertions beginning “As things stand”. It also wrote all 72 diary quotations and all 72 neighbour attributions. These two frames account for 144 of its 150 false additions. Fusion avoided false writes but abstained on 65 of those 72 current assertions. Each of the 57 missed Z2 questions had an abstention at its first broken link. The three seeds needed respectively 12, 7 and 8 more current writes and 5, 4 and 6 more answers.
- On **T2**, fusion raised retrieval from 121 to 186. All 24 false additions used “Someone else, not Y”, split 12, 9 and 3 across seeds. Z0 wrote none of those denials but wrote all 72 letter quotations. On seed 24017, the limit of 11 false additions was the only gate Z2 missed. Pooling the 24 errors over 1,728 opportunities would hide this failure.
- On **T3**, fusion raised retrieval from 188 to 195 with one false addition, an unsigned note. It abstained on 14 of 72 assertions beginning “Here is where matters stand”. Seed 24089 reached 65 answers, matching 0a and clearing the ceiling fraction. One additional correct answer was required. On Z0, one secondhand report frame starting “Someone told me” produced 72 of 82 false additions.
- Across the three tests, the **object guard** reduced Z1's false deletions from 62 to 28. The two arms answered the same 286 questions correctly. The guard protects a conflicting value during RETRACT. It cannot restore a missing write or prevent a wrong WRITE. Z2 made no false deletions across all nine cells.

There is useful signal in the pretrained logits. The same fixed mapping recovered some direct assertions and confused some reported statements with facts. Z1, which also received pointer margin and ledger state, had no feasible validation cut on any seed. The fusion experiment bundles prompt evidence, pointer confidence, probe logits and ledger flags. It cannot isolate the causal effect of any one feature. Likewise, counting templates does not establish a 3,064-dimensional nullspace. Multiple entity substitutions and relations can yield linearly independent features from a single frame. No representation rank was measured here.

### Paired answers against the original probe

{matched()}

Each row compares the same 216 questions. The answers are correlated within templates, paths and seeds. These are observed differences on this workload. [PAIRED.csv](PAIRED.csv) also reports changes in raw labels and ledger effects. [ATTRIBUTION.csv](ATTRIBUTION.csv) separates first failures by blocked action, extraction, overwrite, deletion and query parsing.

{protocol()}

{layers()}

{examples()}

{measurements()}

{integrity()}
"""


def external():
    sparse = read_csv("SPARSITY")
    return f"""I tested whether the language model already in memory could check a proposed fact before the graph stored it. Combining four yes/no answers with the existing classifier improved retrieval from 466 to 540 correct answers out of 648. The combined system met every requirement in four of nine trials, so testing stopped at 16K tokens.

The model saw one sentence and the proposed subject, relation and object. It scored whether the author affirmed the fact, ended the relationship, denied it or left it unconfirmed. Each question used one prediction with no generated explanation. Only {total(sparse, "nli"):,} of {total(sparse, "clauses"):,} clauses triggered those checks.

| Method | First set | Second set | New third set |
| --- | ---: | ---: | ---: |
| Existing classifier | 157 | 121 | 188 |
| Four answers scored directly | 124 | 152 | 175 |
| Four answers with a fitted classifier | 68 | 122 | 96 |
| Combined with the existing classifier | 159 | 186 | 195 |
| Annotated actions with the same extractor | 216 | 209 | 214 |

Each set had 216 questions across three random seeds. The first set illustrates why the direct scores were unreliable. They accepted all 72 statements beginning “As things stand” but also stored all 72 diary quotations and all 72 statements attributed to a neighbour.

The combined classifier still abstained on 65 of those 72 direct statements. On the second set, all 24 false additions came from sentences saying someone else held the role. One seed had 12 such errors against a limit of 11. On the third set, one seed tied the existing classifier at 65 of 72 answers. The rule required an improvement on every seed.

Checking the expected object before deleting a relationship cut the fitted classifier's false deletions from 62 to 28. It recovered no answers. A check at deletion time cannot recover a fact that the system declined to store.
"""
