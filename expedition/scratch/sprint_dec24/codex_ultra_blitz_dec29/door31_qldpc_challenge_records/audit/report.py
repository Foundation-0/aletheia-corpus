"""Build the final local report from the locked receipts and the last snapshot."""

from pathlib import Path
from collections import Counter
import csv, json, hashlib, os, sys, re

base = Path(__file__).resolve().parent.parent
os.chdir(base)


def read(p):
    return Path(p).read_text().strip()


def load(p):
    return json.loads(read(p))


def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


pin = read("audit/pin.txt")
snap = "audit/final"
live = read(snap + "/head.txt")
url = "https://github.com/unitaryfoundation/qldpc-challenge"
docs = f"{url}/blob/{pin}/"
stats = load(snap + "/comparison.json")
order = "76-13-5 21-9-3-b 18-6-3 21-7-3 9-5-2-b 13-9-2".split()
cases = {c["new"]["slug"]: c for c in stats["results"]}
evidence = {t["slug"]: t for t in load("receipts/validated.json")}
r4 = {
    t["slug"]: t
    for t in map(json.loads, read("receipts/isolated.log").splitlines()[1:-1])
}
report = []


def para(t):
    report.append(t.strip() + "\n")


def table(headers, rows):
    strings = [
        "| " + " | ".join(str(t) for t in row) + " |"
        for row in [headers, ["---"] * len(headers), *rows]
    ]
    para("\n".join(strings))


def trips(a):
    return f"[[{a['n']},{a['k']},{a['d']}]]"


def link(s):
    return f"[`{s}`](pr_staging/codes/{s}.json)"


def when(group):
    return read(group + "/time.txt")[:19].replace("T", " ") + " UTC"


def names(path):
    return ", ".join(
        "#" + str(a["number"])
        for a in sorted(load(path + "/open.json"), key=lambda a: a["number"])
    )


def oldlink(a):
    return f"[`{a['slug']}`]({url}/blob/{live}/codes/{a['slug']}.json)"


def brackets(a):
    return "`" + trips(a) + "`"


def slots(a):
    if not a["cx"]:
        return "—"
    return "/".join(f"{q:g}" for q in dict.fromkeys(a["cx"]))


def eff(a):
    return f"{float(a['kd2_per_n']):.6f}"


def proof(a):
    return "exact" if a["exact"] else "claimed"


def display(v):
    return ", ".join(map(str, v))


para(f"""
# Six locally verified CSS frontier candidates

**29 December 2026 · CPU only · Local review package**

The strongest result is **`[[76,13,5]]` at check weight five**. With `n ≤ 76`, `d ≥ 5` and `w ≤ 5`, the largest published CSS dimension in the audited board was 11. The new entry encodes 13. Both existing weight-five codes at exactly `n = 76, k = 13` have distance four. At fixed length and dimension the change raises `kd²/n` from 2.736842 to 4.276316, a **56.25%** increase. The new circuit uses 63 flags and 12 CNOT slots per cycle.

**`[[21,9,3]]` uses six CNOT slots and two planar wiring graphs.** It reduces the 25-site single-layer CSS implementation at the same dimension, distance and check weight to 21 sites. The staged circuit takes six CNOT slots per cycle against ten in the 25-site memory files. Both memory distances are exactly three.

All six candidates advance the pinned [challenge frontier]({docs}TRACKS.md) in the trusted local gate. They remain ahead under a second comparison against the latest checked main branch, all open entries and the other five candidates. These are **repository-relative Pareto results**. Global priority and literature novelty remain unverified. No remote branch, issue or pull request was created.

[Review ZIP](submission_pack.zip) · [Inspect schedules interactively](schedules.html) · [Six separate patches](patches/) · [PR titles and bodies](drafts/) · [Staged tree](pr_staging/) · [Package hashes](SUBMISSION_SHA256SUMS) · [Full verification transcript](OFFICIAL_VERIFIER_OUTPUT.txt) · [Evidence manifest](SHA256SUMS)

## Resources and exact results

All lengths count data qubits. Planes count planar subgraphs partitioning the Tanner edges. Data layers count the geometric layout submitted to the challenge. A slot is one simultaneous CNOT matching. A memory cycle includes all slots, resets and readouts. The submitted `circuit.rounds` counts cycles. The score is `kd²/n`. Each name links to the actual sparse checks and witnesses.
""")
table(
    [
        "Code",
        "n",
        "k",
        "dX / dZ",
        "w",
        "Data layers",
        "Diameter",
        "Wiring planes",
        "CNOT slots",
        "Cycles",
        "Circuit X / Z",
        "kd²/n",
    ],
    [
        [
            link(s),
            a["n"],
            a["k"],
            f"{a['d']} / {a['d']}",
            a["w"],
            a["layers"],
            f"{t['diameter']:.6f}",
            len(t["layer_edges"]),
            slots(a),
            a["cycles"],
            f"{t['X']['memory']['d_circ']} / {t['Z']['memory']['d_circ']}",
            eff(a),
        ]
        for s in order
        for a, t in [(cases[s]["new"], r4[s])]
    ],
)
para("""
Each code distance has two replayable SAT lower bounds, a separate MILP check and exhaustive independent enumeration. Both memory circuits per code have exact fault distance for the supplied finite experiments and discrete Pauli noise locations. The challenge schema retains its witness-based `upper_bound` labels. The code proofs live in `certs/`. Circuit lower bounds are local results. No claim about a decoder, measured logical error rate, leakage, correlated faults outside this noise model or arbitrary storage time follows.

## What improved

For each candidate, take its own length and check weight as ceilings, and its distance as a floor. The following table maximizes `k` over published CSS entries. The local column uses the candidate’s locality or better. The all-layout column lifts that constraint. The packing column gives the largest total `k` fitting the length across any layout, with repetitions allowed, also counting the other staged entries and all pending claims. No open entry even met the three resource filters in the last audit.
""")
table(
    [
        "New entry",
        "Prior local best",
        "Prior all-layout best",
        "Best packing k",
        "New k",
        "Prior smallest n at ≥k and ≥d",
        "Open matches",
    ],
    [
        [
            link(s),
            oldlink(v["local"]) + " · " + str(v["local"]["k"]),
            oldlink(v["old"]) + " · " + str(v["old"]["k"]),
            v["side_by_side_all"][0],
            v["new"]["k"],
            oldlink(v["fewest_n"]),
            len(v["open"]),
        ]
        for s in order
        for v in [cases[s]]
    ],
)
para("""
The packing calculation uses the recurrence `K(t) = max(K(t−1), maxᵢ (kᵢ + K(t−nᵢ)))` over every allowed entry, with `K(0) = 0`. Giving even uncertified entries their claimed distances makes the comparison conservative. The challenge itself restricts the side-by-side test to certified distances. The strongest packing against the 13-site design uses two copies of `[[6,4,2]]`. For the two weight-five distance-three designs, the 18-site code also competes with the 21-site code once both are present.

### Published comparators

CSS unless the type column says otherwise. A dash marks a missing circuit or coordinate declaration. The circuit columns use the older entry’s reported distance and the mean number of distinct CX-bearing TICK intervals per declared cycle from each flattened Stim file. Both bases agree for entries with circuits. The challenge does not rank wiring thickness or CNOT slots, so no wiring-plane count was inferred from an older entry’s data coordinates. The proof column describes the older code certificate.
""")
peers = {}
for name in order:
    for key in ["local", "old", "fewest_n"]:
        ref = cases[name][key]
        peers[ref["slug"]] = ref
peers.update(stats["peers"])
table(
    [
        "Entry",
        "Type",
        "n",
        "k",
        "d",
        "w",
        "Data layers",
        "CNOT slots",
        "Cycles",
        "d_circ",
        "kd²/n",
        "Proof",
    ],
    [
        [
            oldlink(a),
            a["type"],
            a["n"],
            a["k"],
            a["d"],
            a["w"],
            a["layers"] or "—",
            slots(a),
            a["cycles"] or "—",
            a["d_circ"] or "—",
            eff(a),
            proof(a),
        ]
        for a in sorted(peers.values(), key=lambda a: (a["n"], a["k"], a["slug"]))
    ],
)
para(f"""
The [d-only pair audit](receipts/76-13-5/peer-audit.log) used seeds 51 and 52, two million trials per seed and pair depth ten. It reproduced five for the child and four for each 76-site comparator. The official decision was `credible`. The parent `[[77,14,5]]` has one more site and one more logical qubit. The child trades those resources. The existing `[[9,5,2]]` entry has weight six and the new one has weight five. The prior `[[21,9,3]]` is on the separate general stabilizer board. Both staged suffixes `-b` carry `known_parameters`.

There is no global `k = 11` limit at weight five. Even `[[76,12,4]]` exists. Among the published CSS entries with `w ≤ 5`, `[[756,378,2]]` achieves `k = 378` and `[[720,60,13]]` achieves `kd²/n = 14.083333`. The best published single-data-layer scores in the `w ≤ 5` and `w ≤ 6` slices are {eff(stats["leaders"]["w5 class0"]["kd2_per_n"])} and {eff(stats["leaders"]["w6 class0"]["kd2_per_n"])}. The bilayer `w ≤ 6` maximum is {eff(stats["leaders"]["w6 class1"]["kd2_per_n"])}. None of these aggregate score maxima is claimed here. Weight five falls in the official `weight-6` class. The 13-site weight-seven entry falls in `weight-8`.

## Pin, live audit and prior work

- The clean shallow [upstream snapshot]({url}/tree/{pin}) is `{pin}`. It has 12,083 entries including 9,203 CSS. The pinned [CONTRIBUTING.md]({docs}CONTRIBUTING.md), [submission guide]({docs}SUBMIT.md), [schema notes]({docs}schema/SCHEMA.md), [code schema]({docs}schema/code.schema.json), [certificate schema]({docs}schema/cert.schema.json), [verification programs]({url}/tree/{pin}/verify) and [CI workflow]({docs}.github/workflows/verify.yml) are preserved in [the checkout](upstream_qldpc_challenge/) with [SHA-256 digests](audit/pinned-files.sha256).
- The [last checked main commit]({url}/tree/{live}) is `{live}`. At {when(snap)} the main snapshot contained {stats["all"]:,} entries including {stats["css"]:,} CSS. See [intervening commits](audit/final/changes.txt), [file changes](audit/final/diff.tsv) and the [latest table](audit/final/board.csv). All six patches apply to both snapshots. Between the snapshots, #19037, #19038, #19040, #19041 and #19042 added data files. The validator, workflow and schema hashes are unchanged. All official verification described here is pinned to the first commit. A later merge or submission can alter the frontier.
- The exact command `gh pr list --repo unitaryfoundation/qldpc-challenge --state all --limit 50` produced [the initial list](audit/pr-list.txt) and [the final list](audit/final/pr-list.txt). A separate `--state open --limit 1000` query captured every open head SHA and the changed code blobs at those heads. The [snapshot check](receipts/snapshots.log) bound all downloaded code bytes to the Git blob IDs in the PR file lists and checked board membership against the Git trees. The audit treated all claimed distances as attainable and did not execute code from pending branches. See [initial board](audit/board.csv), [pinned comparison](audit/comparison.json), [current comparison](audit/final/comparison.json), [pending claims](audit/final/pending.csv) and [comparison program](audit/comparison.py).
- [Foundation-0/math0#448](https://github.com/Foundation-0/math0/pull/448) covers CSS holonomy and universal scheduling obstructions. Its seven-slot bound applies to universal two-block (3,3) label schedules. This six-slot incidence construction uses a specific cyclic graph, three data edge orbits and separate X and Z stars or cycles. The exact overlap parity was checked on the actual lifted incidences.
- The expedition review included the weight-six girth-six study in `studies/qldpc-weight6-frontier-w2`, the [earlier four submissions](../../frontier_v3_qldpc_breakthrough/UNITARY_CHALLENGE_PR_RECEIPT.md), the December 27 local batches and [41 prior account PRs](audit/prior.json). The snapshot had 40 merged and [#18511]({url}/pull/18511) open. That entry is `[[990,110,22]]`. The reviewed prior work did not contain these six submissions. The [related complete-graph construction](https://arxiv.org/abs/quant-ph/0602063) is credited in the 21-site weight-six note. Here vertex links split into two triangles, so the construction makes no surface embedding claim.

### Open-PR inventory
""")
table(
    ["Snapshot time", "Open PRs", "Code documents", "PR numbers"],
    [
        [
            f"[{when(g)}]({g}/open.json)",
            len(load(g + "/open.json")),
            len(read(g + "/pending.csv").splitlines()) - 1,
            names(g),
        ]
        for g in ("audit", "audit/refresh", "audit/mid", "audit/late", snap)
    ],
)
prset = load(snap + "/open.json")
pending = list(csv.DictReader(Path(snap + "/pending.csv").read_text().splitlines()))
table(
    ["PR", "Audited head", "Changed code entries · w · data layers · cycles · kd²/n"],
    [
        [
            f"[#{pr['number']}]({pr['url']})",
            f"`{pr['headRefOid'][:12]}`",
            "<br>".join(
                f"{a['slug']} ({a['type']}) · {a['w']} · {a['layers'] or '—'} · {a['cycles'] or '—'} · {eff(a)}"
                for a in pending
                if a["source"] == "pr-" + str(pr["number"])
            )
            or "No added or modified code document",
        ]
        for pr in sorted(prset, key=lambda a: a["number"])
    ],
)

para("""
## Construction and search coverage

**Weight five at distance five.** I started from the credited [77-site parent](upstream_qldpc_challenge/codes/77-14-5.json) by @enk100 and Eliya Nachmani. It descends from `codes/80-18-5.json`. The [repair search](weight5/promotions.py) tried 77 sites on both CSS sides. Fourteen screens retained 13 logicals and 128 retained 12, before deduplication. Those internal search hits are not additional submissions. The chosen child punctures X at original site 25, removes Z rows 10, 27 and 31, and promotes three weight-five Z logicals. The uncorrected child has 23 short X supports. The three checks eliminate 9, 7 and 7 of them. No pair sufficed. The largest combined column weight is five. The [note](pr_staging/notes/76-13-5.md) gives the rows and the [flag order](flag_order.py) supplies five X and five Z data slots bracketed by two flag slots.

**Distance three at weight six.** Label the edges of `K₇` in lexicographic order. The X rows are its seven stars, and the Z rows are the translates modulo seven of the cycle `1,3,2,6,4,5,1`. Among 120 orders fixed at 1, six satisfy the translate-intersection constraint. Removing reversal gives three base cycles. The [schedule sweep](weight6/sweep.txt) covers 1,555,200 pairs of translated orders. Twelve survive the timed hook screen. Distinct nonzero columns exclude weights one and two. The exact proof includes every fault in the two staged experiments. The [note](pr_staging/notes/21-9-3-b.md) gives the final order and edge partition. With one ancilla per row, weight six forces at least six slots. There are 84 Tanner edges on 35 vertices, above the bipartite planar limit of 66. The two 42-edge routing graphs and six-slot schedule meet both lower bounds in this model.

**Two smaller weight-five codes.** The [18-site](pr_staging/notes/18-6-3.md) and [21-site](pr_staging/notes/21-7-3.md) designs use stars of a cycle square augmented by a hub. The opposite checks are pentagons chosen by a cover search from 108 and 133 options. A SAT search enforces slot matching, parity and additional hook exclusions. The five-slot failures were under those extra exclusions. They do not prove that six is the minimum for these two codes.

**Straight-line planar designs.** The [9-site](pr_staging/notes/9-5-2-b.md) and [13-site](pr_staging/notes/13-9-2.md) codes use four checks through a common site and odd peripheral groups. The [schedule counts](single/counts.txt) and [construction program](single/build.py) are available locally. Both fixed drawings admit straight segments without crossings. For a connected CSS code of distance at least two every site occurs on both sides, since otherwise a single Pauli is logical or a single-site stabilizer splits off. Each side needs at least two basis rows to cover more than one row’s weight in sites. Thus `k ≤ n−4` here and both designs attain that bound.

### Additional algebraic screens

| Screen | Range | Trials | Outcome |
|---|---|---:|---|
| [Two-block weight five](search/group_sweep.csv) | 94 abelian product presentations through group order 38, support split 2+3 | 746,081 | 61,742 with positive k. Each of the 3,016 with k ≥ 12 has a checked orbit logical of weight ≤ 4. |
| [Quasicyclic lifted products](search/lifted.csv) | Dense monomial matrices with 3 columns and 1, 2 or 3 rows, binomial partner, lifts 2–19, 2–15 or 2–8 respectively | 36,284 | All 227 with k ≥ 12 have a checked logical of weight ≤ 4. |
| [Two-block weight six](search/weight_six.csv) | Abelian products through order 16, splits 2+4 and 3+3 | 121,104 | At n ≤ 21 the 6,486 trials contain 6,306 connected cases. Testing both sides through weight two leaves maximum k = 6 among connected cases with d ≥ 3. |

These are normalized presentations, with independent block translations, including isomorphic repeats. A singleton block is invertible. At length 76 the cyclic and `2 × 19` presentations are isomorphic. Each of the two runs had 24,642 normalized supports and no positive dimension. The [first C++ screen](search/group_sweep.cpp), [lifted-product screen](search/lifted.py) and [second C++ screen](search/weight_six.cpp) are bounded searches. A short logical suffices to discard a case. The complete proofs below apply to the six staged codes.

## Exact proofs and adversarial tests

The [independent program](verify_door31_qldpc.py) imports no constructor or challenge module. It encodes the rows as integers and performs its own binary elimination. It tests every X/Z inner product, computes both ranks and `k = n−rank(HX)−rank(HZ)`, and checks every row and column weight against [the exported incidence and schedule data](routing/). For a Pauli of one type, it XORs the opposite syndrome columns. A zero syndrome is logical exactly when reduction against the same-type check span leaves a nonzero remainder. All nonempty supports below the claimed distance are exhausted separately in each basis. The displayed zero-based witnesses are the ones in the staged JSON. Other minimum supports appear in the notes.
""")


def hist(values):
    return ", ".join(f"{wt}×{ct}" for wt, ct in sorted(Counter(values).items()))


table(
    [
        "Code",
        "Ranks X/Z",
        "Rows, weight × count",
        "Columns X",
        "Columns Z",
        "Max joint",
        "Lighter per side",
        "X logical",
        "Z logical",
    ],
    [
        [
            s,
            display(t["rank"]),
            hist(t["row_weights"]),
            hist(t["columns"][0]),
            hist(t["columns"][1]),
            t["max_total_column"],
            f"{t['X']['lighter_supports_checked']:,}",
            display(t["X"]["witness"]),
            display(t["Z"]["witness"]),
        ]
        for s in order
        for t in [r4[s]]
    ],
)
para("""
The official certificate ladder tested the bounds 1 through `d−1` on each side. The XOR solver agreed with the pure CNF refutations. The challenge replay regenerated both final bounds for each code. A separate [DRAT replay](receipts/drat.log) checked all 24 stored refutations against the hashed CNFs, including the intermediate rungs. Proof files live in `receipts/<slug>/proof/`. Exact lower bounds do not depend on the randomized searches.

### Planarity, CNOT propagation and physical faults

For every check overlap, the verifier counts shared data sites with the X CNOT earlier than the Z CNOT. An odd count transfers the X ancilla into the Z ancilla in the binary CNOT map. CSS commutation gives even overlap, so the reverse count has the same parity. Every count is even. The [offline table](schedules.html) lets the reader select any slot or data site. The [browser test](receipts/view.log) compared all 696 displayed CNOTs to the six routing records. Each slot uses each wire at most once and the incidence multisets agree exactly. A separate pass compares the wire order, flag operations, noise probabilities, idle noise, measurements, detectors, closure and observable basis against each supplied Stim file.

NetworkX checks each planar graph and its embedding. For all four two-plane codes the full simple Tanner graph exceeds `2V−4`. The [rotation systems](rotations/) give a second certificate. The [standard-library checker](audit/embedding.py) follows every directed edge around its face and requires `V−E+F = 2` on every nonempty connected component. [All ten planes pass](receipts/rotation.log). For the two single-plane cases the independent verifier also checks all straight segments and every vertex using rational coordinates. For the other four the planar certificate allows routed curves. It gives neither straight-line routing at the submitted coordinates nor a fabrication design. The 76-site partition counts 154 data incidences per plane and 63 extra degree-one flag wires in plane zero.

For the two memory experiments the independent proof propagates each physical Pauli fault backwards to its binary detector and observable signature by tracking the effects of X and Z at every point. It includes all 15 nonidentity two-qubit choices at every depolarizing gate. The resulting nonzero signature set must equal the unsplit Stim detector error model. The upper witnesses are checked with the full detector record and must use distinct physical locations.

For distance two it suffices to exclude single faults. For distance three, include the empty fault and all singles. A logical of weight at most two would give equal detector signatures but different logical labels. For distance five, also include all pairs. Any logical of weight at most four splits into two halves of size at most two and would produce the same forbidden collision. Repeated identical signatures cancel. Allowing combinations at incompatible locations only enlarges the search. On the flagged code, a linear XOR over time reduces the detector record to the protected checks and flags and retains every logical bit. A full zero syndrome always maps to zero. Absence of a collision in this relaxed search proves absence in the full model. [A second program](audit/replay_witnesses.py) inserted the reported faults into noiseless circuits. [All 12 replays](receipts/witness-replay.log) gave zero detectors and nonzero logical flips for 16 shots each. This replay is a consistency check on the witnesses.
""")
table(
    [
        "Code",
        "Basis",
        "Physical Pauli choices",
        "DEM columns",
        "Distinct after reduction",
        "Pairs",
        "DEM witness indices",
    ],
    [
        [
            s,
            side,
            f"{u['physical_paulis']:,}",
            f"{u['mechanisms']:,}",
            u["distinct_signatures_checked"],
            f"{u['pair_tests']:,}",
            display(u["witness"]),
        ]
        for s in order
        for side in "XZ"
        for u in [r4[s][side]["memory"]]
    ],
)
para("""
### Corruptions rejected

On all six inputs the verifier removed one X incidence and caught noncommutation. It transposed two entire conflict-free CNOT slots and caught an odd cross-ancilla transfer. Asking for `d+1` failed on an actual lighter logical before checking the heavier witness. For every two-plane code a single extra incidence on plane zero destroyed abstract planarity.

On each single-plane graph, every individual missing check-to-data edge still admits some abstract planar redrawing. A single added edge does cross the actual fixed drawing and also fails the incidence check. The separate abstract negative test starts with the corresponding extended graph after confirming it is planar, then adds one more incidence. This distinction is necessary to avoid claiming that a geometric crossing proves abstract nonplanarity. All slot and wire numbers are zero-based. The flag boundary is excluded from the numbering of data slots.
""")


def badrow(s):
    a = r4[s]["rejected"]
    if "nonplanar_addition" in a:
        crossing = "—"
        extension = "add " + str(a["nonplanar_addition"][1:3])
    else:
        crossing = str(a["crossing_edge"][0])
        e = a["nonplanar_fixture"]
        extension = f"preload {e['initial_extra']}, add {e['added']}"
    return [
        s,
        "rejected",
        display(a["swap_slots"][:2]),
        "rejected",
        crossing,
        extension,
    ]


table(
    [
        "Code",
        "X flip",
        "Rejected swap",
        "d+1",
        "Fixed crossing",
        "Rejected nonplanar edge [row, site]",
    ],
    map(badrow, order),
)

para("""
## Official verification and reproducibility

All verification used `CUDA_VISIBLE_DEVICES=""`. The official stack used the frozen challenge environment with Python 3.13.18, Stim 1.16.0 and the fast GF(2) extension. [Setup](setup_proofs.sh) pins Kissat `8af8e56f174b778aef3aa45af9f739b2a5f492c2` and drat-trim `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. The local C build enabled the system feature declarations required by drat-trim. No verifier source was edited in the challenge snapshot. The official CLI emitted code schema version `0.2` for all six CSS entries. The sparse checks are zero-based arrays in `checks.X` and `checks.Z`. The validated circuit and locality blocks travel in the same JSON. The separate code certificates use `verification.level = proof_log`.

**Scope.** Each candidate was processed separately. Each CLI draft has `ok=true`, `exit_code=0` and an advancing point without ties. The 76-site packaging search used a 20-second per-basis circuit budget to obtain witnesses. Its final trusted gate used the full default budgets. The trusted base validated each isolated local commit. The [receipt checker](audit/receipts.py) binds each code digest, local commit and validator digest to the pin. [Batch deduplication](receipts/dedup.log) found six distinct points. The trusted receipts explicitly leave literature novelty unverified.

The [baseline pass](receipts/verify-pin.log) checked 12,086/12,086 inputs, the board plus three fixtures. The broad structural pass for **each** single-code addition passed 12,087/12,087. The official PR-mode pass used `--board-base`, `--circuit-base` and `--ler-base` and checked the changed documents and fixtures. These are the repository’s incremental checks. Unchanged circuits and existing measured logical-error-rate claims can reuse their base verdict. None of the new entries claims an LER. The scheduled sweeps of unrelated published codes, hosted CI and review are outside these local results.

The [check launcher](checks.sh) and the individual `.cmd` files record the invocations. They cover sparse code and circuit verification, MILP, SAT, proof replay, validator integrity, attribution, added files, orphans, tree consistency, size, certificate consistency, prose, canonical formatting, scope, family tagging, frontier and earlier PR duplicates. For the last two read-only GitHub checks a high ordering number `2147483647` made every live PR earlier than the local patch. It is not a filed PR. Each preflight passed eight family tests and reported 19 passed and three skipped on its board selection. The skipped tests remain visible in the transcripts.
""")
table(
    [
        "Code",
        "Code tests",
        "Circuit tests",
        "MILP",
        "SAT replay",
        "All entries",
        "PR mode",
        "Trusted receipt",
        "Seed",
        "Fast trials",
    ],
    [
        [
            s,
            f"[{v['checks']['verify']}](receipts/{s}/verify.log)",
            f"[{v['checks']['circuit']}](receipts/{s}/circuit.log)",
            f"[exact](receipts/{s}/milp.log)",
            f"[2/2](receipts/{s}/replay.log)",
            f"[12,087](receipts/{s}/{v['full']}.log)",
            f"[pass](receipts/{s}/trusted_board.log)",
            f"[eligible]({v['receipt']})",
            v["seed"],
            f"{v['trials']:,}",
        ]
        for s in order
        for v in [evidence[s]]
    ],
)
parts = [
    "suite0",
    "suite1-clean",
    "suite2",
    "suite3",
    "history-retest",
    "transversal-retest",
    "io-retest",
]
summaries = [
    read("receipts/" + name + ".log").splitlines()[-1].strip("= ") for name in parts
]
para("""
### Repository self-tests and reruns

The complete upstream `run_tests.py` suite was split across four file shards on the pin, with no slow-test exclusion. The PR-specific tests and verifier commands above were run on each of the six individual trees. The repository self-tests were run on the common pin. Seven failing tests across the four shards were investigated and rerun. Four history tests needed blobs missing from the shallow clone. A separate full-history test checkout supplied those blobs. One full-board schema scan lost the temporary `zz-fold-probe.json` file when another shard removed it. It passed alone in the clean trusted tree. The second shard was restarted in an isolated checkout after the concurrent temporary board changes and an unexpectedly slow cache refresh. Two tests in that shard hit a temporary filesystem quota. I reran both with a workspace temporary directory. All seven passed on rerun. Across the four shards that gives 4,068 passed after reruns and 61 reported skips, counting each passed test once. The upstream skips and warnings are retained.
""")
table(
    ["Test log", "Raw summary"],
    [[f"[{name}](receipts/{name}.log)", line] for name, line in zip(parts, summaries)],
)
para("""
Earlier setup and interrupted runs are kept separately. Four preparation wrappers ended with shell errors after the CLI had already emitted successful JSON. The JSON fields, final independent checks and trusted gate receipts are the evidence for those submissions. The corrected launcher is [prepare.sh](prepare.sh). The early 76-site packaging attempt was restarted with the shorter witness search described above. The first four in-tree gate runs saw their own additions as duplicates and returned a maintainer-review routing label. Their subsequent trusted-base runs used a separate unmodified checkout, compared only to prior entries and produced the eligibility receipts linked above. For the 21-site weight-five code and the 76-site code the trusted checkout was used on the first run. An extra 13-site run began rechecking unrelated legacy circuits when the base alias was absent. It was stopped after the correct base-aware run passed. The [archived attempts](receipts/initial/) do not contribute passing results.

### Full outputs

The [full transcript](OFFICIAL_VERIFIER_OUTPUT.txt) concatenates the official logs and JSON reports, the board scans, the repository test logs with the reruns and the independent receipts. It is an appendix to this report. The original files remain under [receipts](receipts/) with per-check return codes, commands, retained CNFs and DRAT logs. The working logs can contain local paths and CLI instructions. They are excluded from every patch and the review ZIP.
""")
for s in order:
    v = evidence[s]
    path = f"receipts/{s}/{v['gate']}.log"
    para(
        f"<details><summary>{s} · full trusted gate output</summary>\n\n```text\n{read(path)}\n```\n\n</details>"
    )
para("""
### Independent R4 receipt

[Source](verify_door31_qldpc.py) · [AST and hash](receipts/independent-source.txt) · [launcher](independent.sh) · [mode comparison](receipts/r4.log)
""")
table(
    ["Invocation", "Exit", "Result"],
    [
        [
            f"[`{read('receipts/' + name + '.cmd')}`](receipts/{name}.log)",
            read("receipts/" + name + ".rc"),
            read("receipts/" + name + ".log").splitlines()[-1],
        ]
        for name in ["isolated", "optimized", "warnings"]
    ],
)
para(f"""
The three runs produced identical result rows, including physical witnesses and the rejected mutations. The independent verifier has zero bare assertions. Its SHA-256 is `{digest("verify_door31_qldpc.py")}`. The untouched upstream sources and tests remain as published.

<details><summary>Full independent run with warnings promoted to errors</summary>

```text
{read("receipts/warnings.log")}
```

</details>

## Local handoff

There are six separate five-file changes. In each patch, the challenge tree contains one code, one certificate, one note and two memory circuits. The aggregate staging tree is for review. **Use one patch per PR.** Draft text, machine-readable routing, rotation witnesses, raw proofs and local logs stay outside the submitted tree. The human account is `@ahrazzle`, taken from the authenticated GitHub profile. The model and harness attribution is `GPT-6` and `Codex`. The family tag is `other`. All changes remain local for inspection.

The [package check](receipts/package-final.log) compares every file to its committed blob and verifies both patch applications, package scope and byte-identical ZIP extraction. The ZIP contains the staging tree, patches, titles, bodies and a package manifest. Its SHA-256 is `{digest("submission_pack.zip")}`. [SUBMISSION_SHA256SUMS](SUBMISSION_SHA256SUMS) covers all 48 individual payload, draft and patch files. The [full manifest](SHA256SUMS) also covers the report, proof data, search sources, snapshots and receipts.
""")
table(
    ["Patch", "Body", "Note", "Certificate", "Code JSON SHA-256"],
    [
        [
            f"[{s}](patches/{s}.patch)",
            f"[draft](drafts/{s}.md)",
            f"[note](pr_staging/notes/{s}.md)",
            f"[proof](pr_staging/certs/{s}.json)",
            f"`{evidence[s]['sha256']}`",
        ]
        for s in order
    ],
)
para("""
### Recheck in this workspace

Run the hash checks before regenerating any receipts. The independent verification needs the two installed packages Stim 1.16.0 and NetworkX 3.6.1. The rotation-system check uses only the Python standard library. The proof replay uses the pinned executables under `.bin/`.

```bash
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c SUBMISSION_SHA256SUMS
sha256sum --quiet -c audit/pinned-files.sha256
bash independent.sh
python -I -S -B -W error audit/embedding.py
official/.venv/bin/python -I -B -W error audit/replay_witnesses.py
official/.venv/bin/python -I -B -W error audit/replay_drat.py
python -I -B audit/receipts.py
```

The official gate is stochastic and wall-clock bounded. Its original seeds, trial counts and exact output are preserved. Exact code and circuit lower bounds above are deterministic. Every record comparison is dated to the retained board and PR snapshots.
""")
out = Path("DOOR31_QLDPC_CHALLENGE_RECORDS_REPORT.md")
out.write_text("\n".join(report))
print(out, len(out.read_bytes()), "bytes")
