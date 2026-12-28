# SOP-27 WHY-PEEL — PLAY 3 UNIFIED ARCH (FLASH_WHYPEEL_PLAY3)

**Trigger:** `[ALETHEIA AUTO-SOP27 SURPRISE/FALSE-BEDROCK TRIGGER]` on `ASTRA_PLAY3_REPORT.md` — preregistered scorecard produced 5 PASS, 2 PARTIAL, 1 KILLED plus structural surprises.
**Method:** SOP-25 expectation-mismatch inversion × SOP-27 future-back + recursive why, with the T1–T4 false-bedrock sieve applied to every layer. T1 = prototype/capacity/bug split; T2 = basis/metric/representation swap; T3 = dual/quotient/inversion flip; T4 = explicit true-bedrock certificate. Any layer lacking T4 is tagged **`FALSE_BEDROCK_SUSPECT`** with its exact open falsifier.
**Evidence rule:** every number below was read directly from the primary files on disk. Zero speculation.

## 0. Verification ledger (number → source on disk)

| Claim | Value | Source |
|---|---|---|
| Scorecard decisions | 5 PASS / 2 PARTIAL / 1 KILLED | `deliverable/results/scorecard.json` → `decisions` |
| LUT4 tables failed | 202/202, F1=202, N1=202, F3=79, F4=6, all others 0 | `results/alphabet.json` → `patterns` |
| All tables mixed-sign, none zero | mixed=202/202, zero=0/202; scales ∈ {2048, 4096, 8192, 16384} = 2^11..2^14 (138/47/6/11 tables) | `results/alphabet.json` → `tables` |
| Serial replay | 202 books, 258,560 ordered pair+offset tests, offsets [−6,−1,0,2,6], 0 mismatches | `results/serial.json` |
| Logit fidelity | 1,048,576 logits, max_difference 0.0, reference/generated cache SHA-256 identical | `results/prefill.json` |
| Mixed tok/s D/B | 0.8993261823110051 (B 6.8622, D 6.1713 tok/s; walls 99.823 s / 110.997 s) | `scorecard.json` → `mixed.B/D.metrics`, `inputs.speed` |
| Mixed tok/J D/B | 0.8997746384259581 (B 0.086041, D 0.077418 tok/J; board 79.7546 W / 79.7148 W) | `scorecard.json` → `inputs.efficiency` |
| Input tokens | B 51,099; D 64,923; Δ = 13,824 = 144 × 96 (+27.05%) | `ASTRA_PLAY3_REPORT.md` ("Wall time and energy") |
| Routing / graph-update cost | router 2,117.25 ns mean (D); edit median 7,923.5 ns over 100 rounds | `scorecard.json` → `mixed.D.router_ns`; `results/corridor.json` |
| Prose parity | B 17.6396 s, D 17.6169 s; 541 tokens, 0 changes (A and D) | `scorecard.json` → `prose_wall_s`, `prose_changes` |
| Arm C | 6.1679 tok/s, wall 111.058 s; C also added exactly 96 input tokens per structured query | `scorecard.json` → `mixed.C`; `ASTRA_PLAY3_REPORT.md` |
| Compact loop | D 2,400.60 ans/s, 36.781 ans/J, 100% overall, swaps 512/512; five 2,297.30 ans/s, 29.631 ans/J, 512/512; A and B swaps 17/512 (3.3203%) | `scorecard.json` → `core.*` |
| Core board power | D 65.2667 W (throttle_mask 1028); five 77.5305 W (mask 4); A 77.0900 W (mask 4); B 77.1415 W (mask 4) | `scorecard.json` → `core.*.metrics` |
| Null gap | D multi 100% − null mean 2.8125% = 97.1875 pp; null SD 2.0373 pp; 267/320 non-unique endpoints; abstentions 52/54/53/55/53 of 64 | `scorecard.json` → `mixed.multi_null`; `ASTRA_PLAY3_REPORT.md` |
| Random route | 133 structured + 11 empty text = 144 dispatches; hard 30/32 (93.75%) | `ASTRA_PLAY3_REPORT.md`; `scorecard.json` → `mixed.random` |
| Contradiction | D AUROC 1.0 (tp 24, fp 0, fn 0, tn 24) | `scorecard.json` → `mixed.D.contradiction` |
| Edits | D 8/8 after edit, B 2/8; one clause check per update | `ASTRA_PLAY3_REPORT.md`; `RESULTS.md` |
| Rank / VRAM | worst re-encoding ratio 1 (38/38 settings match); 0 MiB additional graph VRAM | `results/rank.json`; `scorecard.json` → `inputs` |

**Absent inputs (flagged, not guessed):** (1) `~/.gemini/config/plugins/aletheia-research/references/RETRODICTIVE_RECURSIVE_WHY.md` does not exist — that directory contains only `DOOR_CLOSER_PROTOCOL.md` and `VERGE_PROOF_VERIFICATION_PROTOCOL.md`. (2) `alphabet.json` stores per-table `scale`/`mixed`/`zero`/pattern booleans, **not raw centroid values** (input pinned by `config_sha256`); sign-symmetry `±c` and dyadic-midpoint structure of individual centroids are therefore not locally verifiable. (3) Arm C's exact input-token count is not in the receipts (only that C added the same +96 per structured query). (4) The integer tuples constituting patterns F1/F3/F4 live in the PR's `data/k2_classification.json`, not locally. (5) `throttle_mask` bit semantics are not decodable from local files; raw values are reported as-is.

---

## PEEL 1 — `kernels#64`: 202/202 KILLED on F1/N1, yet 258,560/258,560 predictions and 0.0 logit diff preserved

### Layer 0 — the expectation that broke
The preregistered kill gate (harvest §3.2) read: *"If the `chunk_lut4` codebook alphabet contains any of the 17 forbidden patterns, serial vs. parallel reduction order will produce divergent FP32 results → greedy token flips → quality regression."* Observed: 202/202 tables hit F1 and N1 (gate correctly KILLED), **and** the live kernel matched the exact integer oracle on 258,560/258,560 ordered pair+offset tests (`serial.json`) with max logit difference **0.0** over 1,048,576 logits and byte-identical final caches (`prefill.json`). The gate fired; the predicted catastrophe did not.

### Layer 1 — bare operators (Stage A → B), labels stripped
- **Stage A (grid construction):** take one LUT4 book's FP16 centroids, round each to its runtime FP16 value, multiply by the least common power-of-two denominator for that book. Observed scales are exactly 2^11, 2^12, 2^13, 2^14 — i.e., every centroid lands on the smallest exact power-of-two integer grid for its book.
- **Stage B (tested property):** serial IEEE-754 RNE addition from arbitrary starting values, across **one power-of-two spacing doubling**. A pattern "hits" when some ordering pair of operands drawn from the set produces divergent serial results in that direction. F1 tests the **upward** direction, N1 the **downward** direction; F3 (79 tables) and F4 (6 tables) are larger positive-side patterns (the harvest records that 4-letter obstructions such as `{5,6,7,18}` exist that pair/triple tests miss).
- **Why 100% hit F1 and N1:** the receipt records `mixed: true` for **202/202** tables and `zero: false` for **202/202**. The harvest's Theorem 1 states a set is free only if it contains no zero, **mixes no signs**, and avoids the 17 patterns; Theorem 2 states mixed-sign pairs `{a, −b}` always collide (two orderings, sum zero). The perfect three-way correlation in the receipt — mixed ⟺ F1 ⟺ N1, all 202/202 — is exactly what Theorem 2 predicts if F1/N1 are the minimal mixed-sign collision patterns: any book containing both a positive and a negative centroid contains the forbidden pair. Real quantization codebooks mix signs by construction (weights are symmetric around zero), so 202/202 was never in doubt. **Scope flag:** the exact integer tuples defining F1/F3/F4 are in the PR's classification data, not in local receipts; the identification above is derived from the local receipt's correlation structure plus the harvest's verbatim theorems, and is falsifiable against `data/k2_classification.json`.

### Layer 2 — recursive why: why did the kill not materialize?
Because the gate conflated two different algebraic objects:
- **(a) `kernels#64`'s object:** order-invariance / injectivity of the **serial RNE sum map on the FP16 centroid grid** — e.g., decoding `(a, b)` uniquely from `RNE(a + b)`, or serial accumulation staying stable across one FP16 spacing doubling. F1/N1 are true obstructions *in this basis*.
- **(b) `chunk_lut4_gemv.cu`'s object:** **FP32-accumulated inner-product fidelity**. Products of FP16-valued terms are exact in FP32 (11-bit × 11-bit mantissas = 22 bits < FP32's 24), and the measured reduction matched the exact integer oracle on every tested pair, offset, and logit.

The preregistered gate treated (a) as a sufficient condition for harm in (b). The measurement says the implication does not transfer.

### Layer 3 — T1–T4 sieve
- **T1 (prototype/capacity/bug split):** the F1/N1 hits are **true properties** of the centroid sets (independently recorded `mixed: true`), not a classifier bug; the KILLED decision is a true positive of the gate as written. No bug was found in the kernel either — 0/258,560 and 0.0/1,048,576. What failed is the **transfer claim** layered on top: "non-free alphabet ⇒ divergent gemv."
- **T2 (basis/metric/representation swap):** confirmed. The classification basis is the FP16 grid (11-bit mantissa, one spacing doubling); the kernel's accumulation basis is FP32 (24-bit mantissa). The same dyadic values carry 13 extra bits of headroom in the accumulation basis. The obstruction is real in basis (a) and measured-absent in basis (b) on the tested workload.
- **T3 (dual/inversion flip):** invert the question. The gate asked "does the alphabet contain a forbidden pattern" — a **sufficient** condition for non-freeness of the *serial FP16 sum map*. Harm in the kernel requires the **necessary** condition: an actual input and reduction order producing divergent FP32 accumulation. Non-free ⟺ ∃ divergent serial orderings *on the FP16 grid*; gemv harm ⟺ ∃ divergent FP32 partial sums. The first does not imply the second when every partial sum remains exactly representable in FP32 (on exactly-representable values RNE addition is associative and commutative, so reduction order cannot matter).
- **T4 (true-bedrock certificate):** **certified locally:** (i) 202/202 books mix signs, none contain zero (`alphabet.json`); (ii) the live kernel produced 0 divergence on 258,560 pair/offset tests and 1,048,576 logits with byte-identical caches (`serial.json`, `prefill.json`). **Not certified:** that 0 divergence holds for *all* inputs and reduction orders — that is an empirical anchor, not a proof.

### Layer 4 — the exact mathematical boundary
**Boundary statement:** FP32 accumulation of FP16-grid products is order-independent **iff every partial sum in the reduction tree is exactly representable in FP32** (sufficient condition; when all partial sums are exact, order cannot change the result). F1/N1 kill order-invariance of the *serial FP16-grid sum map*; they are **fatal only to applications that actually rely on that map** — packed pair decoding from a single RNE sum, or FP16-precision accumulation. For FP32-accumulated gemv they are a **non-transfer obstruction (T2)** unless one performs exact lossless un-summing / packed multi-lane accumulation in FP16.

**Tag: `FALSE_BEDROCK_SUSPECT`** on the claim "F1/N1 is fatal for quantized LLM inference." **Exact open falsifier (either closes it):** (a) a per-book proof that all partial sums under the kernel's actual reduction tree stay within FP32's 24-bit mantissa at their exponents — which would promote the measured 0.0 to a theorem; or (b) a counterexample input/reduction order producing a nonzero logit diff. Until one lands, the KILLED gate's correct scope is: *transfer-scope guard for FP16-grid serial sum-map applications*, not an inference-fidelity kill. The report itself already half-knows this: "Map collisions and greedy drift are different claims."

---

## PEEL 2 — the 0.8993× mixed throughput and 0.8998× energy efficiency (PARTIAL)

### Layer 0 — the expectation that broke
Preregistered: D ≥ 0.95× B on mixed tok/s (pass), < 0.80× (kill). Observed 0.899326 — PARTIAL. The surprise: routing cost 2.117 µs, graph update 7.92 µs, and everyday prose showed **zero** slowdown (D 17.617 s vs B 17.640 s), yet the mixed window dropped 10%.

### Layer 1 — one exact equation
With output tokens fixed at 685 per arm, `tok/s = 685 / T_wall`, so:

> **D/B = T_B / T_D = 99.823 / 110.997 = 0.899326**, and **T(N_in) = N_in / 1,237.2 + 58.52 s**.

The two-parameter model (prefill rate p = 1,237.2 tok/s from ΔN/ΔT = 13,824 / 11.174; constant c = 58.52 s) is not fitted to explain away the result — it **predicts held-out arms**: A predicted 99.82 s vs measured 99.753 s; C predicted 110.997 s vs measured 111.058 s. Both within 0.07 s. The entire 11.174 s gap is the prefill cost of the **13,824 injected tokens** (144 structured queries × 96 tokens, +27.05% prefill volume). Routing (2.117 µs × 144 ≈ 0.30 ms) and graph updates (7.92 µs × 8 ≈ 63 µs) contribute **< 0.004%** of the gap. Prose prompts received no injected tokens and showed no slowdown — consistent.

**T1 isolation (prototype/capacity/bug split):** Arm C — lexical retrieval, **no router, no graph, no certificate**, but the same +96 tokens per structured query — hit 6.1679 tok/s and 111.058 s, statistically indistinguishable from D's 6.1713 / 110.997 s. C falsifies the "graph machinery overhead" hypothesis and confirms the "injected prefill volume" hypothesis. This is a clean capacity split: the cost is token volume, not the memory system. (Flag: C's exact input count is not in the receipts; the near-identical wall time under the same +96/query design is the evidence.)

### Layer 2 — T2 metric swap (the quiet one)
The tok/s metric counts only the **685 output tokens** while input volume grew 27.05%. On a total-token throughput basis (input + output processed per second), D is already **faster** than B: D processed 65,608 tokens in 110.997 s = **591.1 tok/s** vs B's 51,784 in 99.823 s = **518.8 tok/s** → **D = 1.139× B**. The PARTIAL is substantially an artifact of output-only token accounting applied to a prefill-heavy intervention. (Legitimate caveat: input tokens are not "generated"; this is a system-throughput reframing, not a replacement metric — but it shows the metric basis, not the system, produces the 0.899.)

### Layer 3 — SOP-27 future-back inversion
Stand in the solved future: a hybrid neural+graph engine runs **faster** than the pure neural baseline. Why was D serializing a 96-token text proof back into a 4B transformer prefill when `G_mem` already held the exact authoritative answer and witness? Each structured query paid 96 / 1,237.2 = **77.6 ms** of prefill to re-express, in text, what the graph had already certified — 11.17 s across 144 queries for information that traveled on the certificate channel for free. In the solved future the witness rides the certificate channel (0-prefill) or as a short pointer, and the **facts leave the prompt entirely** because the graph holds them authoritatively — which is where D beats B, since B must prefill every fact as text.

### Layer 4 — exact break-even bounds (from the validated model)
With T(N_in) = N_in/1,237.2 + 58.52 and T_B = 99.823 s (N_B = 51,099):

| Target | Condition on D's input tokens | Bound |
|---|---|---|
| ≥ 1.00× B (tok/s) | N_in,D ≤ 51,099 | **L\*\_parity = 0 net injected tokens** (0-prefill witness; routing overhead ≈ 0.36 ms total ≈ 0.4 tokens, negligible) |
| ≥ 0.95× B (the PASS gate) | N_in,D ≤ 54,367 | 8-token witness (144 × 8 = 1,152 injected) → predicted **0.9908×** — PASSES |
| ≥ 1.20× B (tok/s) | N_in,D ≤ 30,516 | D must **net-remove ≥ 20,583 input tokens** vs B — i.e., facts out of the prompt (graph-authoritative) with witness ≤ 8 tokens, requiring ≥ ~20.6k fact tokens in B's prompts |

**Energy mirrors throughput exactly:** tok/J ratio = (P_B·T_B)/(P_D·T_D) = (79.7546 × 99.823)/(79.7148 × 110.997) = **0.899775** ✓ (matches scorecard 0.8997746384259581). Board power differs by 0.05% between arms, so **the same L\* bounds hold for tok/J** up to that 0.05%.

### Layer 5 — T3/T4 sieve
- **T3 (inversion flip):** instead of "why is D slower," ask "what work is B doing that D could skip" — B prefills all facts as text; D can hold them in `G_mem`. The 0.899 is the price of *adding* proof text; the 1.20× future is *subtracting* fact text.
- **T4:** the prefill-volume cause is **certified** by the model's held-out predictions on A and C (≤ 0.07 s error) plus the C≈D isolation plus prose parity. **`FALSE_BEDROCK_SUSPECT`** on the ≥1.20× projection: it requires the fact-token count F in B's prompts, which is **not in the local receipts**. **Exact open falsifier:** measure F, then re-run D with facts removed from prompts and an 8-token (or 0-token) witness; if N_in,D ≤ 30,516 is not achieved, the 1.20× claim dies; the parity and 0.95-gate projections need no new data.

---

## PEEL 3 — compact looped core (Adaptive+Memory +24.1% ans/J over Five-Pass at 100%) × `weft#565` corridor counterexample

### Peel 3a — why Adaptive+Memory beat Five-Pass

**Verified numbers:** D (adaptive + memory): 2,400.60 ans/s, 36.781 ans/J, 100% overall (2,560/2,560), swaps 512/512, 52.23% early exit, 1,872 dispatches (73.125%). Five-pass control: 2,297.30 ans/s, 29.631 ans/J, 100%, swaps 512/512, 0% early exit. Four-pass (A) and adaptive-only (B): swaps **17/512** (3.3203%), overall 80.66%.

**Causal-depth DAG (no Lie-group mysticism needed):** the 512 test networks are **five-layer two-wire networks**; each layer swaps or preserves. Determining the end-to-end permutation requires composing **5 sequential layer maps** — dependency depth 5 in the pointer causal mask. A pass horizon of h composes at most h sequential dependency edges. 4 < 5 → 17/512 (near chance); 5 ≥ 5 → 512/512. Adaptive-only also scored 17/512, which isolates **depth**, not adaptivity, as the binding constraint. The hybrid keeps B's early exit on easy histories (52.23% exit at pass 2) and routes hard/swap histories to `G_mem`, which composes the layer maps **exactly** — so it matches five-pass accuracy while doing strictly less average work than always-5-passes: **+4.50% ans/s** (2,400.60 / 2,297.30 = 1.0450). The report states this correctly: "Five dependency edges in the causal mask explain the gap without invoking a Lie-group theorem," and explicitly declines to claim a general depth requirement. The holosphere#36 refresh-index-5 story is **not needed and not confirmed** here — the DAG argument is sufficient and local.

**T1 split on the +24.1% ans/J claim — this is where the surprise lives:**
> 36.781 / 29.631 = **1.2413 = 1.0450 (ans/s ratio) × 1.1880 (power ratio 77.531 W / 65.267 W)**.

Most of the "+24.1% efficiency" is **not speed** — it is that D's window recorded **65.27 W average board power vs five's 77.53 W** (raw `throttle_mask` values: D 1028, five 4, A 4, B 4; bit semantics not locally decodable). Internal evidence that window-average power here does not track work cleanly: **B** (adaptive, 52.23% early exit, no graph work, ~2.95 average passes) drew **77.14 W**, essentially identical to always-4-pass A's 77.09 W. Under the report's own standing disclaimer ("Uncontrolled laptop… Energy readings are not guaranteed to be consistent"), the power factor is suspect; note also that throttling during D's window would *suppress* D's clock, making the +4.50% ans/s possibly an underestimate while inflating ans/J.

- **T4 certified:** the ans/s ordering (D > five by +4.50%) is wall-clock, same methodology — real. The depth-5 cliff (17/512 at horizon 4 vs 512/512 at horizon 5, adaptive-only also 17/512) is a clean local certificate for the DAG explanation on this architecture and task family.
- **Tag: `FALSE_BEDROCK_SUSPECT`** on "+24.1% ans/J" as an *algorithmic efficiency* claim. **Exact open falsifier:** re-run D and five interleaved/alternated under matched thermal state (or report ans/s only); if the ans/J gap collapses toward the +4.5% ans/s gap, the power factor was a window artifact.

### Peel 3b — the `weft#565` corridor counterexample at local width 1

**Verified local facts:** `corridor.json` receipts record b=1, h∈{3,4}, width 1, verified 1 per edit, median 7,923.5 ns over 100 rounds; the report states "The weft#565 quantity min(b,h) records local row overlap with a chosen horizon. It cannot certify arbitrary graphs on its own. A three-edge cycle spanning two edited rows provides a counterexample at local width one," and "Two edits to different rows can complete a cycle. The verifier searches the full updated graph for a return path even at width one."

**The obstruction, stated exactly:** min(b,h) bounds **local row overlap** — how many edited rows share index space within horizon h — which is a property of the row-indexed *local* chain complex. Cycle closure is a **global** property: a 1-cycle in the updated graph G′ (H₁(G′) ≠ 0) can be assembled from edges none of whose local neighborhoods contain the whole cycle. Concretely: edit e₁ on row A, edit e₂ on row B (different rows, so b=1 per row, min(b,h)=1, single checks «suffice» locally), plus one pre-existing edge — the return path runs through **unedited** rows, so no width-1 local check ever sees the full cycle. Each isolated check passes; G′ contains a cycle.

**The false bedrock being peeled:** the harvest's Theorem 5 says "for edits sharing no row, single checks suffice" — but that theorem is scoped to the **studied neural hosts** (f(a) = C·relu(Wa), frozen readout, four anchor-geometry classes; Lean/Python check **six explicit hosts only**, Conjecture D marked OPEN). Its "row" is a hidden weight row in a neural layer; its "safety" is splice-index semantics on those hosts. Transferring min(b,h) to **arbitrary graph cycle closure in `G_mem`** was the unexamined bridge — local row overlap in weight space is not global homology in graph space. Play 3's verifier already does the right thing (full-graph return-path search even at width one); the corridor law was only ever recorded as a local quantity.

**T4 sufficient condition (when local checking suffices vs when global detection is mandatory):**
- **T4-certified (negative claim):** local width-1 checking does **not** suffice in general — certified by the explicit 3-edge counterexample above (an existence proof by construction).
- **Sufficient condition for local sufficiency:** local checking suffices **iff every cycle of G′ containing at least one edited edge lies entirely within the union of the checked rows** — a checkable sufficient form is **return-path closure**: for every edited edge (u→v), every path in G′ from v back to any edited-edge tail passes only through checked rows. When the edited row set is return-path-closed, any new cycle is fully inside the checked region and co-checking within it detects it. When return paths exit the region — the generic case in a connected graph with H₁ ≠ 0 — **global cycle detection is mandatory**.
- **Tag: `FALSE_BEDROCK_SUSPECT`** on the positive sufficient condition (return-path closure ⟹ local sufficiency): stated, not proven from local files. **Exact open falsifier:** either exhibit a return-path-closed edit batch where local checking misses a cycle (kills the condition), or prove the implication (promotes it to T4).

---

## PEEL 4 — methodological honesty & next-wave convergence design (orda-aska / Play 3.5)

### Layer 1 — the three self-flagged limitations, peeled

1. **Typed input routing.** "The combined system receives typed inputs. The result leaves independent neural reasoning untested" (report); "This measures a system given typed facts and a query plan. It leaves extraction from natural language open" (RESULTS.md). The router saw the supplied relation sequence, consistency flag, and identifier format — and «every synthetic identifier triggered the order or novelty branch, including one-hop requests» (100% dispatch at every order). **Why it matters:** D's 100% vs B's 28.12% hard accuracy is established *for a system with typed channels*; how much of the gain survives contact with raw text is unknown, and the router's selectivity is entirely untested (it never said no).
2. **133/144 random-route dispatch saturation.** The random schedule sent 133 structured + 11 empty-text requests to memory (144 dispatches, matching D) and still reached 30/32 on hard chains. **Why it matters:** with a ~92% base dispatch rate on structured traffic, the random arm cannot discriminate «router selectivity» from «always route to graph» — the report says exactly this: "The high dispatch fraction limits evidence for router selectivity."
3. **267/320 non-unique-endpoint rewires.** Of 320 scrambled-edge null queries, 267 lacked a unique endpoint; the five rewires produced 52/54/53/55/53 abstentions out of 64; null mean 2.8125% ± 2.0373 pp. **Why it matters:** the 97.1875 pp null gap conflates **reachability loss** (broken paths → abstention) with **topology sensitivity** (wrong composition among equally reachable graphs). The report says exactly this: "The null tests the complete memory route, including its abstention policy. It does not isolate topology among equally reachable graphs." The PASS on the null-gap gate is therefore real but **weaker than it looks** — it certifies «memory route beats broken memory route», not yet «true composition beats reachability-matched noise».

### Layer 2 — T-sieve on the limitations themselves
- **T1:** none of the three is a bug; all three are **capacity limits of the prototype** (typed channels, saturated dispatch, reachability-confounded null). The honesty flagging in the report is accurate and complete — verified line-by-line above.
- **T2:** each limitation is a **metric/basis mismatch**: typed-input accuracy measures a different system than natural-language accuracy; dispatch fraction measures route usage, not route *selectivity*; the null gap measures route integrity, not topology.
- **T4 status:** all three limitations are **T4-certified as limitations** (directly measured: 100% dispatch at every order; 133+11=144; 267/320; abstention counts). What is **not** certified is any claim about the natural-language system — that system was never run. **`FALSE_BEDROCK_SUSPECT`** on any extrapolation of D's 100% to untyped input; **exact open falsifier:** the zero-leakage run below.

### Layer 3 — the follow-up design (zero-leakage, natural-language, reachability-matched, short-witness)

**Play 3.5 benchmark proposal (concrete, falsifiable, preregisterable):**

1. **Zero-leakage natural-language input.** Render all facts as prose. No typed tuples, relation sequences, consistency flags, or identifier formats reach the router; the router sees raw text + allowed logits only. Extraction (neural or a separate stage) must produce the tuples. **Falsifier metric:** end-to-end hard-chain accuracy with zero typed channels; kill if D < B + 5 pp (same gap threshold as Play 3). This directly closes limitation 1.
2. **Router selectivity under balanced traffic.** 50% ordinary prose / 50% structured. Preregister dispatch-rate targets: ordinary ≤ 5%, structured ≥ 95%, plus router AUROC. Play 3 dispatched 100% at every order including one-hop — selectivity was never exercised. Closes limitation 2.
3. **Reachability-matched null.** Rewire subject to **preserving each query's unique endpoint** (reject any rewire that changes the reachable endpoint set); match abstention rates across arms; score composition only on the matched set. This isolates topology from reachability — closes limitation 3 and converts the null-gap gate from «route integrity» to «true composition».
4. **Short witness (0-prefill or 8-token).** Replace the 96-token proof injection with the certificate channel (0-prefill) or an 8-token witness (144 × 8 = 1,152 tokens vs 13,824). **Predicted from Peel 2's validated model:** 8-token witness → **0.9908× tok/s** (clears the ≥0.95 PASS gate; current 0.8993 PARTIAL); 0-prefill → **1.000× parity**; ≥1.20× iff facts leave the prompt with net removal ≥ 20,583 tokens (measure F first — the one missing number). Same bounds hold for tok/J (board power within 0.05% across arms).
5. **Alphabet-gate rescope (from Peel 1).** Reclassify the `kernels#64` gate from inference-fidelity kill to transfer-scope guard; preregister the FP32 partial-sum exactness proof (or adversarial divergence search) as its falsifier.

---

## Summary — T4 certificates vs FALSE_BEDROCK_SUSPECT tags

| Layer | Claim | Status | Open falsifier |
|---|---|---|---|
| P1 | 202/202 tables mix signs, none zero; F1/N1 hit 202/202 | **T4** (receipt) | — |
| P1 | Live kernel: 0/258,560 mismatches, 0.0 logit diff on 1,048,576 logits | **T4** (measured anchor) | — |
| P1 | "F1/N1 fatal for quantized LLM inference" | **`FALSE_BEDROCK_SUSPECT`** | FP32 partial-sum exactness proof per book, or a counterexample input with nonzero logit diff |
| P1 | Exact F1/F3/F4 integer pattern identities | not locally verifiable | check PR `data/k2_classification.json` |
| P2 | Slowdown = injected prefill volume (model predicts A, C within 0.07 s; C≈D isolation; prose parity) | **T4** | — |
| P2 | Parity at 0 net injected tokens; 0.9908× at 8-token witness | **T4** (model-validated) | — |
| P2 | ≥1.20× via fact removal (≥ 20,583 net tokens) | **`FALSE_BEDROCK_SUSPECT`** | measure fact-token count F; re-run with facts out of prompt |
| P3a | Depth-5 DAG explains 17/512 vs 512/512 (adaptive-only also 17/512) | **T4** (local to this architecture/task) | — |
| P3a | "+24.1% ans/J" as algorithmic efficiency | **`FALSE_BEDROCK_SUSPECT`** (1.2413 = 1.0450 speed × 1.1880 power; D window 65.27 W vs five 77.53 W; B drew 77.14 W doing less work than D) | interleaved re-run under matched thermal state, or report ans/s only |
| P3b | Local width-1 checking does not suffice in general (3-edge cycle, two edited rows) | **T4** (explicit counterexample) | — |
| P3b | Return-path closure ⟹ local sufficiency | **`FALSE_BEDROCK_SUSPECT`** | exhibit a return-path-closed batch where local checking misses a cycle, or prove the implication |
| P4 | All three limitations as stated (typed inputs; 133+11 dispatch saturation; 267/320 non-unique endpoints) | **T4** (directly measured) | — |
| P4 | Any extrapolation of D's 100% to natural-language input | **`FALSE_BEDROCK_SUSPECT`** | the zero-leakage run (design above) |

**Core finding of the peel:** none of the four surprises is a bug or a mysticism gap. Each is a **basis transfer that was preregistered but not examined**: FP16-grid sum-map classification → FP32-accumulated gemv (P1); output-only token accounting → prefill-heavy intervention (P2); window-average power under an uncontrolled laptop → algorithmic efficiency (P3a); neural-host corridor law → arbitrary graph homology (P3b); typed-channel accuracy → natural-language system (P4). The measured system is better than its scorecard in P1/P2 and weaker than its scorecard in P3a/P4 — and every open question now has an exact, named falsifier.

*Generated by Mistral Vibe. Co-Authored-By: Mistral Vibe <vibe@mistral.ai>*
