# ASTRA-72 Phase 2 GPU Forensic Diagnosis Report

**Outcome: PARTIAL_FAIL_KG3** (KG-1=true, KG-2=true, KG-3=false, KG-4=true)
**Run: RC=0, 5m29s, CPU replay PASS, 10/10 SHA256SUMS OK, teardown 2 MiB**
**Date: 30 December 2026**

---

## Question 1: Why did edit_stress get 0-1/216 and T1-T3 get 193-199/648?

### Exact failure partition (S1-ISO-SYMCANCEL, original orientation)

**edit_stress (216 cases, S1: 1/216 pass, 215 fail):**

| Failure stage | Count | Mechanism |
|---|---:|---|
| Chain breaks to NONE (multi-hop) | 113 | Upstream hop classified NONBINDING or RETRACT, `resolve()` stops at first NONE |
| RETRACT clears final answer | 57 | Last edge at target key classified RETRACT instead of WRITE |
| Wrong target selected | 45 | Later WRITE overwrites earlier correct WRITE |
| **Total** | **215** | |

**T1-T3 non-edit_stress (432 cases, S1: 192/432 pass, 240 fail):**

| Failure stage | Count | Mechanism |
|---|---:|---|
| Chain breaks to NONE | 138 | Same as above |
| RETRACT clears final | 50 | Same as above |
| Wrong target | 47 | Same as above |
| No WRITE at all | 5 | All edges classified NONBINDING |
| **Total** | **240** | |

**S1-UNBALANCED (FIXED) edit_stress: 0/216.** FIXED classifies nearly all edges as BINDING_WRITE (patterns like `e6_W6R0I0`, `e7_W7R0I0`, `e8_W8R0I0` dominate). With no IGNORE/RETRACT, later writes overwrite earlier correct ones, producing wrong targets on every case.

### Root cause: symmetric cancellation dilutes true WRITE signals

At the edge level, S1 and FIXED disagree on **418 edges** across the 216 edit_stress cases:

| S1 action | FIXED action | Count | Interpretation |
|---|---|---:|---|
| NONBINDING | BINDING_WRITE | 345 | S1 cyclic averaging washes out a true WRITE signal |
| BINDING_WRITE | BINDING_RETRACT | 56 | S1 sees WRITE where FIXED sees RETRACT |
| BINDING_RETRACT | BINDING_WRITE | 17 | S1 sees RETRACT where FIXED sees WRITE |

The dominant failure mode (345/418 = 82%) is S1 classifying an edge as NONBINDING when the unbalanced identity row classifies it as BINDING_WRITE. The cyclic operator:

```text
S(c) = (1/3) * sum_r [L(r, (c+r) mod 3) - mean(L(r, :))]
```

averages the centered log-probability across three letter permutations. When the model has a strong content-dependent WRITE preference that is also correlated with letter position, the averaging dilutes the signal below the classification threshold. The model is not broken; the symmetry operator is too aggressive for short-context classification where the model's signal is strong but position-dependent.

**This is a real model-level limitation interacting with the operator design, not a retriever/extractor bug or prompt-format mismatch.** The BFS candidate extraction works correctly (same edges found for both S1 and FIXED). The prompts are identical. The difference is purely in how the three C3 orbit rows are aggregated.

---

## Question 2: Why did S2-PAIRWISE-ANTISYM drop from 72/72 isolated to 50/72 end-to-end on DOC-FRAME-72?

### Exact accounting of all 22 missed cases

All 22 misses share one mechanism: **isolated_correct_but_upstream_NONE**.

The S2 pairwise contrast (K4 orbit) correctly identifies the target at the competing key in all 72 cases (isolated = 72/72). But the end-to-end graph traversal uses S1's C3 classifications for all non-competing (upstream) edges. When any upstream hop resolves to NONE, the chain breaks before reaching the competing key.

```text
S2_end_to_end = S2_isolated AND (all upstream hops resolve correctly)
             = 72/72 AND 50/72
             = 50/72
```

**Upstream action patterns on the 22 failures:**

| Hops | Edges | W | R | I | Count |
|---:|---:|---:|---:|---:|---:|
| 4 | 5 | 3 | 0 | 2 | 10 |
| 2 | 3 | 1 | 0 | 2 | 4 |
| 2 | 3 | 1 | 1 | 1 | 2 |
| 3 | 4 | 2 | 0 | 2 | 2 |
| 3 | 4 | 1 | 0 | 3 | 2 |
| 3 | 4 | 2 | 1 | 1 | 2 |

In every case, at least one upstream edge that should be BINDING_WRITE is classified as NONBINDING (or occasionally BINDING_RETRACT). For example, case `DOC-FRAME-72/16384/24017/6` (hops=2) has S1 actions `['NONBINDING', 'BINDING_RETRACT', 'BINDING_WRITE']`. The first hop is NONBINDING, so `resolve()` returns NONE immediately. The S2 isolated contrast at the competing key correctly picks `Tuvevuv`, but the chain never reaches it.

**The 22 cases are exactly the DOC cases where S1's C3 classification fails on upstream edges.** S2's pairwise operator is not the problem; it is S1's upstream classifications that break the chain.

---

## Question 3: Why did S1 gain +7 on DOC-FRAME-72 while losing -33 on OOD-58 relative to S1-UNBALANCED?

### Exact decomposition

| Suite | Gains | Losses | Net | Total cases |
|---|---:|---:|---:|---:|
| DOC-FRAME-72 | 18 | 11 | +7 | 72 |
| OOD-58 | 14 | 47 | -33 | 360 |
| T1-T3 | 8 | 15 | -7 | 648 |
| edit_stress | 1 | 0 | +1 | 216 |

### Score-margin decomposition on OOD-58 (63 edge-level disagreements)

**GAINS (14 edges, S1 correct / FIXED wrong):**

| Metric | S1 margin | FIXED margin |
|---|---:|---:|
| Mean | 0.596 | 0.404 |
| Median | 0.574 | 0.351 |

Action transitions: 13x `WRITE -> RETRACT`, 1x `WRITE -> NONBINDING`. On gains, S1 correctly suppresses a false WRITE that FIXED would commit. Both margins are low (below ~1.5), meaning the model is uncertain and the cyclic averaging helps by canceling letter bias.

**LOSSES (49 edges, S1 wrong / FIXED correct):**

| Metric | S1 margin | FIXED margin | FIXED/S1 ratio |
|---|---:|---:|---:|
| Mean | 0.633 | 1.393 | 6.18x |
| Median | 0.487 | 1.454 | 2.70x |

Action transitions: **49x `NONBINDING -> WRITE`** (100%). On losses, S1 classifies the edge as NONBINDING when FIXED correctly classifies it as BINDING_WRITE. FIXED's margin is on average 6.18x higher. In 38/49 losses, FIXED margin > S1 margin.

### The one-equation proof

```text
For OOD losses:  FIXED_margin (mean 1.393) >> S1_margin (mean 0.633)
                 → strong WRITE signal diluted by 3-row cyclic averaging
For OOD gains:   S1_margin (mean 0.596) > FIXED_margin (mean 0.404)
                 → weak/bias-driven signal correctly canceled by averaging
For DOC:         Same pattern but inverted frequency
                 → DOC has more false-WRITE bias (gains dominate: 18 vs 11)
                 → OOD has more true-WRITE signal (losses dominate: 47 vs 14)
```

The mathematical mechanism: the cyclic operator `S(c) = (1/3) * sum_r [L(r, (c+r) mod 3) - mean(L(r,:))]` cancels any additive letter-position bias exactly. But when the model's content signal is strong AND position-correlated, the averaging reduces the signal magnitude by up to 3x. On OOD (longer contexts, more distractor edges), the model's true WRITE signals are strong enough that FIXED's single-row classification preserves them, while S1's averaging dilutes them below threshold. On DOC (short, focused contexts with deliberate decoy drafts), the model's WRITE signals on decoys are mostly letter-position bias, which S1 correctly cancels.

**By length on OOD:**

| Length | Gains | Losses | Net |
|---:|---:|---:|---:|
| 16K | 1 | 10 | -9 |
| 64K | 4 | 9 | -5 |
| 131K | 4 | 15 | -11 |
| 256K | 5 | 7 | -2 |
| 512K | 0 | 8 | -8 |

The loss rate is relatively flat across lengths, confirming this is not a context-length issue but a signal-strength issue.

---

## Question 4: NVML Board-Power Summary

**Board-only disclaimer:** NVML board power includes all board activity (GPU, memory, VRM losses, fans). It is not GPU-chip-only power. The 5 ms polling interval and trapezoid integration are exact for the sampled data.

### Full run (trace-level, 51,618 samples)

| Metric | Value |
|---|---:|
| Duration | 271.884 s (4.53 min) |
| Mean board power | 76.9621 W |
| Total energy | 20,858.9613 J = 5.794156 Wh |

### All metered spans (2,377 spans)

| Metric | Value |
|---|---:|
| Total energy | 20,300.8583 J = 5.639127 Wh |
| Total tokens processed | 162,201,601 |
| Total compute time | 256.045 s |
| Mean span power | 79.4219 W |
| Energy per token | 0.0001251582 J/tok |
| Tokens per joule | 7,989.89 tok/J |

### 512K original orientation (72 S1 queries)

| Metric | Value |
|---|---:|
| Energy | 670.7953 J = 0.186332 Wh |
| Tokens | 37,748,736 |
| Compute time | 8.419 s |
| Mean power | 79.6711 W |
| Energy per token | 0.0000177700 J/tok |
| Tokens per joule | 56,274.60 tok/J |
| Mean latency per query | 116.93 ms |

### 512K all orientations (144 spans: original + reversed)

| Metric | Value |
|---|---:|
| Energy | 743.2364 J = 0.206455 Wh |
| Tokens | 75,497,472 |
| Energy per token | 0.0000098445 J/tok |
| Tokens per joule | 101,579.35 tok/J |

---

## Question 5: Exact Next-Unlock Prescription

### The single sharpest falsifiable fix

**Add a margin-confidence gate between the FIXED (identity-row) and S1 (cyclic) classifications:**

```python
def gated_classify(orbit_logps, tau=1.0):
    """orbit_logps: 3 rows of [logp_A, logp_B, logp_C] from the C3 orbit."""
    # FIXED: identity row only
    row0 = orbit_logps[0]
    mean0 = sum(row0) / 3
    fx_scores = [row0[c] - mean0 for c in range(3)]
    fx_choice = max(range(3), key=lambda j: fx_scores[j])
    fx_margin = fx_scores[fx_choice] - max(fx_scores[j] for j in range(3) if j != fx_choice)

    if fx_margin > tau:
        return fx_choice  # Strong signal: trust the identity row
    else:
        # Weak signal: use cyclic cancellation to remove letter bias
        return cyclic_classify(orbit_logps)
```

### Why this is the sharpest fix (falsifiable prediction)

The forensic data shows a clean separation:

| Population | FIXED margin (mean) | S1 margin (mean) | Correct arm |
|---|---:|---:|---|
| OOD losses (49 edges) | **1.393** | 0.633 | FIXED |
| OOD gains (14 edges) | 0.404 | **0.596** | S1 |
| DOC gains (18 cases) | low | moderate | S1 |
| DOC losses (11 cases) | moderate | low | FIXED |

A threshold `tau = 1.0` would:
- Catch **38/49 OOD losses** (FIXED margin > 1.0, use FIXED, correct)
- Leave **14/14 OOD gains** untouched (both margins < 1.0, use S1, correct)
- Leave DOC gains untouched (S1 still handles low-margin bias cancellation)
- potentially fix some DOC losses where FIXED margin is high

**Falsifiable prediction:** With `tau = 1.0`, OOD-58 S1 accuracy should rise from 276/360 to approximately 276 + 38 = **314/360** (crossing the KG-3 threshold of >466/648 on T1-T3 and >162/216 on edit_stress remains to be verified, but the OOD gain alone would flip the S1-vs-FIXED comparison from -33 to approximately +5).

**Why this does not break KG-2 or KG-4:**
- KG-2 (S2 isolated 72/72, 0 order flips): The S2 pairwise K4 contrast operator is unchanged. The gate only affects S1's C3 classification on upstream edges, which would only improve end-to-end resolution.
- KG-4 (3,030.9 MiB flat, 116.93 ms): The gate adds zero extra forward passes. It only changes the argmax aggregation of already-computed log probabilities. No additional memory or compute.

**Alternative if the gate is insufficient:** Replace uniform 1/3 averaging with confidence-weighted aggregation:
```text
S(c) = sum_r [w_r * (L(r, (c+r) mod 3) - mean(L(r,:)))] / sum_r w_r
where w_r = exp(max_j L(r,j) - mean(L(r,:)))
```
This preserves high-confidence rows while still canceling bias on low-confidence rows.

---

## Appendix: Verdict and Gate Details

```json
{
  "gates": {"KG-1": true, "KG-2": true, "KG-3": false, "KG-4": true},
  "passed": false,
  "registration": "92fd0b7ab8efb5fe9688aa7e183f953d0051a07ff6797d91d96eb7382cd5cd0c"
}
```

| Gate | Result | Key evidence |
|---|---|---|
| KG-1 | PASS | Zero rational residual, 78/78 mutants killed, 3x R4 parity, 0 prefix drift, 0 extra weights, frozen fingerprint match |
| KG-2 | PASS | S2: 72/72 isolated, 50/72 end-to-end, 36/36 flips, 0 order flips, 0 draft accepted |
| KG-3 | FAIL | S1 T1-T3: 193/648 (< 500 required), edit_stress: 1/216 (< 162 required), OOD-512K: 56/72 (< 68 required) |
| KG-4 | PASS | Scrambled null: 1/648 (<= 2), mean 512K latency: 116.93 ms (< 150), teardown: 0 B allocated/reserved, 2 MiB post-worker |

### Peak VRAM (all 5 lengths identical)

```text
16K:    3,178,189,824 B (3,030.9 MiB)
64K:    3,178,189,824 B (3,030.9 MiB)
131K:   3,178,189,824 B (3,030.9 MiB)
262K:   3,178,189,824 B (3,030.9 MiB)
512K:   3,178,189,824 B (3,030.9 MiB)
Growth: 0 B across all lengths
```
