# Inbound Cross-Pollination Strike: Decode-Fiber Invariance & Lineage-Aware Generalization Veto

Groundwork context:
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/ENUMINOUS_CROSS_POLLINATION_AND_ZOO.md` (focus on Inbound Upgrades #2 and #3 and the live Zoo dry-run findings on `LFM3-1.7B-SphereMap-LUT4-Deconv-v2`).
Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/cross_audit_evidence/run_spheremap_zoo.py` and `spheremap-zoo-dry-run/summary.json`, plus our `SphereMap LUT4 Deconv v2` quant/dequant implementation in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` (search via `rg -n` for `spheremap` / `lut4` / `deconv` — DO NOT touch GPU; pure CPU exact arithmetic only!).

## Objective (Two Falsifiable, Kill-Gated Exact-Operator Deliverables)

### Part 1: Exact Decode-Fiber Invariance Audit for SphereMap LUT4 / SiliQuant (Inbound Upgrade #3)
Strip vocabulary (Law 5 Stage A -> B): a packed 4-bit quantized linear layer maps `(packed_nibbles q, LUT L, row/group scale s, sign/rotation R)` to an effective matrix `W_hat = D(q, L, s, R)`.
- Build a standalone, zero-GPU exact verification script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/inbound_upgrades/test_decode_fiber_invariance.py` that:
  1. Locates our actual `SphereMap LUT4` (and `Deconv v2`) dequantization / quantization code on disk (cite exact `file:line` and SHA-256).
  2. Freezes `packed_nibbles q` identically and varies independently:
     - (a) scale `s -> alpha * s` (positive & negative `alpha`),
     - (b) LUT value permutation + matching nibble relabeling `(pi(q), L o pi^{-1})`,
     - (c) orthogonal/Hadamard rotation `R` and sign-flip diagonal `D_sigma`,
     - (d) boundary cases (zero-scale rows, saturated LUT endpoints, tie-breaking midpoints, non-power-of-two group tails).
  3. Compares the actual repo implementation against a zero-shared-code exact `fractions.Fraction` / `int` reference oracle.
  4. **Kill Gate / Bug Hunt:** Explicitly check if ANY rounding asymmetry, LUT-index packing bug, scale-sign flip, or rotation-order mismatch breaks exact fiber equivariance! Report exact max error (`0` exact or exact ulp/float64 bound) AND any genuine bug discovered (do not hide defects!).

### Part 2: Lineage-ID Deduplication Veto & Source-Aware Applicability Gate for Aletheia Receipts (Inbound Upgrade #2)
During our live Zoo dry-run on `SphereMap LUT4 Deconv v2`, TURTLE correctly flagged that 4 held-out evaluation splits shared a single corpus lineage (`insufficient` independent lineages).
- Build a clean, reusable, zero-dependency Python module `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/inbound_upgrades/lineage_applicability_gate.py` implementing:
  1. Source-aware applicability status (`proposed` | `accepted` | `inapplicable` | `vetoed_single_lineage`) with exact rational/integer threshold checks (no float ambiguity).
  2. Deterministic lineage-ID extraction & deduplication (grouping evaluation splits by root corpus/seed/tokenizer/split-family lineage so `N` splits from 1 corpus count as `effective_lineages = 1`, not `N`).
  3. Exact matched-null synthetic test suite (checking false-positive rate under single-lineage split cloning vs genuine multi-lineage corpora).
  4. Apply this gate directly to the ACTUAL saved evaluation receipts of `LFM3-1.7B-SphereMap-LUT4-Deconv-v2` (and `GPU_STRIKE22` Dory if on disk) to report honestly: how many truly independent lineages were tested, which splits collapse into the same lineage, and what additional independent corpus/task split would clear `effective_lineages >= 3`!

## Mandatory Verification (R4 Parity + Zero Bloat)
- Zero bare `assert` statements in production modules (use explicit `if ...: raise ValueError(...)`).
- Run both scripts under all 3 R4 modes:
  1. `python3 -I -B ...`
  2. `python3 -I -O -B ...`
  3. `python3 -I -B -W error ...`
- Verify ZERO GPU usage (`CUDA_VISIBLE_DEVICES=""`), ZERO edits to existing repos yet, ZERO `__pycache__`, ZERO host paths in reusable code.

## Deliverable
Write a crisp, quantitative report (`<= 120` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/INBOUND_DECODE_FIBER_LINEAGE_REPORT.md`
including:
- `# VERDICT: PASS` or `# VERDICT: DEFECT_FOUND` (if Part 1 found a real decode-fiber bug!) or `# VERDICT: FAIL`
- Exact `file:line` and SHA-256 of every audited source file and new script
- Exact table of Part 1 fiber tests (oracle vs implementation max abs error)
- Exact table of Part 2 lineage audit on our actual `LFM3` v2 receipts
- Concrete, minimal PR recommendation for our own repos (`Moissanite-Labs/kernels` / `aletheia-s168-velocity-engine`) if both gates pass.
