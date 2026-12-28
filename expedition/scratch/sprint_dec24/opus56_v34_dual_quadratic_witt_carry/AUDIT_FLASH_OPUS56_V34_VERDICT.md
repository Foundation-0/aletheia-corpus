# Flash Audit Verdict — opus56_v34_dual_quadratic_witt_carry deliverable

```
VERDICT: PASS
```

| Defect class | Count |
|---|---|
| R1_critical | 0 |
| R2_major | 0 |
| R3_minor | 0 |

All 7 blinded audit gates passed. The source deliverable was treated read-only;
every build and test ran in a throwaway copy at `/tmp/audit_v34_final_sbx`
(deleted after the audit). No `.lake/`, `__pycache__/`, `.pyc`, or `.log`
artifacts were created in the source deliverable (re-verified after teardown:
`sha256sum -c SHA256SUMS` still 21/21 OK, 0 stray artifacts).

---

## Gate 1 — Manifest, hygiene, apros: PASS

- `sha256sum -c SHA256SUMS` in the source deliverable: **21/21 OK**, exit 0.
  All 21 files on disk are sealed (the 22nd file is `SHA256SUMS` itself).
- Hygiene greps over `SHA256SUMS`, `README.md`, `FINDINGS.md`, `src/`, `lean/`,
  `data/`: zero `.lake/`/`__pycache__`/`.pyc`/`.log` entries in the manifest;
  zero `/home/` host paths; zero internal IDs (`OPUS56_*`, `EXP-Q*`, `SOP-*`,
  `LPI-*`, `CS-*`, `Track S*`); zero model/vendor names; zero secrets
  (all greps returned no matches).
- `python3 -I -B scripts/verify_apros_gate.py README.md FINDINGS.md --dupes --strict`:
  `PASS README.md`, `PASS FINDINGS.md`, `summary: 0 failure(s), 0 warning(s)`,
  exit 0 (0/0).

## Gate 2 — Lean 4.37.1 clean rebuild + leanchecker: PASS

- `lean/lean-toolchain` = `leanprover/lean4:v4.37.1`; `lakefile.toml` declares a
  single `lean_lib` with no `require` (Init-only); `lake-manifest.json` has
  `"packages": []` (0 external deps).
- Forbidden-construct scan over all `.lean` files (excluding the intended
  `#print axioms` lines in `PrintAxioms.lean`): **0** matches for `sorry`,
  `admit`, `axiom` declarations, `native_decide`, `Lean.ofReduceBool`,
  `Lean.trustCompiler`, `unsafe`, `implemented_by`, `extern`.
- Clean rebuild in sandbox (source had no `.lake/`, so the build was genuinely
  from scratch): `lake build --wfail` → `Build completed successfully (19 jobs.)`,
  exit 0, 0 warnings.
- `lake env ~/.local/bin/leanchecker --fresh -v WittCarryDualSieve` →
  `replaying WittCarryDualSieve with --fresh`, exit 0 (~38 s).
- `lake env lean PrintAxioms.lean` (fresh run): exit 0; **93** theorem axiom
  lines; every axiom set is a subset of `{propext, Classical.choice, Quot.sound}`
  or empty; **0** forbidden axioms (`sorryAx`, `ofReduceBool`, `trustCompiler`,
  `native_decide`, `unsafe`, `extern`, `implemented_by`). The fresh theorem set
  is byte-identical (as a sorted set) to the 93 theorems listed in
  `data/lean_axioms_receipt.txt`, whose header claims 93 checked / 0 forbidden —
  confirmed.

## Gate 3 — 3-mode Python execution + hygiene: PASS

Run in parallel in the sandbox (~23 s wall):

| Mode | Exit | Result | SHA-256 of stdout |
|---|---|---|---|
| `python3 -I -B src/verify.py` | 0 | `RESULT PASS` | `cae6cca1b4ceadb4a2ee442929545deb59046360f56ab641f730a54ba677e4c8` |
| `python3 -I -O -B src/verify.py` | 0 | `RESULT PASS` | `cae6cca1b4ceadb4a2ee442929545deb59046360f56ab641f730a54ba677e4c8` |
| `python3 -I -B -W error src/verify.py` | 0 | `RESULT PASS` | `cae6cca1b4ceadb4a2ee442929545deb59046360f56ab641f730a54ba677e4c8` |

All three outputs are byte-identical to each other AND to
`data/verify_receipt.txt` (same SHA-256 `cae6cca1…e4c8`; `diff` empty in all
three comparisons).

Exotic witness cases (verified via the deliverable's own `exotic.py`
`relation_spaces`, targeted — no slow unrelated jobs run):

- `2x2x2x2`, p=2, `L = 0000000001101011`: `|S| = 9`, `dim K = 2`, `dim R = 0`,
  `dim R2 = 0`, hit = False (0 hits). Matches FINDINGS.md.
- `2x2x3x3`, p=2, `L = 100100000000100000100000000100100000` (witness recorded
  in the author's work log; FINDINGS.md cites the counts): `|S| = 81`,
  `dim K = 59`, `dim R = 55`, `dim R2 = 55`, hit = False (0 hits). Matches.

AST hygiene across `src/verify.py`, `src/dual_sieve.py`, `src/exotic.py`:
0 bare `assert`s, 0 shadowed nested loop variables, stdlib-only imports
(`itertools`, `random`, `sys`, `os`; `exotic.py` additionally imports the local
sibling module `dual_sieve`).

## Gate 4 — Zero-shared-code independent spot-checks: PASS

A throwaway script `/tmp/audit_v34_zsc.py` (written from first principles,
sharing no code with `src/`, deleted afterward) re-derived everything with its
own projective-point enumeration, contraction test, Gaussian elimination,
kernel basis, fibre-relation span, carry coefficients, direct carry, and
quadratic form Q_L:

| Witness | \|S\| | dim K | dim R | hits (linear / direct / Q_L) | 3-way agree |
|---|---|---|---|---|---|
| `0000000001101011`, `2x2x2x2`, p=2 | 9 (exp 9) | 2 (exp 2) | 0 (exp 0) | 0 / 0 / 0 | yes |
| `100100000000100000100000000100100000`, `2x2x3x3`, p=2 | 81 (exp 81) | 59 (exp 59) | 55 (exp 55) | 0 / 0 / 0 | yes |

Witness 1 confirms a genuine exotic kernel: `dim K = 2 > dim R = 0` (relation
space strictly outside the fibre span), yet the Witt carry pairing vanishes on
a full basis of K(L) by three independent evaluations (linear coefficient
formula, direct integer-lift carry `⟨L, (Σ x_a t̃_a)/p⟩ mod p`, and the
quadratic form `Q_L(x) = Σ_{a<b} x_a x_b ⟨L, t_a∘t_b⟩`), all agreeing.

Lean non-vacuity spot-check (statements read directly in `lean/`):
- `carry_pairing_linear` (Pairing.lean:272): genuine hypotheses (`hc`, `hK`)
  and conclusion `pair … L K = phi m c M` — not vacuous.
- `phi_congr` (Pairing.lean:291): concludes `p ∣ phi m c M − phi m' c M` from a
  real congruence hypothesis.
- `matrix_witt_carry_trivial` (Matrix.lean:34): `∀ Δ u v`, cancelling
  hypothesis → `MCarryTrivial` (existential tangent correction mod p²) —
  universal over all Δ, primes (`EuclidPrime p`), shapes.
- `matrix_reach_iff_border` (Matrix.lean:180): `MReach ↔ MBorder` for every
  Δ, prime, shape.
- `carry_trivial_two` / `carry_trivial_three` (OrderThree.lean:338,361):
  `Cancels p 2/3 …` → `CarryTrivial p 2/3 …` for every prime and shape;
  `reach_iff_border_two/three` (Loci.lean:79,85) give `L_Δ(p) = B_Δ(p)` for
  Δ = 2, 3.
- Core predicates (`Cancels`, `CarryTrivial`, `MCarryTrivial`, `ReachModP2`,
  `BorderRank1`, `MReach`, `MBorder`) are substantive divisibility/existence
  definitions, not trivially true.
- Open cases are honestly framed in FINDINGS.md ("What remains open": order-3
  Δ ≥ 4; order ≥ 4 at any length; Q_L = 0 as an algebraic identity) — no
  overclaim detected.

## Gate 5 — Negative control / tamper resistance: PASS

One targeted control in the sandbox: changed `EXPECTED_A[((2,2,2),2)]` from
`(256, 27, 28)` to `(256, 27, 29)` in `src/verify.py`, ran
`python3 -I -B src/verify.py`:

- Output: `A 2x2x2 p=2 duals=256 max|S|=27 dimK>0=28 hits=0` followed by
  `VERIFY ERROR: Part A disagrees with the sieve receipt for 2x2x2`
- Exit code **2** (non-zero), wall time **0.05 s** (< 5 s), clean `VerifyError`
  path, no traceback, no partial PASS.
- Sandbox file then restored; restored `src/verify.py` re-verified against the
  manifest (`sha256sum -c` → OK, SHA-256
  `1f6f9b4e3becce14d328494f02a54b6a9f53791db75d2c6c5feda25421bd21f1`).

## Gate 6 — SOP-27 why-peel document: PASS

`SOP27_WHY_PEEL_OPUS56_V34.md` exists (62 lines) and is substantive: four
layers (order-2 collapse all Δ; order-3 Δ≤3; Q_L vanishing across >2.06M duals;
exotic-kernel mystery), each with an explicit operator, a why-argument, and
T1–T4 (hiding place / base-step / acyclicity / scope-gap) checks. Bedrock
status is honestly assigned per layer: Layers 0–1 CERTIFIED (Lean), Layer 2
explicitly NOT CERTIFIED (empirical false bedrock), Layer 3 NOT CERTIFIED
(active frontier), plus two concrete next-wave attacks and a summary table.
Satisfies the SOP-27 bedrock + T1–T4 structure.

## Gate 7 — Teardown: PASS

Deleted: `/tmp/audit_v34_final_sbx` (full sandbox), `/tmp/audit_v34_m1.txt`,
`/tmp/audit_v34_m2.txt`, `/tmp/audit_v34_m3.txt`, `/tmp/audit_v34_zsc.py`, plus
all other temp files created by this audit. Source deliverable re-verified
pristine afterward (21/21 OK, 0 build artifacts).

---

## Receipts and digests

- Manifest check: `sha256sum -c SHA256SUMS` → 21/21 OK (source deliverable,
  before and after audit).
- Verifier output SHA-256 (all 3 modes and `data/verify_receipt.txt`):
  `cae6cca1b4ceadb4a2ee442929545deb59046360f56ab641f730a54ba677e4c8`
- `src/verify.py` SHA-256 (per manifest):
  `1f6f9b4e3becce14d328494f02a54b6a9f53791db75d2c6c5feda25421bd21f1`
- Lean: `lake build --wfail` exit 0 (19 jobs, 0 warnings);
  `leanchecker --fresh -v WittCarryDualSieve` exit 0;
  `PrintAxioms.lean` fresh run: 93 theorems, 0 forbidden axioms, theorem set
  identical to `data/lean_axioms_receipt.txt`.
- apros gate: `0 failure(s), 0 warning(s)`, exit 0.
- Negative control: tampered `EXPECTED_A` → `VERIFY ERROR`, exit 2, 0.05 s.
- ZSC script: both witnesses PASS, exit 0 (script deleted after use).

## Observations (non-defect notes)

1. FINDINGS.md labels the witness-2 fibre dimension "dim R = 55" while the
   author's work log prints the same example line as `dimR2=55`. Both
   quantities were independently computed and are equal (55) for this witness
   (and both are 0 for witness 1), so no numerical discrepancy exists; the
   labeling difference is confined to non-deliverable work files.
2. Witness 2's dual tensor `L` string is not printed in FINDINGS.md (only the
   counts); it is recorded in the author's work log and was used for the
   targeted re-verification. All counts reproduced exactly.
