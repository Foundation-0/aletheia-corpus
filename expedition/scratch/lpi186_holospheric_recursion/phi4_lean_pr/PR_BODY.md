# Phi_4 second peak, all-rank CRT lift, Phi_6 braid, and Henriksson degeneration

Adds a self-contained Pure-`Init` Lean 4.36.0 study under
`studies/phi4-second-peak-and-cyclotomic-braid/` with an independent
exact-integer/rational verifier and recorded kernel/build logs.

## What is included

- **Lean 4 formalization (`lean/`)** — no Mathlib, no Std, no `sorry`, no custom
  axioms, no `Classical.choice`, no `native_decide`:
  - `Phi4SecondPeak.lean`: universal Minkowski gap identity
    `(m^2+1)^3 - (m(m^2+1))^2 = (m^2+1)^2`; kernel-decided centered-residue
    instances for `m = 2..6` and the `m = 6, n = 222` witness.
  - `AllRankCrtLift.lean`: finite kernel-decided CRT-lift dichotomy cases for
    `R = 2, 3` and first-break arithmetic.
  - `CyclotomicBraidAndHenriksson.lean`: universal `Phi_6` identities, the
    divisor-7 lemma, the `Fin 7` gcd residue law, the universal Henriksson
    discriminant identity, and the homogeneous boundary identity.
  - `CheckAxioms.lean`: `#print axioms` for all 34 public theorems.
- **Exact verifier (`scripts/verify_phi4_braid.py`)** — integer/`Fraction`
  only, zero floating constants, zero `math` imports, zero bare `assert`s:
  - rank-2 `Phi_4` generator for `m = 2..30`; exhaustive `m = 6`
    (`n = 216..222` gives `36,32,34,34,35,35,36`; cliff `217..221 < 36`,
    break `222 = 36`);
  - all-rank CRT dichotomy (`R = 2..6`, `m = 2..6`, `1 <= k <= R`, 100 cases)
    and the exact rank-3 table `mu(n,3,4)` for `n = 16..24`
    (`8,7,6,7,8,7,8,8,8`);
  - `Phi_6` identities and `gcd(Phi_6(m), Phi_6(2m)) = 7` iff `m == 5 (mod 7)`
    for `m = 1..2000`;
  - Henriksson discriminant identity and exact Sturm root counts on `[-2,2]`
    at 12 rational samples in `[-1, 25/23]` and 8 outside samples (all outside
    rejected).
- **Reproducibility assets**: `lakefile.toml` (`srcDir = "lean"`),
  `lean-toolchain`, `lake-manifest.json`, `scripts/audit_r4.sh`,
  `README.md`, `VERIFICATION_RECEIPT.md`, and logs under `logs/`.

## Verification results

- `lake clean && lake build`: **RC=0**, 10/10 jobs, 0 warnings/errors.
- Axiom audit: 34 public theorems; 20 depend on no axioms; 14 use only standard
  Lean kernel axioms (5 `propext` only, 7 `Quot.sound` only, 2 both); zero
  `sorryAx`, custom axioms, `Classical.choice`, or `native_decide`.
- `leanchecker -v` on all three modules: **RC=0**; per-module
  `leanchecker --fresh` (3/3): **RC=0**.
- Exact verifier: **12,638 checks, ALL PASS**; 3-mode R4 parity
  (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout,
  SHA-256 `04a80cb7208c83691240bd780795067eb8e1cab08750c9fb5738597934011533`,
  empty stderr; AST hygiene `floats=0 math_imports=0 bare_asserts=0 float_calls=0`.

## Scope

Kernel-checked universal algebraic identities are paired with finite
kernel-decided instances.  The broader finite ranges and Sturm samples are
verified by the exact Python verifier.  Universal Lean theorems for the
all-`m` peak, all-`R,k` CRT dichotomy, all-`m` gcd law, and all-`t` Henriksson
locus are not claimed.
