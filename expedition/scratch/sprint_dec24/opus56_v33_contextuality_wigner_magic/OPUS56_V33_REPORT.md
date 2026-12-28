# OPUS56_V33 report: contextuality, qutrit Wigner negativity, transversal gates, distillation thresholds

**Status:** complete. `deliverable/` is ready to copy to `studies/contextuality-wigner-magic-thresholds/`. Nothing has been committed or pushed.

## Verification receipts

| Check | Result |
| --- | --- |
| Clean `lake build --wfail` (Lean 4.37.1, `Init` only) | exit 0, no warnings, 13 to 23 s depending on host load |
| `leanchecker --fresh -v ContextualityWignerMagic` | exit 0, 52 s; replays all imports |
| `leanchecker -v` on each of the 15 submodules | exit 0 |
| `#print axioms` audit | 309 public theorems, 0 forbidden axioms, 18 axiom-free |
| Environment-wide scan (all constants, including private and generated) | only `propext`, `Classical.choice`, `Quot.sound` |
| `verify_independent.py`, three modes | PASS, receipt `81b3ff94d9b0613c…` identical in all three, under 1 s each |
| Static scan of the verifier | 0 floats, 0 bare asserts, only the permitted imports |
| Mutation suite | 25 of 25 rejected |
| Prose gate `--dupes --strict` | `README.md` 0/0, `FINDINGS.md` 0/0 |
| `sha256sum -c SHA256SUMS` | 27 of 27 files |
| Clean-copy rerun of the build, audit and three verifier modes | all pass; receipts regenerate byte-identically |
| Injected false bracket | build fails, as required |

## Brief items that were wrong, and what is proved instead

1. **`T` sign.** With `T = A0(B0-B1) - A1(B0+B1)` as written, `T² = S²` and the identity fails. The complement is `T = A0(B0-B1) + A1(B0+B1)`. Both facts are proved.
2. **"`S² = 8·1` iff `T = 0`".** `S² = 8·1` forces `8 = 0` in any ring, so the operator statement is empty. Rigidity is proved for vectors: `‖Sψ‖² = 8‖ψ‖²` iff `Tψ = 0`, with an explicit rational example.
3. **5-to-1 threshold `7(1-2p)² = 1`.** The correct equation is `7(1-2p)² = 3`. The version with 1 holds for the single Bloch component `a`.
4. **15-to-1 bracket `(0.141477, 0.141478)`.** The map still contracts there. The threshold lies in `(0.141480292656, 0.141480292657)`.
5. **"Explicit exact rational crossover".** None exists: the crossing rate is proved irrational. The bracket is `(0.118266, 0.118267)`.
6. **State labels.** The five-qubit routine distils `T`-type states and the 15-qubit routine `H`-type states in the terminology of Bravyi and Kitaev, the reverse of the brief. Checked against the paper.
7. **`2^-10` normalisation.** The acceptance factor is `2^-4`, from the four `X`-checks that detect phase flips.

## Results beyond the brief

- Full Fredholm duality over the two-element field for every finite parity system, reused to prove `d_Z = 3` for the 15-qubit code.
- The noisy Strange state is a stabiliser mixture exactly when `t ≥ 3/4`, not only Wigner non-negative.
- Strange and Norrell states share norm `5/3` but have depolarising thresholds `3/4` and `3/5`.
- The 15-to-1 fixed-point sextic is palindromic and reduces to `v³ + v² - 2v - 16 = 0` with `v = u + 1/u`.
- Neither map has a rational fixed point in `(0, 1/2)`; each has a single crossing there.
- A MacWilliams acceptance identity for any binary check matrix and any rational error rate.

## Key numbers

| Quantity | Value |
| --- | --- |
| Peres-Mermin / GHZ classical ceilings | 5/6 and 3/4, both attained |
| `(3,4,5)` CHSH value | 14/5; Pell family gives `v² = 8 - 4/h²` |
| 15-to-1 suppression | `35p³`, next cofactor 105 |
| Two rounds from `p = 0.01` | `p₁ ≈ 3.609e-5`, `p₂ ≈ 1.645e-12` |
| 5-to-1 suppression and threshold | `5p²`, in `(0.172673, 0.172674)` |
| Separation regime | all of `[0.142, 0.170]` |

## Decisions and limits to know before a PR

- The contextuality and qutrit files are split further than the brief lists (15 submodules), to keep the build fast.
- Finite tables use `decide +kernel`. This is kernel evaluation, not `native_decide`, and adds no axiom.
- Most theorems still use standard axioms, because `grind`, function extensionality and core rational lemmas depend on them.
- The reduction from physical circuits to the two noise models is assumed. Tensor factorisation of the trace in the five-qubit derivation is confirmed by exact `32 × 32` matrices in Python, not in Lean.
- Only the forward direction of the Hudson theorem is proved.
- The two routines purify Clifford-inequivalent states, so the crossover compares error maps, not interchangeable protocols.
- The `studies/` path does not exist on the default branch of `[REDACTED_SECRET:private_org_ref]` (API returned 404); a PR would create it.
