# Brief: Devin `fusion` Wave-2 Sprint — Constant-Weight Spherical Packing (`W4`), `F_4`/`J_4(O)` Degree-6 Obstruction (`W5`), & `λ=0` SSM Reset Algebra (`W6`) (`astra-ws-wave2`)

## Mission (Pre-Reset Devin `fusion` Quota Burn — Resets ~2026-12-06 02:03 CST)
Follow up `astra-ws-sprint`'s `W1/W2/W3` success (`WSCompilerCert.lean` `106/106 []`, `OrthNull-SVD`, `FULL_BRAID`) by driving **Devin `fusion`** (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`) + unlimited **`swe-2-1-high`** via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (STRICT `H4` 0-Claude, `$0.00` GPU/API spend, `<500 MiB` local RSS, NO PyTorch, NO GPU, NO weight downloads!) on the top 3 high-EV cross-pillar Dec-05 portal tracks (`EXP-DEC05-MATH-2`, `EXP-DEC05-MATH-3`, `EXP-NOTEBANK-LAMBDA0-BM25-EKA1-AND-WEAVER`).

## License & Isolation Guardrails (MANDATORY)
- **Clean-Room Only for `lic=null`:** `lukehutch/gr-qc` and `NanboLi/NoteBank` have `lic=null`. Read ONLY our own summaries in `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_MATH.md` and `PORTAL_DOSSIER_DEC05_SYS.md` (bounded `<=120L` slices) + standard textbook mathematics; write 100% original clean-room derivations, code, and Pure-`Init` Lean `4.36.0` proofs!
- **Workspace:** Work strictly inside `$HOME/Projects/expedition/studies/astra-ws-wave2/` (`w4_cwc_siliquant/`, `w5_f4_holosphere/`, `w6_ssm_lambda0/`). Do NOT touch `wc-opti`, `meta_wave2_synth`, `astra-lean-sprint`, or `uzu-feistel-had163-braid`.

## Three Falsifiable Exact-Operator Tracks (Laws 2, 3, 4, 5)
1. **`W4` (`EV=36/1` — Constant-Weight `A(24,8,6) <= 88` × `SiliQuant` Spherical Codebook Packing):**
   - Exact algebraic bridge between binary constant-weight codes `A(24, d_H=8, w=6)` (minimal inner product `<= 2`, squared Euclidean distance `>= 8` on the `sqrt(6)` sphere in `R^24`) and ternary/signed spherical weight-space codebooks (`±1` sign lift -> `2^6 = 64` signs per support, or even-weight Reed-Muller/Golay signed shells!) for `SiliQuant` / `W1` block-24 quantization!
   - Prove in **Pure-`Init` Lean `4.36.0`** (ZERO `Mathlib`, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`, `leanchecker --fresh RC=0`):
     - Exact Johnson-type / clique-cover upper bound lemmas and exact integer inner-product <-> Hamming-distance / Euclidean-distance identities for `w=6, d=24` constant-weight shells + signed-support lifting count & minimum Euclidean distance theorem!
   - Build exact `Fraction`/Python oracle comparing signed constant-weight `d=24` spherical codebooks (`<= 88` supports) vs matched-rate scalar RTN & random spherical nulls on heavy-tailed vs Gaussian 24-dim weight blocks, with domain-valid R5 adversarial controls & destructive-interference check (`SOP-22b`).
2. **`W5` (`EV=34/1` — Clean-Room `F_4` Degree-`<6` Invariant Obstruction & `J_3(O)`/`J_4(O)` × `HoloSphere` Equivariant Weight-Space Kernels):**
   - Clean-room mathematical formalization of the classical Chevalley/Freudenthal invariant degree obstruction for `F_4` acting on trace-zero `J_3(O)` (degrees of basic invariants `2, 6, 8, 12` -> NO independent invariant of degree `3, 4, 5` beyond powers of `deg 2`? Wait: check carefully! For `F_4` on the 26-dim trace-zero Jordan algebra `J_3(O)_0`, the basic invariants have degrees **`2` and `3`** (`tr(X^2)`, `det(X)`), whereas on the 52-dim adjoint `f_4` the Coxeter exponents+1 are `2, 6, 8, 12`! Check the EXACT representation in `PORTAL_DOSSIER_DEC05_MATH.md` — Law 3/4 honesty, zero bluffing!) and verify the `-1/2 e_6` / `deg < 6` obstruction in exact `Fraction` / `int` algebra + Pure-`Init` Lean `4.36.0` (`leanchecker --fresh RC=0`)!
   - Transfer cleanly via Law 5 (`Stage A -> B`) to `HoloSphere` / equivariant neural weight-space operators: prove the exact minimal polynomial degree required for an independent `F_4`-invariant (or octahedral/spin-invariant) feature/readout map, with R5 adversarial controls!
3. **`W6` (`EV=24/1` — Clean-Room `NoteBank` `λ=0` State-Reset × `EKA-1` Mamba-2 & `W1` Compiled SSM Interference Theorem):**
   - Formalize linear/diagonal state-space recurrence `h_t = a_t * h_{t-1} + b_t * x_t` over multi-document / multi-context concatenation `[D_1, ..., D_K]` with vs without boundary reset `λ = 0` (`h_{t_k^-} -> 0`).
   - Prove in **Pure-`Init` Lean `4.36.0`** (`leanchecker --fresh RC=0`) the exact zero-cross-talk theorem (`λ=0` forces exact zero partial derivative / zero interference from prior documents `D_j` (`j < k`) regardless of `a_t` spectral radius, whereas `λ > 0` leaks exact geometric tail `∏ a_t`) AND exact invariance under document permutation once BM25 retrieves the top-`k` clean-start notes!
   - Build zero-shared-code exact `Fraction` + small-scale multi-seed synthetic associative-recall SSM benchmark (pure stdlib/NumPy `<300 MiB` RAM, 0 PyTorch, matched random-retrieval null + unreset `λ=1` baseline + `λ=0` BM25-routed clean-start arm, plus destructive-interference check on genuinely cross-document chained reasoning where `λ=0` MUST fail unless bridged by a summary note — honest Law 4 boundary!).

## Verification & Hygiene Gates
- All Lean `4.36.0` files: Pure-`Init` (`0` `Mathlib`), `0` warnings, `#print axioms` `== []` (or standard `propext`/`Quot.sound` only, `0` `sorryAx`/`Lean.ofReduceBool`), **`leanchecker --fresh RC=0`**.
- All Python oracles/tests: `3x python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, bit-exact determinism, `0 B` stderr, domain-valid R5 adversarial controls, `PYCACHE=0`.
- Run `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors` PASS on all files + receipt.
- Use Devin `fusion` for algebraic design/proof synthesis & internal self-critique (H4 0-Claude); verify EVERYTHING independently locally!

## Deliverables & Exit (SOP-17, SOP-20)
- Study dir: `$HOME/Projects/expedition/studies/astra-ws-wave2/` (code, Pure-`Init` `.lean`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`).
- Receipt: `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE2_RECEIPT.md`.
- Tail-append concise verified summary to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` & `cartography/EXPERIMENTATION_QUEUE.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdicts for `W4/W5/W6`, Lean theorem counts + `leanchecker --fresh RC=0`, key numbers, receipt path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
