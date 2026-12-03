# Brief: `opti-converge-v3` — Converge Portals `375/376`, Unnormalized $H_4$/$H_{16}$ Lean Certs, `K=1152` Fix & `weft-loom` Round-01 Backfill into `Foundation-0/wc-opti`

## Mandate
Before firing Big Run 1 (`wc-opti` Round 03 NVFP4 + multi-track H200/B300 waterfall where `P2a 6.011x` + `P2b +30.04%` + `fused_head -25 GiB` ALL fire together!), converge all verified optimization exploration lines into **`Foundation-0/wc-opti`** (`isPrivate == true`, local clone `$HOME/Projects/wc-opti`, currently `main@6000a0313885`) at full `weft-loom` rigor!

## Load Profiles First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.

## Strict Rules
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`. Do NOT run Modal GPU in this pass!
- **Verify `isPrivate == true`** on `Foundation-0/wc-opti`; standalone `git push` & `gh` commands; `<=150 LoC`/module where practical; `WEIGHTS=0`, `0` internal IDs, `0` `/home/` leaks, `0` secrets!

## Exact Convergence Deliverables in `$HOME/Projects/wc-opti`
1. **Extend Pure-`Init` Lean 4.36.0 `lean/OptiEquiv.lean` (`14/14 -> 20+` Theorems — Portal 375 `httpc` + Unnormalized $H_4$/$H_{16}$):**
   - Preserve ALL existing `14/14` theorems untouched (`<= [propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`).
   - Add crisp, `0`-axiom Pure-`Init` Lean 4.36.0 theorems proving:
     - Exact unnormalized integer Hadamard orthogonality ($H_4^T H_4 = 4 I_4$ and $H_{16} = H_4 \otimes H_4 \Rightarrow H_{16}^T H_{16} = 16 I_{16}$, zero square roots, exact dyadic exponent scaling $2^{-1}, 2^{-2}$!)
     - Exact quotient/pack-equivalence invariants (inspired by Portal 375 `httpc` quotient lifting: `pack_bfd_arrow` multiset/token-conservation & block-partition invariance!)
   - Run `lake build` + `leanchecker --fresh` + `aletheia --lean-audit` — MUST PASS `100%` (`0` `Classical.choice`, `0` `sorryAx`, `<= [propext, Quot.sound]`)!
2. **Cure Round-02 `P2a` `K=1152` Eager Fallback + Add Row-0 Quant Kernel Audit (`Portal 376`):**
   - Inspect Round-02's honest catch (`P2a` `FrozenBank v2` fell back to eager at `K=1152` — e.g. `1152 = 9 * 128` non-power-of-2 / tile divisibility) and add clean tiled/padded support for `K % 128 == 0` (including `K=1152`!) with exact `Δ=0` CPU verification!
   - Add `src/wc_opti/quant_row0_audit.py` (`<=140 LoC`, inspired by Portal 376 row-0 audited Humming/Machete): strict row-0 & boundary-tile parity verifier catching silent row-0 scale/offset corruption across quantized Triton/NVFP4 linear layers (with domain-valid `R5` fault-injection tests proving `100%` catch rate!).
3. **Prepare Multi-Track NVFP4 + `*-cpu16` Big-Run-1 Preregistration (`experiments/round_03_nvfp4_multitrack/PREREGISTRATION.md`):**
   - Draft the exact Round-03 `PREREGISTRATION.md` targeting NVFP4 `opt-*` tracks (where `P2a 6.011x` + `P2b +30.04%` + `fused_head -25 GiB` ALL stack live!) + all `14` `*-cpu16` tracks + honest kill gates.
4. **`weft-loom` Round-01 Backfill (`experiments/round_01_day1_baseline/` + `experiments/INDEX.md` + root `README.md`):**
   - Backfill Day-1 `$1.42` H200 baseline (`1.1153x`, `-17.0 GiB`, `-8.1%` J/step, `1k` head catch) into `experiments/round_01_day1_baseline/{PREREGISTRATION.md, REPORT.md, results.json, verify.py}` from `scratch/WC_OPTI_MODAL_DAY1_RECEIPT.md` so `experiments/INDEX.md` now shows the complete unbroken chain `Round 01 (+11.53%) -> Round 02 (+30.04% / -25 GiB) -> Round 03 (Preregistered)`!
5. **Full Verification Gates & Crisp Link-Only Push:**
   - Add `tests/test_opti_converge_v3.py`, run `3x -I -B` (`-O`, `-W error`) across ALL tests + ALL `experiments/*/verify.py` + `lake build` / `leanchecker --fresh` + `scripts/check_submission_readiness.py` + `aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan --include-host-hygiene` (`0` findings!).
   - Commit cleanly and push to `Foundation-0/wc-opti` `main` (standalone `git push`), post ONE crisp 6-line link-only comment on `Foundation-0/wc-opti#2` (`weft-loom` standard!).
   - Write `$HOME/Projects/expedition/scratch/WC_OPTI_CONVERGE_V3_RECEIPT.md` + append 1 concise line to `verification/AUDIT_LOG.md`, and post `<=8`-line `[done]` + `swarm_wait`!
