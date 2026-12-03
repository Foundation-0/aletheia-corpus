# Brief: `spec-converge-v3` — Fuse Portals `377/379` (`GaugeWhitenedActGRA`, `rstation_p40`, Anti-Goodhart KL Gate, Sliced `P3`) + `weft-loom` Round-01 Backfill into `Foundation-0/wc-spec`

## Mandate
Before firing Big Run 2 (`gemma-4-31B-it` Stage-3 on Modal `1x H200`), converge all verified algorithmic unlocks from our Portal `375–380` excavations & Round-02 live diagnostics into clean, tested, modular code inside **`Foundation-0/wc-spec`** (`isPrivate == true`, local clone `$HOME/Projects/wc-spec`, currently `main@9395c1f13a44`), AND backfill `Round 01` into full `weft-loom` format!

## Load Profiles First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.

## Strict Rules
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`. Do NOT run Modal GPU in this pass (pure modular engineering + `3x -I -B` CPU/PyTorch/Lean 4.36.0 verification!).
- **Verify `isPrivate == true`** on `Foundation-0/wc-spec`; standalone `git push` & `gh` commands; `<=150 LoC`/module where practical; `WEIGHTS=0`, `0` internal IDs, `0` `/home/` leaks, `0` secrets!
- **Read-only reference:** Consult `$HOME/Projects/expedition/scratch/PORTAL_375_377_REPORT.md`, `$HOME/Projects/expedition/scratch/PORTAL_378_380_REPORT.md`, and `$HOME/Projects/wc-opti/src/wc_opti/grpo_tree_plan.py` (do NOT modify `wc-opti`!).

## Exact Convergence Deliverables in `$HOME/Projects/wc-spec`
1. **`GaugeWhitenedActGRA` (`src/wc_spec/actgra_lora.py`, `<=150 LoC` — Portal 379 `PocketRL` Apache-2.0 ⊗ `P4`):**
   - Implement clean-room `ActGRA` activation-gradient retention (`45.5%` top-variance/salient gradient retention) + `4-bit RoundingRemainder` error-feedback quantization for LoRA activations, fused natively with our `P4` `W_white` + POST-NS Double-GS QR + `Weft` RMSNorm radial clamp (targeting `-70%..84%` RLVR activation memory on `31B` `gemma-4-31B-it`!).
   - Verify on CPU PyTorch: exact memory footprint reduction, `RoundingRemainder` unbiased error-feedback property, finite grads, and orthogonality `< 1e-6`!
2. **Anti-Goodhart KL & Hull Gate (`src/wc_spec/anti_goodhart_gate.py`, `<=150 LoC` — Portal 377 `LeMat-GenBench` ⊗ `P5` `R_lex`):**
   - Implement a hard runtime monitor/kill-gate guarding `OfflineGRPO` + `R_lex` against proxy-reward Goodhart collapse: tracks `(true_verified_rate R=1.0, proxy_tiebreak_mean R in [0.05,0.20], policy_kl_vs_ref, ProtectedTokenEntropy)`, firing an explicit `GOODHART_PROXY_DRIFT` alarm/beta-boost if proxy tie-break rises while `R=1.0` verified rate drops OR `KL > kl_cap`!
   - Include domain-valid `R5` synthetic Goodhart-attack tests proving the gate catches silent proxy drift with `0%` false-negatives!
3. **`rstation_p40` Pure-`Init` Lean Prompting + `T4` Budget Fix (`src/wc_spec/lean_prompts.py`, `<=120 LoC` — Portal 379 + Round-02 Diagnostic):**
   - Add structured Pure-`Init` Lean 4.36.0 prompting templates incorporating the `PocketRL` `rstation_p40` explicit-reasoning/format discipline + explicit Pure-`Init` tactic cheatsheet (addressing `unknown_identifier` & `simp`-only loops!), PLUS fix Round-02's `T4` `768`-token truncation guard (raise `max_new_tokens` cleanly to `1536` for `T3–T4` with early stop on valid proof block!).
4. **Fix `P3` `PrefixHoistCache` Short-`P` Overhead (`src/wc_spec/prefix_hoist_cache.py` + `grpo_tree_adapter.py`):**
   - Cure the Round-02 honest catch (`0.163x` Python `DynamicCache` clone overhead at short `P=328`) using zero-copy tensor-view/broadcast expansion (or native `wc-opti` `grpo_tree_plan` block-causal mask interface!) and verify BOTH `Δ=0` parity AND real CPU speedup (`> 1.2x` even at `P=328`)!
5. **`weft-loom` Round-01 Backfill (`experiments/round_01_day1_sft_baseline/` + `experiments/INDEX.md` + root `README.md`):**
   - Backfill Day-1 `$0.83` H100 SFT baseline (`0/120 -> 1/120`, `sorry/Mathlib/prose -> 0`, `omega 0->86`) into `experiments/round_01_day1_sft_baseline/{PREREGISTRATION.md, REPORT.md, results.json, verify.py}` from `scratch/WC_SPEC_MODAL_DAY1_RECEIPT.md` so `experiments/INDEX.md` now shows the complete unbroken chain `Round 01 → Round 02 (4B GRPO) → Round 02b (Scale Ladder 4B..31B..Frontier)`!
6. **Full Verification Gates & Crisp Link-Only Push:**
   - Add `tests/test_spec_converge_v3.py` covering all 4 new/fixed modules + Round-01 `verify.py`.
   - Run `3x -I -B` (and `-O`, `-W error`) across ALL tests (`v1`, `synth_v2`, `converge_v3`, all `experiments/*/verify.py`) + `scripts/check_submission_readiness.py` + `aletheia audit-check "$HOME/Projects/wc-spec" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
   - Commit cleanly and push to `Foundation-0/wc-spec` `main` (standalone `git push`), post ONE crisp 6-line link-only comment on `Foundation-0/wc-spec#1` (`weft-loom` standard!).
   - Write `$HOME/Projects/expedition/scratch/WC_SPEC_CONVERGE_V3_RECEIPT.md` + append 1 concise line to `verification/AUDIT_LOG.md`, and post `<=8`-line `[done]` + `swarm_wait`!
