# W7-A: Deep SOP-25 x SOP-27 Peel of the MLP Negative-Feedback Jacobian + Superposed Architectural Payoff

**Environment & Rules (STRICT):**
- CPU-only, offline: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`
- Python venv: `$HOME/.venvs/aletheia-gpu/bin/python3`
- Guard ALL Python runs via: `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 -- ...` (DO NOT pass `--require-gpu-idle`, host GPU0 is needs-reset).
- Enforce 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical JSON output across all 3 runs, ZERO bare `assert`s (verify via AST check), deterministic seeds, exact numeric provenance (no fabricated numbers).
- **IMPORTANT TIME DISCIPLINE:** Keep total script runtime under ~45–60s per R4 pass so all 3 passes finish well inside budget. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W7A.md` (<=30 lines) IMMEDIATELY after saving JSON + report so the receipt is never missed!

## Context (Read First)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W6B_NEGATIVE_HOMEOSTASIS_ORIGIN.md` and inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w6b_negative_homeostasis_origin.py` (to reuse exact local model paths, prompt tokens, middle-layer slices, and V=512 training harness).

## Scientific Question (SOP-25 x SOP-27 Recursive Peel of W6-B)
W6-B proved two striking facts:
1. In live pretrained LLMs (`Qwen2.5-0.5B`, `SmolLM2-360M`, `Hone-Muon-125M`), removing the fresh attention write `a` from `f(x+a) = MLP(RMSNorm2(x+a))` flips `cos(a, m)` positive on Qwen/Smol, with directional feedback gain `g(a) = a·(f(x+a)-f(x)) / ||a||^2` = `-0.403` (99.7% negative), `-0.234` (93.1%), `-0.023` (92.8%), negative matched-specificity gap in 46/46 middle layers, and 77–84% of the opposition living in the 0.1%-energy tail orthogonal to top-16(h).
2. In a 4-layer from-scratch model, increasing `V` from 16 to 512 flipped `cos(a, m)` from `+0.058` to `-0.150` (even at `wd=0`).

Now apply `SOP-27` T1–T4 false-bedrock peeling to crack open **WHAT EXACTLY THIS OPERATOR IS** and **WHAT ARCHITECTURAL PAYOFF IT UNLOCKS**:

### Part A — Live Pretrained Jacobian Surgery (`Qwen2.5-0.5B`, `SmolLM2-360M`, `Hone-Muon-125M`)
Using the exact same prompts, middle-layer calls, and `t >= 1` noninitial positions as W6-B:
1. **RMSNorm2 vs Pure MLP Factorization (Eliminate Basis Confound T2):**
   - Let `rms(u) = sqrt(mean(u^2) + eps)` and `norm(u) = gamma * u / rms(u)`.
   - Native path: `f_nat(x + v) = MLP(gamma * (x + v) / rms(x + v))`.
   - **Frozen-scale path (pure MLP Jacobian without RMSNorm2 denominator feedback):** `f_frz(x + v) = MLP(gamma * (x + v) / rms(x))`.
   - **Pure RMSNorm2 radial-only path (freeze direction, only change rms):** `f_rms_only(x + v) = MLP(gamma * x / rms(x + v))`.
   - Compute exact gain `g_nat(a)`, `g_frz(a)`, `g_rms_only(a)` and `% negative tokens` across all middle calls! Does the `-0.403 / -0.234 / -0.023` negative feedback come from the **MLP weights**, **RMSNorm2 radial rescaling**, or a **specific interaction**?
2. **Global Lyapunov Contraction vs Targeted Attention Read-and-Erase (5-Basis Probe):**
   - Measure both **finite-step gain** (`||v|| = ||a||`) AND **small-step directional Jacobian** (`eps = 1e-2`, `(f(x + eps*v) - f(x)) / eps`, both native `f_nat` and frozen-scale `f_frz`) along 5 matched-norm directions per token:
     1. `a` — actual fresh attention write
     2. `a_rot` — prompt-rotated attention write (other prompt, same pos, rescaled to `||a||`)
     3. `z_iso` — isotropic random vector in `R^d` (rescaled to `||a||`, average over 4 fixed seeds)
     4. `z_tail` — random vector projected orthogonal to `top-16(h)` (rescaled to `||a||`)
     5. `z_top16` — random vector projected INSIDE `top-16(h)` (rescaled to `||a||`)
   - Also compute the **Hutchinson trace / average eigenvalue proxy** `E_z[z^T J_frz(x) z / ||z||^2]` in the full space AND in the tail (`z_tail`) AND compare against a **column-permuted `W_down` null** (destroying `W_up <-> W_down` alignment while keeping exact norms!).
   - **Falsifiable diagnostic:**
     - Compare `g_frz(a)` vs `g_frz(a_rot)` vs `g_frz(z_tail)` vs `g_frz(z_iso)` vs `g_frz(z_top16)` vs `permuted W_down`!
     - Distinguish cleanly: (i) **Isotropic tail damping** (`g_frz(a) ≈ g_frz(z_tail) < 0`), vs (ii) **Attention-subspace targeted erasure** (`g_frz(a) << g_frz(z_tail)` and `g_frz(a_rot)` tracks `g_frz(a)`), vs (iii) **Token-specific active read-and-cancel** (`g_frz(a) << g_frz(a_rot) < 0`)!
3. **Behavioral Causality Check (Live Forward-Pass Next-Token KL):**
   - On the middle calls of all 3 models, intervene on the MLP output `m = f(x+a)` by removing ONLY its anti-aligned response component along `a`: define `r = m - f(x)`, and replace `m` with `m_cancel_off = m - min(0, (r·a)/||a||^2) * a` (zeroing out ONLY the negative feedback projection along `a`, leaving orthogonal MLP computation untouched!).
   - Compare full-model next-token KL (relative to baseline) of:
     - `cancel_off` (removing negative feedback along `a`)
     - `matched_orth_null` (adding a matched-norm perturbation `||delta||` in a random direction orthogonal to `a` and `x`)
     - Also measure residual norm blowup ratio `||h_final||_intervened / ||h_final||_base`!

### Part B — From-Scratch Superposed V=512 2x2 Matrix + 4-Bit PTQ Architectural Payoff
Extend W6-B's exact `V=512, d=64, L=4` superposed task across **4 architectures × 2 seeds** (fast CPU, ~10–15s total):
1. `AdamW + std_emb` (baseline)
2. `AdamW + shell_emb` (`||h_0|| = sqrt(d)`)
3. `Muon + std_emb`
4. `Muon + shell_emb` (`||h_0|| = sqrt(d)`)

For each of the 4 cells (2 seeds each), measure:
- Validation CE & accuracy
- `cos(a, m)` (raw & centered), `g_nat(a)`, `g_frz(a)`, `g_frz(z_tail)`, `g_frz(z_iso)`
- Top-1 and Top-16 residual energy share (`h energy top 1 / 16` — does `Muon + shell_emb` eliminate the 99% outlier pillar at `V=512`?!)
- `W_O W_V` skew share & `Re/Im` ratio
- **4-bit PTQ Payoff (`Full 4b KL`, `Full 4b + L0-QK-8b KL`, and `Full 4b + Cathedral L0/L3 5b KL`)**: Does braiding **Shell-Matched Embeddings + Muon Polar Flattening (+ L0 protection)** win cleanly on 4-bit quantization resilience in the realistic superposed `V=512` regime?!

### Deliverables
1. Script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w7a_jacobian_peel_and_payoff.py`
2. JSON: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w7a_results.json` (verified byte-identical across 3 R4 runs: `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts!)
3. Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W7A_JACOBIAN_PEEL_AND_PAYOFF.md` (with full `SOP-27` T1–T4 Bedrock Table!)
4. Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W7A.md` (<=30 lines, exact numbers, verdict, SHA-256 of JSON + script, R4 parity timing).
