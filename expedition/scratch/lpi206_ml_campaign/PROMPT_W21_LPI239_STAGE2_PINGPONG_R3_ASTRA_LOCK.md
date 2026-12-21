# LPI-239 Stage-2 Ping-Pong Round 3 (3-Minute Final Tie-Break Lock) | `Tidepool`

You are **Round 3 (`codex/gpt-6.3-astra --thinking medium`)** closing the dual-model ping-pong on **`LPI-239` (`Tidepool`)**.

Round 2 (`vibe/mistral-5-0-flash --thinking high`) completed an 87/87 FP64 central-FD audit of your Round-1 spec (`SPEC_LPI239_R1_ASTRA_ARCHITECTURE.md`):
- Confirmed exact `98,688` FP32 parameter parity across all 3 arms, all Round-1 manual BPTT adjoints `4.1/4.2/4.3` (`worst rel err 2.6e-07`), and the algebraic `9x` bound.
- Confirmed Attacks 1-4 and partial Attack 5 (`66,048 B` scan core is L2-resident; 8 OpenMP tapes `19.26 MiB` exceed `16 MiB` L3 -> note batch/tape scheduling implication!), and designed exact repairs `R1-R5` plus the zero-learned-param continuous circle codec `E(v) = v e_0 + sqrt(1-v^2) e_1` aligned with our actually staged continuous `vis2d_*.f32` tiles.
- Returned `NEEDS_ROUND3_ARBITRATION` on **EXACTLY THREE NARROW DISPUTES (`D1`, `D2`, `D3`)** in Section 7 of:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_R2_MISTRAL_CRITIQUE_AND_LOCK.md`

## Your Strictly Bounded Scope (Target <= 4 Minutes)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_R2_MISTRAL_CRITIQUE_AND_LOCK.md` (focus on Sections 2, 3, 5, 6, 7) and your own Round-1 spec only where needed to verify equations. Then:

1. **Arbitrate `D1` (Halt-rule shape, Attack 2 repair R2):** Choose cleanly between Option A (hard margin gate) and Option B (certify-only: exits follow chord rule, every exit is labeled `CERTIFIED` iff `gap > 32 R_k kappa_fp`, and specify the exact locked `G5` pass/fail thresholds including minimum certified-exit rate so the model cannot game early exits on wrong bytes!).
2. **Arbitrate `D2` (Mean-field gain, Attack 1 repair R1):** Choose cleanly between Option A (`m_i = s(ell_i + 4 p_i + C_i + mu_i)`, fixed gain `1.0`, zero new params) and Option B (modulated by existing Value-Brake). Write out the **EXACT forward AND manual BPTT adjoint equations** for the signed first-moment field `mu_i` (including both the RoPE-rotated query/key path and weight `w_j` adjoint!), AND verify your exact `mu_i` forward + adjoint equations via a 20-line FP64 central finite-difference check in `/tmp/lpi239_r3_mu_fd.py` (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, zero bare `assert`s; delete `/tmp/lpi239_r3_mu_fd.py` before exiting!).
3. **Arbitrate `D3` (Validation restage rule, Attack 4 repair R4):** Choose cleanly between Option A (hash-mod-10 over pulled shards + longest-turn trajectory dedup + `32 B` substring exclusion) and Option B (disjoint tail shards `train-00240..00254` for val + same trajectory dedup + `32 B` substring exclusion). Give the exact deterministic restage command spec (`train >= 4 MB / >= 150 trajectories`, `val >= 500 KB / >= 20 trajectories`, exact window count & dedup rules) so our stager can run it in 45 seconds!
4. **Lock Dual-Modality Codec + OpenMP Tape Note:** Confirm Mistral's continuous `8x8` pixel-grid circle codec (`E(v) = v e_0 + sqrt(1-v^2) e_1` on `N=64, S^{63}`, zero learned params, MSE + PSNR external metric) for Gate `G6`, and lock the exact thread/batch tape policy for `8c/16t` i9-11900H (`16 MiB` L3) so Stage 3 doesn't thrash L3 unnecessarily.
5. **Emit ONE Final Single-Source Stage-3 Build Contract:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md` containing:
   - Status: **`LOCKED_FOR_STAGE3`** (no further ping-pong rounds!)
   - Exact deltas from Round 1 + Round 2 (so the Stage-3 C++20 engineer reads Round 1 + this locked contract and has 100% unambiguous equations, memory layouts, `98,688` param table, exact `mu_i` BPTT adjoint with FD receipt, exact `G1-G6` numerical pass/fail thresholds including Attack 3 `erank`/participation guard and Attack 2 certified-exit guard, exact `D3` data restage contract, and exact C++20 CLI flags & JSON receipt schema!).
6. Write a crisp `<= 10`-line receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W21_LPI239_STAGE2_R3_LOCK.md`

## Strict Rules
- **ZERO em dashes** anywhere in your markdown files!
- **ZERO bare `assert`s** in your `/tmp` verification script, and delete `/tmp` scratch before finishing.
- Do NOT compile or run Stage-3 training yet — just lock the Stage-3 contract cleanly and fast!
