# Surgical SOP-25 Fix & Final Seal: `Dory-2.0-4B-CrystalSpec-v2` (2-Arm 6-Minute RTX 3080 Pass)
**STRICT H4=0 (NON-CLAUDE RTX 3080 BUILD + VERIFY + DRY-RUN SEAL).**

## Context — Exact SOP-25 Root Cause Already Diagnosed!
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/SOP25_STEM_MISMATCH_DIAGNOSIS.md` verbatim (`20L`).
All 15 prior v2 trials hit `NO_DOMINANT_ARM` solely because of 3 exact bugs in `build_and_ablate_dory_v2.py`:
1. **Unnormalized `rank_outer (:324–330)`:** lacked `1/RMS(x)^2`, producing a `29,437x` depth-scale artifact that demoted super-weights `L3, L6, L8` (`+0.01158` = `85.5%` of the STEM NLL gap!).
2. **Greedy gauge rejection (`:381, :458`):** rejected `gauge_0.25,0.15` (`-0.0245` Math PPL, `-0.00351` STEM NLL, `-0.1682` WT2-1024!) using `V2_EQ_iso` prose NLL alone, forcing `V2_PARETO_W8` to run `(fold=0, relu=0)`!
3. **`W8` over-clip (`:338` `f=84` vs unclipped `f=100`) + blind `down='iso'` on 7 W4 `down_proj` + `CAL_2048` lacking WT2/C4/Math tokens (`+0.00197` = `14.5%`).**

## Surgical 2-Arm RTX 3080 Build (DO NOT re-run the 15 old arms — reuse `ANCESTOR_STAGE1B` & `BASE_BF16` references!)
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` and `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`.
Patch the 3 exact bugs cleanly and build/evaluate ONLY the **2 surgical candidate arms** (keeping `v2`'s verified `7.04 tok/s` fast runtime):
1. **Arm A — `V2_EQ_RMS_GAUGE` (Exact `3,049,760,000 B` = `0 B` delta vs `ANCESTOR_STAGE1B`):**
   - Fix `rank_outer` to rank by RMS-normalized `sum H Δw^2 / RMS(x)^2` (protecting super-weights `L3, L6, L8` in W8!),
   - Enable `gauge(fold=0.25, relu=0.15)` (exact similarity fold + EB-damped AWQ-ReLU²),
   - Set `W8 cutoff = 100` (unclipped RTN on all W8), remaining W4 `down_proj` to `down='eb'` (`f >= 90`),
   - Collect `h` over balanced disjoint `CAL_5120` (`CAL_2048` 8 prose + 8 STEM + Stage-1A `cal_256` WT2+C4+Math `3,072` toks) with EB ridge `lam = 0.60` (`> 4/7`).
2. **Arm B — `V2_PARETO_W8_GAUGE` (`3,266,815,232 B`, `3.042 GiB`, zero demotion):**
   - Keep ALL `11` Stage-1B `down_proj` (incl. `L3, L6, L8`) + `5` remaining looped `down_proj` + `29/29` `O` + `L39.v_proj` in W8,
   - Same exact `gauge(fold=0.25, relu=0.15)` + `W8 cutoff = 100` + `down='eb'` (`f >= 90`) + `CAL_5120` (`lam = 0.60`).

## Selection, Full Verification & Dry-Run Seal
- Compare BOTH arms strictly against `ANCESTOR_STAGE1B` and `BASE_BF16` across ALL 13 metrics (`WT2`, `C4`, `Math`, `WT2-1024`, `k4_geomean`, `pooled NLL`, `prose NLL`, `STEM NLL`, `pooled KL`, `Top-1`, `GEN_12`, `8K passkey`, `greedy tok/s`).
- **Winner selection rule:**
  - Prefer `V2_EQ_RMS_GAUGE` (`0 B` delta) if it strictly dominates `ANCESTOR_STAGE1B` and `BASE_BF16` on all core quality+speed metrics;
  - Otherwise select `V2_PARETO_W8_GAUGE` if it strictly dominates `ANCESTOR_STAGE1B` and `BASE_BF16` on all core quality+speed metrics (documenting the exact `+217 MB` / `3.042 GiB` vs `2.840 GiB` trade honestly per Law 4!).
  - If NEITHER strictly dominates, report honestly `STILL_MIXED` with full table and stop cleanly (NO fudging!).
- If a winner dominates:
  1. Stage the winning checkpoint cleanly in `$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2/` (OpenMDW-1.1 license preserved, `WEIGHTS=0` in `expedition/`!).
  2. Run full `verify_v2.py` (all 4 PPLs, 2,679 NLL/KL/Top-1, `GEN_12`, `8K` passkey, `λ_L`, `100 Hz` NVML + disclaimer, `self-spec`, `early-exit`, `0/64` det checks, `EXIT_VRAM_MIB < 50`, `3x` R4 CPU parity, `0` bare `assert`s).
  3. Update `MODEL_CARD_DRAFT.md` (and staged `README.md`) with exact winning numbers, pass `verify_apros_gate.py --dupes` (`0` errors / `0` warnings), `0` internal IDs, `0` `/home/<user>` paths, and run `seal_v2.sh --dry-run` -> `DRY_RUN_COMPLETE=PASS` + `SHA256SUMS` OK!
  4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/WINNER_BUILD_FINDINGS.md` (`<=40L`) starting with `READY_FOR_LIVE_PUBLISH` (if PASS) or `STILL_MIXED` (if blocked), full comparison table, staged path, `DRY_RUN_COMPLETE`, `SHA256SUMS`, `apros 0/0`, `EXIT_VRAM_MIB < 50`.
