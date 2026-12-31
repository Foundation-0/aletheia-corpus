# VIBE-FLASH-EMNLP-ARXIV2507 · Full T^0 Excavation, SOP-27 Why-Peel & Convergence Audit (`LPI-451`)

## Inputs (T^0 Raw Texts Already Harvested on Disk)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/t0_raw/arxiv_2507_20498v1.txt` (111 KB — includes the Eq. 33–34 Robbins-Monro SGD claim `sum 1/t < inf` flagged by the PI!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/t0_raw/emnlp_2025_main_23.txt` (92 KB)

## Mission
1. **Complete Lossless T^0 Reading (No Skimming):** Read BOTH full papers end-to-end on disk and extract every concrete claim, theorem, equation, algorithm, benchmark, and assumption.
2. **Adversarial Mathematical & Empirical Audit (`arxiv_2507_20498v1`):**
   - Pinpoint Eq. (33)–(34) and EVERY surrounding step of the claimed convergence theorem.
   - Check whether the `sum 1/t < inf` error is an isolated typo (e.g. repairable by $\eta_t = \eta_0 / t^\alpha$ with $\alpha \in (1/2, 1]$ under Law 2 Steelman!) OR whether the paper actually relies on $\eta_t = \eta_0/\sqrt{t}$ elsewhere, hides additional proof gaps (non-convexity, bounded variance, projection, gating smoothness), or claims convergence where SGD only achieves $O(1/\sqrt{T})$ ergodic stationarity.
   - Audit EVERY other theorem, equation, and experiment in `arxiv_2507_20498v1` for subtle errors or salvageable bare operators!
3. **Full Excavation & Bare-Operator Why-Peel (`emnlp_2025_main_23`):**
   - Strip domain vocabulary (Stage A -> Stage B) to extract the exact underlying mathematical operators, failure modes, and structural findings.
   - Apply SOP-27 Recursive "Why?" Peeling (Layers 1 -> bedrock with T1-T4 false-bedrock sieve).
4. **Exact-Operator Convergence Check:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py` on both distilled bare-operator summaries to map genuine typed convergences/obstructions with our pillars (inference/graph-layer/Weft-Loom/SiliQuant/n0sys/exact-obstructions) — zero vocabulary smuggling!
5. **Independent Exact Verifier:**
   - Write `verify_lpi451_papers.py` (stdlib `int`/`Fraction`/`math.isqrt` only, zero floats, zero bare `assert`s) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/vibe_emnlp_arxiv2507/` verifying exact rational harmonic partial-sum divergence lower bounds ($\sum_{t=1}^{2^k} 1/t \ge 1 + k/2$), exact $\alpha$-schedule $p$-series convergence/divergence boundary, and any discrete/exact operator invariants extracted from `emnlp_2025_main_23`.
   - Run `verify_lpi451_papers.py` across all 3 `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming byte-identical stdout, empty stderr, and `PYCACHE=0`.

## Deliverables
Write inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/vibe_emnlp_arxiv2507/`:
1. `FULL_REPORT.md` — full T^0 synthesis, Eq. 34 audit + steelman repair, EMNLP paper bare-operator Why-Peel, and exact-operator convergence table.
2. `verify_lpi451_papers.py` — 3-mode verified exact verifier.
3. Concise `<=25`-line executive receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/VIBE_EMNLP_ARXIV2507_RECEIPT.md` with exact verdicts (`N0`/`N1`/`N2`), Eq. 34 diagnosis + steelman, top actionable transfers (or clean `NO-GO` if none), and SHA-256 hashes.
