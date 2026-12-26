# Findings (`LPI-319`): OffPolicy Inc. (`ai-in-neuro` & `sysneurobench`)
Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_offpolicy_sysneurobench/OFFPOLICY_SYSNEUROBENCH_CONVERGENCE.md`
Executive brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_offpolicy_sysneurobench/SUMMARY_OFFPOLICY_PORTAL.md`
Link DAG: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_offpolicy_sysneurobench/outbound_links_dag.md`

## 1. Excavation & Author-Graph Receipt
- Excavated `https://offpolicyinc.com/work/ai-in-neuro/` (`358 L`, 28 DOIs, Peter Wang & Nico Christie, Dec 23 2026) and `offpolicyinc/sysneurobench@91b027b` (`1` branch `main`, `4` commits by `pwang724`, `0` PRs/issues, `42` archived LLM trials across 7 frontier models on Harbor 1.4 + Modal; `/tmp/portal_sysneurobench` cleanly deleted).
- Org `offpolicyinc` (`9` public repos) + depth-2 homepage scan surfaced directly adjacent sibling work: `/work/fast-weights/` (`offpolicyinc/fly-circuit-exploration`) and `/work/theory-of-mind-circuit/` (`offpolicyinc/theory-of-mind`), queued for separate follow-up.
- Turn-0 `portal_ingest_interpose.py` hit `verification_swarm` (`verifier`, `harbor`), `bio_connectome` (`spike`), and `opt_quant` (`anisotropic`).

## 2. SOP-27 Why-Peel (T1-T4)
- **Task 1 (`Pixels->Spikes`, Neon `#1` `0.881`, Opus 5.6 best `0.954` vs pretrained deep SOTA `0.63-0.66`):** Pretrained networks (`CASCADE/ENS2/C-SPIKES`) and Opus `A6treLD` (`0.707`) fail because fixed `% dF/F_0` breaks multiplicative `F_0` gain invariance across preparations (`2-3x` shifts); per-recording shot-noise z-normalization + blind kinetics / FiLM 2,048-frame calibration wins.
- **Task 2 (`2P->EM`, zero-label, Opus 5.6 `#1` `0.868`, Astra `0.814-0.821`, Neon `0.179`, `ICP/ANTsPy/SimpleITK` `0.000`):** Neon `8Gzq7iv` found EM centroids to `1.29 um` (`80%` of cells) and jumped `52.5%->80.6%` when raising one snap threshold (`3.8->9.0 um`). The true `0.18->0.87` separator was (a) modeling anisotropic optical-Z PSF blur (`4-5 um` vs `0.5 um` XY) + section-stripe subtraction, and (b) inventing **synthetic perturbation controls** (rotation, mirror flip, `1.30x` uneven stretch) on the unlabeled sample before submitting.

## 3. Verified Bare-Form Convergences & Metaphor Kills
- **ML Convergences:** (1) `O(d)` disconnected chirality (`det=+-1`: `Strike 3b` `S_5 not subset SO(4)` <-> Task 2 `Step 2a` `0.81->0.18`); (2) Anisotropic nuisance whitening & scale invariance (`Strike 1` + `SEIG-2/3` `500x-8,000x` <-> Task 1 GLS/`F_0` + Task 2 `Sigma_PSF`; `SEIG-1..5` operationalizes active wet-lab split selection); (3) Test-time per-instance calibration (`Socratic Seminar [D2]` + `weft#527` <-> Task 1 blind kinetics).
- **Aletheia/Verge/Kaizen Convergences:** (1) Steal separate `no-network` opaque-stem verifier (`0555` lock, `purge_agent_scratch`, `O_NOFOLLOW`), hard-zeroing counterfactual equivariance/decoy gates, and `[floor, ceiling]` smoothed slice-geomean (`eps=0.05`); (2) Mandate Zero-Label Synthetic Perturbation Self-Tests in agent profiles; (3) Port `agy_sub_agent.py` ATIF telemetry into `model_pareto_db.json`; offer `SEIG-1..5` + `quotient-lp-bounds#29` PSD correlation certificates back.
- **Metaphors Killed (5):** Calcium deconvolution != BPE/MTF; 3D vascular TPS != `transverse-interp` weight clouds; `Suite2p` annulus != `Window-512`; Kuhn Hungarian != `HallGrassmannian #28`; Neon `0.18` != geometric inability.
