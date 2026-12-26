# FINDINGS — Portal `#813` (`LPI-365`) `ParkingSoman/Cale_Experimentation` & HF Portfolio

- **Verdict:** `PARTIAL_CONVERGENCE` (strong slice-locator validation for `LPI-31/32` + 5 verified SOP-23 defects; obstructed as a standalone reasoning-core replacement vs native looped 4B).
- **Repo / License:** `Cale_Experimentation@a2c0a5f1e4` (**MIT**, sparse `57 MB` clone, `2` branches, `3` open PRs `#8/#9/#10`, `6` open issues incl. `#12`). Author `12` repos: `3` OSI (`Cale_Experimentation` MIT, `omniya-core` Apache-2.0, `Periodic-Table-Lookup` MIT), `9` **`QUARANTINED_NO_LICENSE`** (README/meta only).
- **HF Portfolio (`parkingsoman`):** `11` models / `0` datasets / `0` spaces / `0` collections. `4` Qwen4 repos (all `apache-2.0` weights, `MIT` scripts):
  - `Programmable-Cartridges-MLX` (`50.75 GB` + stray `3.71 GB` temp file): `2.58 GB` backbone + `12.80 GB` SSD-mmap PLE + `11` cartridges (`7` specialists `12.5%` = `4.03B` routed, `4.74–4.95 GB`, `2.05–2.14×` pad; `4` Micro-Jev `0.1–0.5%` = `32M–161M` routed, `0.14–0.40 GB`, `3.13–6.43×` pad).
  - `5.9B-Reasoning-Core-MLX` (`22.69 GB`, `7.30 GB` `packed_moe`): `R2_FullH_a05`, `9/12` `V1-V12` (`8/12` AGENTS.md), `3/6` `X1-X6`, `0/6` leaks.
  - `3B-Reasoning-Core-BF16` (`5.92 GB`, `U17D_1_Raw32K`): `2.961B`, `36L`, `PLE=OFF`, `0/13` leaks, **`0/69` strict `trace_study`**.
  - `Carving-Kit-32K` (`3.33 GB`, bonus unlinked): `2.999 GB` vault + `0.336 GB` `G_pull` NPZ (zero raw text).
- **Key Numbers:** 1-trace Math `5/24 -> 16/24` strict (`20/24` raw); `Math+Py` super-additive `0/12 + 1/12 -> 5/12` SciCode; Micro-Jev `0.5%` ShellGuard `93.3%` cal / `0.993` AUROC (`37 ms`), `0.1%` `83.3%`/`0.917` (`30 ms`); OOD `<think>` loops **`83.3%`** vs `18.0%` in-domain; `loudness` beats `G_pull` at `12.5%` math (`19/24` vs `15/24`), `G_pull` wins at `99.5%` (`2×` lower Brier).
- **Community Cross-Check (Issue `#12`, `2026-12-26T04:59Z`):** `Dory 2.0-4B-Q6_K` scores **`6/6`** on Cale `X1-X6` (`32/32` total) vs carved `Qwen4-5.9B` `3/6`; `q4_0` KV collapses on `Stage 1-Hard` (`7/8 -> 5/8 -> 4/8`).
- **SOP-19 Interpose (`4/7` hit raw):** `PARTIAL_CONVERGENCE` (`LPI-31/32` locator, `kernels#46` packing vs `1.59–6.43×` pad bloat, `Dory 2.0` recurrence > carving); `CANDIDATE_PROBLEM` (`quotient-lp-bounds` covering-design LP over cartridge supports); `OBSTRUCTED` (`PLE=OFF` `0/69`, no top-k renorm vs `ML-4B` `143/144` Parseval, dense 4-bit != `Weft` LOP3); `LAW-5_NULL` (`bio_connectome`).
- **SOP-23 Bugs (verified in code/meta; zero PRs opened; `numpy` absent locally):**
  - `B1` [HIGH]: `5.9B` README says "`87.5%` cut"; actual `core_meta.json` + `m5_recovery_dagger_lab.py:698-699` keeps **`25.0%` channels (`1,310,720`)** × `(0.40 gu, 0.65 dn)` unstructured sparsity = `5.897B` nz in **`12.781B` padded 4-bit slots** (`1.59×`); stale `budget.bits_routed=6` (`4` actual).
  - `B2` [HIGH]: `.ple-00002-of-00003.safetensors.Uj3FFGcGHE` (`3.71 GB`) stray temp file on HF.
  - `B3` [MED]: `core_moe.py:246` GPU->CPU sync in multi-bucket prefill; dead-slot `gather_qmm` in decode.
  - `B4` [MED]: `jev_eval.py:220-237` omits `donor_bias` & logs raw `probs` in `predictions[]`.
  - `B5` [MED]: `audit.py:55-86` `n=6` stopword n-gram check misses paraphrases/shared identifiers.
- **Artifacts (SHA-256):** `EXCAVATION_REPORT.md` `3af31205262431fb17d0618f8274dba04694d23cacfe1f9e13126b7eb9955668` | `LINK_DAG.md` `41e902174ce4e296c7b349ac2878b8ea8441926c2dafff47b53bc2ad48996423` | `interpose_result.json` `eca74b573da9d12f24ca8c160228ad01e1801a58969de0ead8cec9e101d05360` | `gh_api_dump.json` `fbce23875d2a7da74fb44444d14fc6379d730d2b863dfc551be8c94e89df8444` | `hf_api_dump.json` `2a1adcebe513dca6e3e217775173296d9f37e32fd098cfc4757159b8aacf98d9`
- **H4 Check:** STRICT ZERO forbidden references; CPU-only; zero multi-GB downloads; zero upstream mutations.
