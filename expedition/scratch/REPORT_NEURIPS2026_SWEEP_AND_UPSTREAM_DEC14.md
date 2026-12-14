# NeurIPS 2026 Wrap-Up Convergence Sweep & `SOP-23` Upstream Author-Repo Triage Report (`EXP-NEURIPS2026-SWEEP-1`, `LPI-70` / `LPI-80`, `2026-12-14`)

- **Preregistration:** `PREREG-EXP-NEURIPS2026-SWEEP-AND-UPSTREAM-DEC14` (`scratch/PREREG_NEURIPS2026_SWEEP_UPSTREAM_DEC14.json`, `sha256:8899b11aae4ac5034e99fe715d9a4682371322dbc5637e0dcc6b6a6b47f79591`).
- **Ledger Anchors:** `LPI-70` (Continuous Upstream Author-Repo Contribution Wave) & `LPI-80` (NeurIPS 2026 Wrap-Up Convergence Sweep, brief alias `LPI-71` resolved cleanly vs existing `Mira-Cult/math` `LPI-71`), both live in `cartography/PI_IDEAS_LEDGER.md` and `cartography/PI_INBOX.jsonl`.
- **Resource & Policy Envelope:** `$0.00` cloud spend; zero Lean/C++/PyTorch/GPU builds; zero 3rd-party PRs or issues opened; strictly `H4`-clean; `100%` `SOP-26` Option A (`portal_repo_excavate.py`) compliance (`17/17` fresh receipts, `22` total canonical JSONs in `scratch/portal_receipts/`); `100%` `SOP-19` Turn-0 bare-operator interposition (`scratch/interpose_neurips2026_sweep_dec14.json`, `sha256:99e54e420d273832`).

---

## 1. Executive Summary

1. **NeurIPS 2026 Sweep (`Portals 635–646`, 12 Primary Portals Across All 5 Pillars):**
   - **Direct `Moissanite-Labs/transverse-interp#14` Triple Weave (`P635` + `P636` + `P637`):** Two NeurIPS 2026 sleep papers (`arXiv:2605.26099` `llm-sleep` and `arXiv:2606.03979` Google Research) empirically prove multi-pass offline consolidation is needed yet rely solely on learned black-box recurrence/replay; `Muon-OGD` (`arXiv:2605.08949`) adds spectral-norm projection but only in the **unweighted Euclidean** inner product via iterative dual ascent; and `DurableUn` (`arXiv:2605.02196`) proves an **INT4 Quantization Recovery Attack** ($\mathrm{FA}(\theta_q)\le\mathrm{FA}(\theta^*)+\kappa\delta$, `18.9×` GradDiff rebound, **FA–RA–Q-INT4 Trilemma**) that maps directly onto our **macroscopic Wilkinson tube / `TubeGuard`**. Together they give `transverse-interp#14` (480 axiom-free Lean 4.36.0 theorems on Woodbury–Tikhonov $(H_{\mathrm{ret}}+\lambda I)^{-1}H_{\mathrm{new}}$ + `REM` $H$-orthogonal unlearning) both its exact NeurIPS 2026 motivation and two decisive ablations (`Muon-OGD` vs $H$-resolvent; `Q-INT4` durability via `REM` + `Pion` spectral lock).
   - **Blackwell / Hybrid-GDN / MoE Quantization Stack (`P638`–`P643`):** `OSCAR` (target-$C_Q$ eigen-Hadamard INT2 KV, MIT, 566★), `HybridQuant` (`Qwen3.5` $T^\star=768$ GDN/KV crossover + store-time error feedback, MIT), `BitDecoding-FP4` ($24\times$ E2M1 prob scaling `<2^-12` + split-CTA BF16 sink, MIT, 65★), `FLAMIA` (causally safe NVFP4/MXFP8 token-block scaling on B200/B300, BSD-3-Clause), `MoEZip` (router-FIM KV anchor protection, Apache-2.0 placeholder), and `Orthrus` (MIT, 486★) + `LoopBit` (`arXiv:2612.15928v1` ternary core + recursive whitened Cholesky-SVD rank-16 residual banks + `LoopCD`) map directly onto `SiliQuant`, `SiliKernels` (`EXP-BREV-SM120-PEAR-K8V4-JOINT1B46-6`), and `Hone-0`.
   - **Lean 4 Proving & `SOP-28` Orthogonal Spectral Stability (`P644`–`P646`):** `ViaLean` (`50.0%` purely symbolic pass@1 on miniF2F, MIT) + `arXiv:2605.30861` (Lean-diagnostic token-level self-distillation beating sparse-reward GRPO) + `LeanSearch-v2` (Apache-2.0 global premise retrieval) supply concrete recovery levers for `SiliGoedel-V3.3b` (`siliquant#186` honest `NO-PUBLISH`); `Pion` (`arXiv:2605.12492`, MIT) + `arXiv:2612.08388` (small-block BF16 Newton–Schulz silent runaway `6/8` failures) yield both an isospectral stability braid and a **live verified upstream bug in `Sphere-AI-Lab/pion`**!
2. **`SOP-23` Upstream Author-Repo Triage (`16` Named + `12` NeurIPS 2026 Repos Verified Live):**
   - **`PR_READY_PERMISSIVE` (Top 5 Actionable):** (1) `energy-based-model/ems` (`Apache-2.0`, already staged); (2) `goombalab/ark` (`MIT`, already staged); (3) `Knihalani/nanodisco` (`MIT`, 4 live defects incl. hardcoded `24` in `envgroups.py:93,98,103`, stale README:167, tracked `.pyc` binaries, `KEY_EMA` un-stamped centering); (4) `Sphere-AI-Lab/pion` (`MIT`, unguarded `bfloat16()` NS5 in `verl/verl/custom_optimizer/muon.py:13-27` + `_matrix_exp_truncated` guard in `pion.py:51-62`); (5) `Mira-Cult/math` (dual `MIT`/`CC BY 4.0`/`Apache-2.0`, verified `0` overlap with open PR `#62`: `proof.md:51` missing orbit `92` + `check_stabs.py:25,43` bare `assert`s). Plus minor polish (`abdullahak07/DurableUnl`) and hold-unless-substantive (`hybridquant`, `BitDecoding-FP4`).
   - **`ISSUE_ONLY_QUARANTINED_OR_ERRATA` (`0` Copied Code):** (1) `rishabbala/Steering-Vector-Transfer` (`null`, `base_class.py:392` $\lambda=0$ `pinv` cliff + `LICENSE`); (2) `MasterZhou1/Reasoning-Flow` (`null`, `utils_stat.py:249-264` fp32 Heron cancellation + Prop D.8 + `LICENSE`); (3) `VictorTaelin/polyregular-lean` (`null`, do NOT duplicate open PR `#3` MSO bridge — issue-only on `LICENSE` + redundant `View.prev`); (4) `sangyun884/llm-sleep` (`null`, `LICENSE` + Alg. 1 zero-init vs `rule110/models.py:312-315` `randn*0.02`); (5) `jeremylu916/OSD` & `jlee5814/fused-attention` (`null`, `LICENSE` request); (6) `facebookresearch/autoformbench` (`CC BY-NC 4.0` permanent NC quarantine).
   - **`WAIT_FOR_EXPERIMENT` (4):** `KohsukeIde/next-token-diffs` (`MIT`, hold OLMo-2 tangent-RMSNorm until `a607b113` proves $R^2$ lift), `mit-han-lab/EvolvingInfra` (`MIT`+`Apache-2.0`), `mit-han-lab/pear` (`Apache-2.0`), `FutureMLS-Lab/OSCAR` (`MIT`).
   - **`NO_ACTION` (10 Audited Clean / 404 / Placeholder):** `FERN-Looped-LM`, `ikey`, `posttrain-arithmetic`, `verifier-susceptibility` (verified verbatim `MIT`), `kohsukeide/weight-edit-files` (**404**), `MoEZip` (2-blob placeholder), `flamia-blackwell-attention`, `orthrus`, `ViaLean`, `LeanSearch-v2`.

---

## 2. Canonical `K-11b` Excavation Receipts (`22/22` Valid JSONs in `scratch/portal_receipts/`)

| Receipt File | `receipt_sha256` (12) | Default HEAD (12) | Live SPDX | Non-Def Br | Open PRs | Author Repos (`SOP-10`) |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: |
| `sangyun884__llm-sleep.json` | `ae3b814395d8` | `979a4dd72f45` | `None` | 0 | 0 | 24 |
| `jeremylu916__OSD.json` | `b4cc0b5893d5` | `8c816ebed3ee` | `None` | 0 | 0 | 6 |
| `abdullahak07__DurableUnl.json` | `5cc6074ed318` | `3d504c80c97b` | `MIT` | 0 | 0 | 31 |
| `FutureMLS-Lab__OSCAR.json` | `894eec6940a8` | `11c11ab3c6a4` | `MIT` | 3 | 2 | 117 |
| `skytinstone__hybridquant.json` | `8ec0ab0e876b` | `5032cac2a4c7` | `MIT` | 0 | 0 | 12 |
| `OpenBitSys__BitDecoding-FP4.json` | `69955257c8fe` | `4e2907d74d8b` | `MIT` | 0 | 0 | 37 |
| `yandex-research__flamia-blackwell-attention.json` | `5129d3604a42` | `94a4aee5385d` | `BSD-3-Clause` | 2 | 1 | 173 |
| `kmswin1__MoEZip.json` | `7218af6be11e` | `55ea00ed126f` | `Apache-2.0` | 0 | 0 | 30 |
| `chiennv2000__orthrus.json` | `1bc45cab5c87` | `4dceab65156b` | `MIT` | 0 | 0 | 40 |
| `RuoranXu__ViaLean.json` | `d6ef81aff366` | `902c6d3dbbfe` | `MIT` | 0 | 0 | 30 |
| `frenzymath__LeanSearch-v2.json` | `84570899e893` | `94f4888cbaf9` | `Apache-2.0` | 0 | 0 | 5 |
| `Sphere-AI-Lab__pion.json` | `bb20be105429` | `bb596aa2d855` | `MIT` | 0 | 0 | 43 |
| `hsjang0__soupfold.json` (`P628` backfill) | `f0359fccacdf` | `20a4bc9f7114` | `None` | 1 | 0 | 12 |
| `rishabbala__Steering-Vector-Transfer.json` (`P629`) | `6469cd9b57b7` | `9988ad7ff68c` | `None` | 0 | 0 | 30 |
| `MasterZhou1__Reasoning-Flow.json` (`P630`) | `3a8a92c97b93` | `2625528a2f02` | `None` | 0 | 0 | 43 |
| `mit-han-lab__pear.json` (`P631` sibling) | `76fa6dcea7c4` | `a27625030169` | `Apache-2.0` | 6 | 10 | 23 |
| `jlee5814__fused-attention.json` (`P631` author) | `66ea71a06fc6` | `1e2fb76e3cbb` | `None` | 3 | 0 | 26 |
| `mit-han-lab__EvolvingInfra.json` (prior `P631`) | `a01b1bfbc651` | `5312a6809652` | `NOASSERTION` (`MIT`+`Apache-2.0`) | 32 | 8 | 168 |
| `kongtou20070406__FERN-Looped-LM.json` (prior `P632`) | `3aa3c062454c` | `b67a88f85124` | `MIT` | 0 | 0 | 29 |
| `kunwuz__ikey.json` (prior `P633`) | `fda468dbe59c` | `65dc73683fa1` | `MIT` | 0 | 0 | 20 |
| `KohsukeIde__next-token-diffs.json` (prior `P634`) | `2aeadbfd520d` | `7bcf33a95d3d` | `MIT` | 0 | 0 | 30 |
| `user__kohsukeide.json` (prior `P634` user) | `135660a76834` | `—` | `None` | 3 | 0 | 30 |

---

## 3. Turn-0 `SOP-19` Domain-Stripped Interposition Summary (`99e54e420d273832`)

- `P635` (`2/7`: `architecture_silicon`, `historical_heritage`) -> `transverse-interp#14` sleep-phase contrast.
- `P636` (`1/7`: `architecture_silicon`; RAG #1 `Muon Newton-Schulz orthogonal cert`) -> `transverse-interp#14` `REM` $H$-orthogonality vs unweighted `Muon-OGD`.
- `P637` (`1/7`: `optimization_quantization`) -> `TubeGuard` / `transverse-interp#14` `Q-INT4` trilemma.
- `P638` (`3/7`: `architecture_silicon`, `optimization_quantization`, `verification_swarm`; RAG #1 `Hadamard incoherence certificates`) -> `SiliQuant` `PC-WSC` target-covariance dual.
- `P639` (`4/7`: `architecture_silicon`, `optimization_quantization`, `historical_heritage`, `verification_swarm`) -> `Qwen4-35B` GDN $T^\star=768$ state quantization + error feedback.
- `P640` (`1/7`: `optimization_quantization`; RAG #1 `Paged KV allocator verification`) -> `SiliKernels` SM120 NVFP4 KV decoding.
- `P641` (`2/7`: `architecture_silicon`, `optimization_quantization`) -> `SiliKernels` causal microscaling safety guard.
- `P642` (`1/7`: `optimization_quantization`; RAG #1 `Track S45 SSD Expert-Streaming`) -> `siliquant#185` router-FIM anchor protection.
- `P643` (`2/7`: `optimization_quantization`, `architecture_silicon`; RAG #1 `Moissanite-Labs/holosphere`) -> `Hone-0` + `FERN` `LoopBit` whitened-SVD residual banks.
- `P644` (`3/7`: `optimization_quantization`, `pure_math_formal`, `verification_swarm`) -> `SiliGoedel-V3.3b` symbolic frontier + diagnostic distillation.
- `P645` (`0/7` auto RAG; manual Law-5 map `pure_math_formal`) -> `Foundation-0/verge` + `core-init` global premise indexing.
- `P646` (`1/7`: `pure_math_formal`; RAG #1 `Muon Newton-Schulz orthogonal cert`) -> `SOP-28` isospectral invariance + live `muon.py` small-block BF16 cliff catch.

---

## 4. `Moissanite-Labs/transverse-interp#14` Actionable Weave Pack

1. **§1–§2 Literature Positioning (`P635`):** Cite both NeurIPS 2026 sleep papers (`arXiv:2605.26099` and `arXiv:2606.03979`) as empirical evidence that offline multi-pass consolidation is required, explicitly separating their black-box learned recurrence/replay from `#14`'s closed-form Woodbury–Tikhonov resolvent $(H_{\mathrm{ret}}+\lambda I)^{-1}H_{\mathrm{new}}$ (`480 []` Lean theorems).
2. **§4 Continual-Learning Ablation (`P636`):** Add a direct ablation comparing unweighted Euclidean spectral-norm dual projection (`Muon-OGD`, `arXiv:2605.08949`) against `#14`'s $H$-metric resolvent & `REM` projection (testing whether curvature-weighted orthogonality beats unweighted projection under ill-conditioned $H_{\mathrm{ret}}$ with zero inner dual loop).
3. **§4 Quantization-Durable Unlearning Ablation (`P637` + `P646`):** Evaluate `#14`'s `REM` $H$-orthogonal unlearning (+ optional isospectral `Pion` constraint) under `DurableUn`'s INT4 Quantization Recovery Attack ($\mathrm{FA}\le 0.05$, $\mathrm{RA}\ge 0.50$, $\mathrm{Q\text{-}INT4}\le 0.05$), framing INT4 rebound directly through $\kappa=\|\nabla L_{\mathrm{forget}}(\theta^*)\|_2$ and our macroscopic Wilkinson-tube bound.

---

## 5. Ranked Execution Plan for Next Wave (`EXP-UPSTREAM-CONTRIB-WAVE-1`, Post-PI Sign-Off)

1. **Wave A (Permissive PRs — Stage, Test, Blinded `vibe` RO Audit, `apros`, PI Sign-Off):**
   - `#1` `energy-based-model/ems` (`Apache-2.0`, already staged `433bc206fe3b`)
   - `#2` `goombalab/ark` (`MIT`, already staged `bbfac909bc09`)
   - `#3` `Knihalani/nanodisco` (`MIT`, `envgroups.py:93,98,103` + `README.md:167` + tracked `.pyc` removal + `KEY_EMA` epoch-centering note/guard)
   - `#4` `Sphere-AI-Lab/pion` (`MIT`, `verl/verl/custom_optimizer/muon.py:13-27` small-block BF16 NS5 precision guard + test + `pion.py:51-62` defensive guard)
   - `#5` `Mira-Cult/math` (dual `MIT`/`CC BY 4.0`/`Apache-2.0`, `proof.md:51` orbit `92` + `check_stabs.py:25,43` `-O` guard; verified `0` overlap w/ open PR `#62`)
2. **Wave B (Respectful Zero-Copy Issues — `apros`, PI Sign-Off):**
   - `#1` `rishabbala/Steering-Vector-Transfer` (`base_class.py:392` $\lambda=0$ `pinv` cliff + `LICENSE`)
   - `#2` `MasterZhou1/Reasoning-Flow` (`utils_stat.py:249-264` fp32 Heron cancellation + Prop D.8 + `LICENSE`)
   - `#3` `VictorTaelin/polyregular-lean` (`LICENSE` + `View.prev` unused in `Cover ∪ Descent`; zero overlap with PR `#3`)
   - `#4` `sangyun884/llm-sleep` (`LICENSE` + Alg. 1 zero-init vs `rule110/models.py:312-315`)
   - `#5` `jeremylu916/OSD` & `jlee5814/fused-attention` (polite `LICENSE` clarifications)
3. **Wave C (Experiment-Gated Holds):** `KohsukeIde/next-token-diffs` (await `a607b113`), `mit-han-lab/{EvolvingInfra,pear}` (await `EXP-BREV-SM120-PEAR-K8V4-JOINT1B46-6` / trace replay), `FutureMLS-Lab/OSCAR` (await `head_dim=256` / `PC-WSC` eval).
4. **Full Supporting Files:** `cartography/frontier_portals.md` (`Portals 635–646`), `scratch/PORTALS_635_646_NEURIPS2026_CONVERGE_DEC14.md`, `cartography/UPSTREAM_PR_QUEUE.md` (§7), `scratch/sop23_live_meta_dec14.json`, `scratch/interpose_neurips2026_sweep_dec14.json`, `scratch/portal_receipts/*.json`.
