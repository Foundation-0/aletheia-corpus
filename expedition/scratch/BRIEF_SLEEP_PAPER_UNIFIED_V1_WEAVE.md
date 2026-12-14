# BRIEF: `@sleep-paper` — Unified AlphaXiv v1 Weave (`Moissanite-Labs/transverse-interp#14`)

- **Target PR:** `Moissanite-Labs/transverse-interp#14` (existing paper branch — update cleanly, DO NOT touch `studies/portal_braid_fern_ikey_rotedit/` [`#17`] or `studies/sleep_neurips26_ablations/` [`#18`] so all 3 PRs remain merge-conflict-free!).
- **CRITICAL GUARD:** **DO NOT call `alphaxiv:publish_paper`!** Build, audit, verify `0.0pt` Overfull + `0` undefined refs/cites + CI GREEN + blinded European `vibe` RO audit `PASS`, and return the verified `paper/main.pdf` path + SHA-256 + page count so the PI can supply exact `authors` byline & `ai_disclosure` stages prior to publication.
- **Hard Guards:** Strictly **`H4` (`0` Claude)**, **MANDATORY `apros` (`SOP-24` / `[REDACTED_SECRET:private_org_ref]/corpus` `aprose`)** across all prose, ZERO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `P6xx`, `KG-*`, `CONV-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO AI/vendor/model/CLI names, ZERO private repo mentions (`[REDACTED_SECRET:private_org_ref]` is strictly private!).

## Primary Ground-Truth Sources to Read Directly (`T^0` — NEVER Approximate a Single Digit!)
Read these compact `FINDINGS_*.md` digests & their underlying `SUMMARY.json` files verbatim before writing:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_SILIGOEDEL_V33_SELECTIVE_GDN_DEC14.md` (`Moissanite-Labs/siliquant#188`, HF `ahrazzle/SiliGoedel-V3.3-SelectiveGDN-Joint1b46-NVFP4`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_BREV_SM120_PEAR_K8V4_6_DEC14.md` (`Moissanite-Labs/silikernels#38`, Blackwell `sm_120a` `K8V4-FWHT × Joint1b×4/6`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_EXP_PORTAL_BRAID_FERN_IKEY_DEC14.md` (`Moissanite-Labs/transverse-interp#17`, `+35 []` Lean `4.36.0`)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_SLEEP_NEURIPS26_ABLATIONS_DEC14.md` (`Moissanite-Labs/transverse-interp#18`, `+37 []` Lean `4.36.0`)
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_NEURIPS2026_SWEEP_AND_UPSTREAM_DEC14.md` (exact NeurIPS 2026 BibTeX arXiv IDs & citations)
6. Existing `siliquant#186`, `silikernels#36`, and `ahrazzle/SiliQwen4-35B-A3B-Joint1b46-NVFP4` receipts in `verification/AUDIT_LOG.md` / `scratch/`.

## Exact Content to Weave Into the Unified v1 Paper (`transverse-interp#14`)
1. **Unifying Macroscopic Wilkinson-Tube Principle — Token-Local vs. Token-Mixing Law:**
   - Synthesize the cross-architecture law proven across three production/silicon systems:
     - **Token-Local Memoryless Operators** (MLP projections, Attention Values $V$) have $O(1)$ Lipschitz sensitivity without exponential/multiplicative cross-token amplification → compress aggressively to 4-bit (`Joint1b × 4/6` MLPs, 4-bit Values in `K8V4-FWHT`).
     - **Token-Mixing / Routing Operators** (`48` recurrent GDN + `16` full-attention projections in `SiliGoedel-V3.3`, `8`-bit Keys inside $\operatorname{softmax}(QK^\top/\sqrt{d_k})$ in `silikernels#38`, `40/40` MoE routers in `SiliQwen4-35B-A3B`, LM-head argmax margins guarded by `Hone-X 24B`) sit directly on the quantized Wilkinson tube.
   - Cite exact verified numbers from `siliquant#188` (`ahrazzle/SiliGoedel-V3.3-SelectiveGDN-Joint1b46-NVFP4`, `27/80` = `93.1%` BF16 retention, `p=0.7266`, `0` loops, `1.8481×` linear compression, cold WT2 `|diff|=0.000000`, AND the honest falsification of the narrow GDN-only hypothesis [`Arm C = 19/80`, `Arm D_alt = 20/80`] plus honest exclusion of `Arm E` `320 KiB` spherical steering [`21/80` vs `18/80` null]) and `ahrazzle/SiliQwen4-35B-A3B-Joint1b46-NVFP4` (`2.8764×`, `40/40` routers bit-identical, WT2 `9.3132`).
2. **Full-Regime Blackwell `sm_120a` Silicon Map & Unexpected `INT8+FWHT` vs `FP8+FWHT` Law (`silikernels#35/#36/#38`):**
   - `B=1` SIMT (`2.84×`, `0.35× J/tok`), `B=2..32` Tensor-Core (`1.32×–2.40×`, `0/503,808` GPU-resident `Hone-X 24B` parity, honest `B=64` ceiling), and Strike #6 `K8V4-FWHT` (`1,511.93×` KL drop, `23.58×` routing-flip drop, `9.72×` `E2M1` underflow drop, full braided layer `2.04×–2.41×` faster and `0.43–0.64× J/tok`, `34/34` zero-spill kernels, `3/3` `compute-sanitizer`, `27/27` Lean `4.36.0`).
   - Highlight the key precision-geometry discovery: **`FWHT` degrades `FP8 E4M3` keys (`0.068×–0.899×`) while `INT8 + FWHT` beats unrotated/rotated `FP8` by `19.9×` / `52.8×`** because Hadamard crest-factor flattening converts spiky dynamic range into uniform mantissa utilization (`INT8`'s 7 mantissa bits vs `FP8 E4M3`'s 3 mantissa bits).
3. **NeurIPS 2026 Sleep, Unlearning Durability & Newton–Schulz Positioning (`transverse-interp#18`, `+37 []` Lean `4.36.0`):**
   - **Sleep & Orthogonal Consolidation:** Cite `llm-sleep` (`arXiv:2605.26099`), Google Research (`arXiv:2606.03979`), and `Muon-OGD` (`arXiv:2605.08949`); report our head-to-head table showing $H$-orthogonal `REM` + closed-form Woodbury–Tikhonov cuts retention-loss inflation **`26.73×–2,584.44×`** under spiked anisotropic curvature ($\kappa=10^2..10^4$, identical at $\kappa=1$).
   - **Quantization-Durable Unlearning:** Cite `DurableUn` (`arXiv:2605.02196`) & `Pion`; report `GradDiff` `18.53×` `INT4` / `8.33×` `NVFP4` QRA rebound vs `REM` **`46.33×`** reduction (`0.0062` / `0.0000` `NVFP4`) and `REM + Pion ISO + FWHT` (`FA=0.0000`, `RA=1.0000`, $\cos\theta \in [0, 0.99]$ Pareto curve).
   - **Orthogonalizer Precision Guard:** Cite `arXiv:2612.08388`; report Polar Express `19/200` `BF16` NS5 runaways (`p95=1,081.32`) → `0/200` with `fp32_accum` (`15.03×` drift / `1,086×` `p95` cut).
4. **Geometric Transfer, Recurrent Stability & Surface-Confounder Bounds (`transverse-interp#17`, `+35 []` Lean `4.36.0`):**
   - `FERN` zero-homogeneous Cayley $SO(d)$ 4-bit unroll (`Cosine 0.9970` @ $T=1024$ vs unanchored $\log_{10}\mathrm{RMS}=33.94$).
   - `Master Key` (`arXiv:2604.06377v3`) $\lambda=0$ `pinv` cliff (`-27.70 pp` cured to `0.00 pp` via Woodbury–Tikhonov & zero-pair `iKey` `arXiv:2611.11460` `99.64%`).
   - **OLMo-2 Post-MLP RMSNorm Wall Cured:** tangent-space pre-inversion lifts $R^2$ `0.0296 → 0.9382` and flip accuracy `2.21% → 89.47%` (`+87.26 pp`, radial null `0.07%` proving $\ker(J_{\mathrm{RMSNorm}})$).
   - Dekker/Gram Cayley–Menger (`0/2,000` vs `fp32` Heron `2,000/2,000`) & `Reasoning-Flow` (`arXiv:2510.09782v2`) surface-rhythm audit (`+0.559` / `+0.538`), plus `MasterZhou1` Dec-2026 citations (`arXiv:2612.17722`, `arXiv:2612.10167`).

## Verification, Visual Inspection, CI & Blinded EU Audit
1. Rebuild LaTeX cleanly (`pdflatex` + `bibtex`/`biber` until converged): **`0.0pt` Overfull**, **`0` undefined citations/references**, **`0` layout/figure overlaps** (render newly added/updated figure pages via `pdftoppm -png -r 150` to `/var/tmp` and inspect them visually!).
2. Run `tests/test_repo_hygiene.py`, `aletheia audit-check --safety-scan --include-host-hygiene`, push to `Moissanite-Labs/transverse-interp#14`, and confirm ALL GitHub Actions CI checks **GREEN**.
3. Run a **blinded European `vibe` (`mistral-large-4-0`) RO audit** (`a-w` snapshot, zero model/vendor/CLI/internal-ID strings) checking every number, citation, honest scope boundary, and LaTeX cleanliness -> fix any minors, re-verify CI GREEN, purge snapshot & `/var/tmp`.
4. Write compact `<= 20L` digest `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_SLEEP_PAPER_V1_READY_DEC14.md` (with `paper/main.pdf` path, exact page count, PDF SHA-256, PR `#14` head SHA, CI count, and blinded EU audit verdict), post `<= 8L` `[done]` on the swarm board, and park on `swarm_wait`.
