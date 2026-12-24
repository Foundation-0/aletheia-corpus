# LPI-296 · Cale bookmark core

## Direct answer to Raz — PARTIAL_CONVERGENCE

Yes. The strongest match this week is **interp#35**. Both groups remove the attention output just written at one layer and ask how the following computation changes. **interp#36** isolates which multiplicative path matters. **quant#185** shows route changes on the same Qwen4 backbone, and **quant#199** gives an exact stability test under a specified error model. Together they explain the recollection. None of these four establishes that we already ran Cale’s locked pruning experiment or identified the cause of its collapse.

[ParkingSoman/Cale_Experimentation · feat/qwen4-35b-bookmark-core](https://github.com/ParkingSoman/Cale_Experimentation/tree/feat/qwen4-35b-bookmark-core) at `fd44f82b5cf8084b1e4cbd96897ac1409537b1ec`. Cale source references below are relative to [research/qwen4_35b_lab](https://github.com/ParkingSoman/Cale_Experimentation/tree/fd44f82b5cf8084b1e4cbd96897ac1409537b1ec/research/qwen4_35b_lab), with Python probe paths under `geometry_canvas/` unless specified.

## Law 5 · Stage A → B

### A · Remove the labels

Let $h$ be the residual before attention injection, $a=\Delta h_{\rm attn}$ the injected write, and $u_t=H(h+ta)$ the downstream input including mixing and normalization. For $t=0,1$ evaluate the same function. Cale’s “bookmark” is the write or its constituent heads. “Parents” are routed experts, “children” their intermediate coordinates. PLE supplies a separate token-conditioned embedding input. Disabling that pathway throughout the model changes the trajectory independently of the local $t=0$ probe.

With $s=\mathrm{SiLU}$, write $z_e(u)=s(G_eu)\odot V_eu$ and
$$F(u)=S(u)+\sum_e p_e(u)D_ez_e(u).$$
$S$ is the shared path and $p$ contains top-8 routing weights scattered into 256 entries. For $y_e=D_ez_e$, the exact finite split is
$$\Delta F=\Delta S+\sum_e[(p_{e1}-p_{e0})y_{e0}+p_{e1}(y_{e1}-y_{e0})].$$
This identity separates routing from within-expert changes under one endpoint convention. It does not imply either study measured every summand.

### B · Compare what was actually measured

* **Identical intervention.** Cale recomputes $H$ with and without the current injection, reroutes both inputs, and compares activations on normally selected expert-token pairs. Its dependency statistic is $E|z_1-z_0|/(E|z_1|+E|z_0|+10^{-6})$, with an analogous router score. Direction is lost. See `boundary/stage_and_probe_qwen4.py:1039–1045,1100–1109,1127–1129,1148–1159,1177–1189`.
* **Signed response.** [interp#35](https://github.com/Moissanite-Labs/interp/pull/35), Dec 21, `a5b6befb98287c6eb74bf943ccd5079a815ddb18`, `mechanistic_tomography/swiglu_damper.py:7–25,57–65`. W6-B/W7-A measure $a^T[f(h+a)-f(h)]/\|a\|^2$ in aligned coordinates. Negative gain means opposition along the write. W7-B separates gate and value. At fixed upstream normalization and expert membership the expert derivative along $d$ is
$$D[(s'(Gu)\odot Gd)\odot Vu+s(Gu)\odot Vd].$$
  For a finite step the product difference is exactly $\Delta s\odot\bar v+\bar s\odot\Delta v$ using endpoint averages. A local derivative alone cannot cross a top-k discontinuity.
* **Causal channel tests.** [interp#36](https://github.com/Moissanite-Labs/interp/pull/36), Dec 21, `50e3e681bdb50041d6a03d870d86503bfa8290cc` per `local_prs.tsv`. Local study snapshot `2893637`, `swiglu-circuit-map/README.md:3–11` and `RECEIPT_W17A_PEEL9.md:2–7,12`. Peel 7 probes readout and value inversion, 8 tests layer-26 synergy against energy controls, 9 freezes layer-27 values. Qwen2.5 base/instruct forward successes rose 30→63 and 48→75 on 150 swaps from 25 prompts. Static top-64 gave 33 and 48. A value intervention can help even when a compact static subset fails.
* **Same architecture, different perturbation.** [quant#185](https://github.com/Moissanite-Labs/quant/pull/185), Dec 14, `f28b714ed2c677724916197a3927a6f1d0415dc8`, `quant185.md:5–15,29–30,66–72`. Qwen4-35B-A3B has 30 `linear_attention` + 10 `full_attention` layers (the study calls the latter indexed). With BF16 routers, Joint1b × 4/6 → full-MoE USWS-MLP raised any-flip from 47.50% to 52.46% and cut TubeGuard 10% trajectory survival from 40.62% to 18.75% despite improved perplexity. TubeGuard escalates uncertain token decisions. USWS filters weights. Neither applies Cale’s masks.
* **Exact boundary.** [quant#199](https://github.com/Moissanite-Labs/quant/pull/199), Dec 21, `af72a358da2d37c822e8e6c849ecade7c73a7d75`, `quant199.py:1–5,73–116,293`. At fixed input $u$, independent row boxes give widths $b_i=\sum_m |u_m|r_{im}$ and first cut $\min_{i\in K,j\notin K}(l_i-l_j)/(b_i+b_j)$ over positive denominators, with index tie-breaking. Capacity assignment is separate. Forced deletion sets logits to $-\infty$ and changing hidden states violate the fixed-input premise.

**Pass 1 arithmetic.** `verification.txt` and `verify.py` compare `../lpi206_ml_campaign/{w6b,w7a,w7b,w17a}_results.json`. Over 10,432 token-calls the W6-B/W7-A maximum gain gap was 1.0142535922241791e-7. W7-B closure checks are distinct from that agreement.

|Model|Calls|Mean direct gain|Max finite residual|Max derivative residual|
|---|---:|---:|---:|---:|
|qwen05|16|−0.402749|1.1102230246251565e-16|1.1102230246251565e-16|
|smollm2|22|−0.233857|8.326672684688674e-17|1.1102230246251565e-16|
|hone|8|−0.022911|1.3877787807814457e-17|6.938893903907228e-18|

W17-A’s SHA-256 matches its receipt. The split checks cover W7-B. Pass 1 checked saved outputs without replaying inference.

## Law 4 · What failed on Half B

`modal_qwen4.py:200–238` separates Half-A selection from Half-B evaluation. `out/stage1_qwen4_baseline_and_ple.json`, `out/stage2_qwen4_end2end_half_b_results.json` and `out/locked_qwen4_bookmark_core_manifest.json` agree on the PLE-off baseline and applicable lock labels as checked in Pass 1. Nine rings × 20 first-token items. REAS covers five rings only.

|Arm|Wins /180|REAS|Estimated B|REAS mean margin|
|---|---:|---:|---:|---:|
|Teacher with PLE|150|.83|≈55.51|5.0531|
|Core_0_NoPLE_35B|111|.61|35.03|.9875|
|Diag_A, 87.5% heads|84|.46|34.87|−.8794|
|Diag_B, 50% experts|60|.42|18.93|−.7288|
|Diag_C, 50% coordinates|70|.45|18.93|−.2644|
|Core_2_Coupled_50p_50c|11|.11|10.60|−3.4391|
|Control_Random_Matched|0|.00|10.60|−5.2152|

**The coupled arm changes four things.** It retains a quarter of routed expert-coordinate slots, 75% of shared channels and nominally 93.75% of heads. A uses a different head fraction. The random arm matches counts with seed 0. See `bookmark_parent_child_core.py:254–318,346–361` and `sealed_exam/run_qwen4_end2end_eval.py:50–93,120–166`. Core_2 saves 69.74% of PLE-off estimated mass but loses 100 wins. Its 11-win edge over one random mask gives limited evidence of useful ranking.

**Why losses can compound.** Excluding experts forces replacement and reweighting. Each replacement also loses half its coordinates. Across layers the changed residual can reverse a surviving selected/outside pair when $(R_i-R_j)\delta u<-(l_i-l_j)$. A gate changes sign when $g(g+G\delta u)<0$, reversing its SiLU sign. Even without a crossing, simultaneous gate and value changes contribute $\Delta s\odot\Delta v$ beyond the two baseline terms. Loss of cancellation can then push a correct-token margin below zero. Neither event frequency nor causal contribution was measured here. B and Core_2 retain similar natural routing weight (.7886 vs .7843), so that statistic alone misses the failure.

An additive wins prediction is $60+70-111=19$, eight above observed. Independent survival relative to Core_0 gives $60\times70/111≈37.8$ under restrictive assumptions. Neither identifies interaction. Extra masks, lower mass, thresholded wins and possible item recoveries confound both comparisons.

## SOP-22 · Two falsifiable tests

1. **Isolate coupling.** Lock the same Half-A rankings. Run the 2×2 expert/channel factorial at 100% heads and shared channels, then repeat at Core_2 settings. Use paired correct-token margins on fresh held-out items. Estimate $M_{11}-M_{10}-M_{01}+M_{00}$ with 1 denoting pruning. A negative paired 95% bootstrap interval in the first grid supports excess joint damage. An interval wholly at or above zero rejects it. Compare grids to quantify auxiliary cuts.
2. **Separate rerouting from gate changes.** Cache Core_0 states on identical prefixes. Compare live Core_2 against replay of baseline logits restricted to retained experts, restoration of baseline gate signs at current magnitudes for matched coordinates, and both. Include equal-count random sign edits and a value-freeze control. Log forced exclusions separately from surviving-pair reversals and stratify by baseline routing gap. Predict larger paired margin rescue on small-gap and sign-crossing items than matched controls. No excess rescue in either stratum weakens both explanations.

## SOP-9 · Branches and PRs

`branches.json`, `pulls.json`, `relations.tsv` and `history.tsv` show 29 branches, zero PRs in the snapshot. Top siblings by experimental relevance follow. Counts are target-only / sibling-only commits.

1. `feat/reasoning-core-track` (101/0) traces the 25–87.5% lookup-routed sweep.
2. `feat/unified-whole-tree` (84/0) connects the Qwen3.5-2B map to the MoE scaling plan.
3. `feat/kimi-tree-geometry-core` (81/18) supplies a divergent 93-layer blind atlas for transfer checks.

`feat/recursive-subtree-microscope` (64/0) adds 112-expert inspection. `audit/agent-text-pruning` (316/228) is the separate ablation-guard branch. Ancestors do not count as independent replications.

## SOP-10 · Author graph

Of 12 public repositories in `author.json`, three offer concrete controls. **crakbox-notes** tests a one-head edit on 300 fresh sums (61%→82%) with 13 collateral tasks. Transfer the holdout design. **axiya-model-fixes** separates Gemma PLE scale from device read errors. Check embedding scale and numerical parity before attribution. **anima** locks predictions and gates before testing. Adopt that protocol for rescue experiments. See their local Markdown openings, lines 1–7. None independently replicates this Qwen4 result.

## SOP-19 · Cross-pillar check and retroactive decision

`interpose_hits.json` flags **1/7** pillars. Optimization/quantization (SiliQuant/Weft) scored 3 on masks, prune and sparse. S77, S31, S67 and S175d are archive leads. Architecture/silicon, biology, history, physical engineering, pure math and verification scored zero. Deduplicated retrieval produced P508 (batch), P642 (MoEZip), P588 (Strata), P557 (reread credit) and P553 (CMPQ). All require operator proof. Cache compression, tiered precision and shared vocabulary do not establish the paired write test.

`quant_adjacent.tsv` adds **#161** (`63b49008`, Qwen4 router pinning), **#170** (`a068fd20`, Qwen4 Strike E) and **#193** (`ef505d92`, asymmetric router reversal). #163 and #172 offer Gemma router/USWS controls, #169 looped MoE and #176/#179 Schmitt studies. These are title-level leads with no dates in the extract. #185 lines 7–10 also identify siliquant#181–183 as component predecessors.

**NEEDS_SAVANT15_RETRO_CHECK: NO.** The Dec 14–21 evidence answers the similarity question directly. No extracted lead specifically points to a missing earlier four-mask Half-B run. Skip the paid 4M-context sweep. Reopen only if Raz recalls a prior locked pruning scorecard or a run identifier beyond these studies. This targeted pass cannot exclude unindexed transcripts.
