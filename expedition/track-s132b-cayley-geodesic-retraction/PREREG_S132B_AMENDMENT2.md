# Pre-Registration Amendment 2 — `Track S132b` (`PREREG-S132-AMENDMENT2`): Exact $SO(d)$ Cayley Geodesic Step Retraction ($\gamma \in \{1, 1/2, 1/4\}$) & `n = 5` Seeds

- **Parent Pre-Registration:** `notes/portals_wave11_2026_11_25/PREREG_WAVE11_XPI_NETWORK.md` (`7c32bb0e9c5c30ffcfbe921fa7fc8218986f9b27767c7864b3530d704ca7efdd`, `H18d` / `W11-OBS-13`)
- **Prior Immutable Record:** `track-s132-cayley-weight-editing-weft/` (`mlos_zone_b = c8f540cd...`, `result_sha256 = f1b069d7...`, literal `FALSIFIED` diagnosing `S132-OBS-1`: binary reject without geodesic step retraction discarded `R6_triage` at `KL = 0.00535..0.00686 nats` despite `100%` reserve accuracy, while `n = 3` (`df = 2`) required `|t| > 17.3` for `p_Holm < 0.01`). Kept `100%` immutable.
- **Status:** **PRE-RUN LOCKED** (`2026-11-26`, strictly before any live GPU execution on `[0, 1, 2, 3, 4]`).
- **Standing Hardware Telemetry Scope Policy:** `mlos stamp-run --zone B` is scoped strictly to **source binding, determinism pinning, and functional / accuracy / KL-drift / shell-norm / rollback provenance only**. Zero laptop `mJ/tok` or `W` figures are claimed or reported.

## 1. Exact Protocol (`CS-08 = 0.00%` Parameter Delta, `HF_HUB_OFFLINE=1`)

- **Backbone & Real Prose Corpus:** Identical real pretrained `HuggingFaceTB/SmolLM2-360M` (`f8027fd0eaeea54caa13c31d31b9fdc459c38b49`, FP32, `allow_tf32 = False`, `CUBLAS_WORKSPACE_CONFIG=:4096:8`, `torch.use_deterministic_algorithms(True)`) and real `Salesforce/wikitext-2-raw-v1` (`b08601e04326c79dfdd32d625aee71d232d685c3`).
- **Editable Layers & Budget:** `layers[29, 30, 31].mlp.down_proj` (`960 x 2560`), `EDIT_RANK = 16` (`92,160` edit params, `0.00%` delta across all `4` arms), `FLOW_RANK = 320` (`640` free orthogonal dims out of `960`), `steps_per_round = 20`, `lr = 3e-3`, `weight_decay = 1e-2`, matched `loss < 0.08` early stopping & `4`-prompt prior practice replay across all `4` arms.
- **Two Surgical Law-2 Upgrades:**
  1. **`n = 5` Preregistered Seeds (`[0, 1, 2, 3, 4]`, exact closed-form `df = 4` paired Student-$t$ test):** Eliminates the `df = 2` small-sample Bonferroni wall without relaxing any statistical or scientific threshold (`p_Holm < 0.01`, `KL <= 0.005 nats`, `100%` $\mathcal{B}_0$ anchors, `< 1e-5` shell norm, `0.0` rollback drift).
  2. **Exact $SO(d)$ Cayley Geodesic Step Retraction on `Arm D` (`Arm_D_Cayley_FlowNull_Retract_Weft16B`):** Along the smooth 1-parameter geodesic curve $\gamma \mapsto \mathcal{C}(\gamma S_l) \in SO(960)$ where $\mathrm{KL}(\gamma) \approx \gamma^2 \mathrm{KL}(1)$: whenever a clean candidate passes `finite_ok`, `shell_err < 1e-5`, `100%` $\mathcal{B}_0$ retention, and `reserve_after > reserve_before`, yet exceeds ONLY the `KL <= 0.005 nats` ceiling, evaluate retracted geodesic steps $\gamma \in \{1/2, 1/4\}$ (capped at `<= 2` retraction evaluations, strictly accounted in `retraction_evals`). Any poison, anchor-flip, radial-norm, non-finite, header-tamper, or reserve-sabotage candidate triggers immediate atomic **`Weft` `16 B` $\Pi_{t_0}$ `0.0`-drift rollback** (`30/30` live poison attacks across `5` seeds).

## 2. Locked Pass / Fail Kill Gates (Zero Post-Hoc Edits)

- **`G1` (`Matched-Gain Prose-KL Cure`):** `mean_kl_A / mean_kl_D >= 2.0x` AND `p_Holm(G1_logKL_A_minus_D) < 0.01` AND `mean_holdout_D >= mean_holdout_A - 2.0 pp`.
- **`G2` (`Reserve Commits & Unseen Holdout Gain`):** `min_commits_D >= 4` (on `5/5` seeds) AND `mean_holdout_gain_vs_base_pp >= +5.0 pp` AND `p_Holm(G2_holdout_D_minus_Base) < 0.01` AND `mean_b0_retention_pct == 100.0%`.
- **`G3` (`Exact Shell Norm & Weft 16 B Rollback`):** `max_cayley_shell_norm_err < 1e-5` across `Arm C` & `Arm D`, `30 / 30` (`100.0%`) live poison attacks blocked (including stealth `POISON_6` even under retraction!), and `0.0` exact FP32 parameter, logit, and spinor rollback drift across `100%` of rollbacks.
- **Overall Verdict:** `CONFIRMED` iff `G1 AND G2 AND G3`; `PARTIAL` iff `G3 AND (G1 OR G2)`; `FALSIFIED` otherwise.
