# Pre-Registration Run Lock — `Track S132` (`EXP-Q26d` / `H18d`): Geometric Cayley Tangent Weight Editing vs. Additive $\Delta W$ + `Weft` `16 B` $\Pi_{t_0}$ Rollback

- **Parent Pre-Registration:** `notes/portals_wave11_2026_11_25/PREREG_WAVE11_XPI_NETWORK.md` (`SHA-256 = 7c32bb0e9c5c30ffcfbe921fa7fc8218986f9b27767c7864b3530d704ca7efdd`, `H18d` / `W11-OBS-13`)
- **Status:** **PRE-RUN LOCKED** (`2026-11-26`, strictly before any live execution on preregistered seeds `[0, 1, 2]`)
- **Standing Hardware Telemetry Scope Policy:** `mlos stamp-run --zone B` is scoped strictly to **source binding, determinism pinning, and functional / accuracy / KL-drift / rollback provenance only**. No laptop `mJ/tok` or `W` power/energy telemetry is claimed or reported as a controlled result.

## 1. Real Pretrained Backbone & Disjoint Real Prose Corpus (`HF_HUB_OFFLINE=1`)

- **Backbone:** Pretrained `HuggingFaceTB/SmolLM2-360M` (`LlamaForCausalLM`, `32` layers, `d_model = 960`, `intermediate_size = 2560`, `vocab_size = 49152`, snapshot `f8027fd0eaeea54caa13c31d31b9fdc459c38b49`, FP32, `allow_tf32 = False`, `CUBLAS_WORKSPACE_CONFIG=:4096:8`, `torch.use_deterministic_algorithms(True)`).
- **Editable Projections (`CS-08` Matched Across All 4 Arms):** `model.layers[l].mlp.down_proj.weight` (`960 x 2560`) for `l in {29, 30, 31}`, parameterized by identical rank-`r = 16` factors `(U_l, V_l)` (`2 * 960 * 16 = 30,720` edit parameters per layer, `92,160` total across `3` layers, `0.00%` parameter delta across all `4` arms).
- **Real General Prose Corpus (`Salesforce/wikitext`, `wikitext-2-raw-v1`, snapshot `b08601e04326c79dfdd32d625aee71d232d685c3`):**
  - `H5` Flow Subspace Calibration (`U_flow`, top `r_flow = 384` eigenvectors per layer, leaving `576` orthogonal dimensions): `48` `validation` paragraphs (`val_rows[:48]`).
  - `B_0` Prose Anchor Set (`100` high-confidence `p_0 >= 0.90` next-token predictions): `24` disjoint `validation` paragraphs (`val_rows[48:72]`).
  - Disjoint Reserve Prose KL Set (`KL(p_0 || p_t)` in nats): `32` disjoint `test` paragraphs (`test_rows[:32]`).

## 2. Four Preregistered Arms + `Gen-0` Control (`3` Seeds `[0, 1, 2]`)

Across `6` cumulative specialist English reasoning rounds (`R1_phase`, `R2_parity`, `R3_logic`, `R4_compass`, `R5_chrono`, `R6_triage`), each split into completely disjoint `Practice` (`64` prompts), `Reserve` (`32` prompts), and `Sealed Holdout` (`64` prompts, `384` total unseen holdout prompts):
1. **`Arm_A_Naive_Additive_DeltaW`:** Unconstrained additive edit $W'_l = (I + U_l V_l^\top) W_l$.
2. **`Arm_B_Projected_Additive_FlowNull`:** Additive edit projected into low-prose-flow nullspace $W'_l = (I + P_{\perp,\mathrm{flow}}^{(l)} U_l V_l^\top P_{\perp,\mathrm{flow}}^{(l)}) W_l$ (no Cayley shell preservation).
3. **`Arm_C_Cayley_Tangent_Unprojected`:** Shell-norm-preserving Cayley rotation $W'_l = \mathcal{C}(U_l V_l^\top - V_l U_l^\top) W_l \in SO(960) \cdot W_l$ computed via exact FP64 rank-`2r` Woodbury formula without flow-nullspace projection.
4. **`Arm_D_Cayley_FlowNull_Weft16B` (Full `H18d`):** $W'_l = \mathcal{C}(P_{\perp,\mathrm{flow}}^{(l)}(U_l V_l^\top - V_l U_l^\top)P_{\perp,\mathrm{flow}}^{(l)}) W_l$ coupled with a frozen calibrated specialist editor (`editor_sha256_invariant = True`), cumulative reserve gate (`reserve_gain > 0`, `prose_KL <= 0.005 nats`, `100%` `B_0` anchor retention, `max_shell_err < 1e-5`), and atomic `Weft` `16 B` $\Pi_{t_0}$ holonomy rollback (`<4f` unit spinor, `UNIT_SPINOR_N2_TOL = 1/1024`, check-before-assign SHA-256 atomicity, verified against `6` live adversarial/poisoned edit classes per seed = `18` attacks).
5. **`Control_Gen0_Untrained`:** Untrained random `Gen-0` editor under the same rank budget & gate.

## 3. Locked Pass / Fail Decision Gates (`df = 2` Seed-Level Paired $t$-Tests + Holm–Bonferroni)

- **`G1` (`Prose-KL Drift Cure`):** `Arm D` achieves `>= 2.0x` lower cumulative `WikiText-2` test prose `KL(p_0, p_t)` drift than `Arm A` at matched or superior unseen holdout gain (`mean_kl_A / mean_kl_D >= 2.0`, `mean_holdout_D >= mean_holdout_A - 1.0 pp`, seed-level paired `t`-test on `log_kl_diff` or `kl_diff` with `p_Holm < 0.01`).
- **`G2` (`Reserve Commits & Unseen Holdout Gain`):** `Arm D` commits `>= 4/6` valid reserve rounds on every seed (`mean_commits >= 4.0`), achieves `>= +5.0 pp` mean unseen sealed-holdout accuracy gain over unedited `SmolLM2-360M` base (`p_Holm < 0.01`), and retains `100.0%` of `B_0` anchors (`0` regressions).
- **`G3` (`Exact Shell Norm & Weft 16 B Rollback`):** `max | ||W'x|| - ||Wx|| | < 1e-5` across all `Cayley` arms (`Arm C` and `Arm D`) on real activation probes, AND `0.0` exact FP32 parameter, logit, and spinor rollback drift across `100%` of rejected/adversarial edits (`18/18` poison attacks + any rejected valid rounds).
- **Overall Verdict:** `CONFIRMED` iff `G1 AND G2 AND G3`; `PARTIAL` iff `G3` and at least one of `{G1, G2}` passes; `FALSIFIED` otherwise.
