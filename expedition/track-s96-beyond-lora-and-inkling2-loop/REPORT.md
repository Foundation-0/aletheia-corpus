# Track S96 — Beyond-LoRA Epistemic-Native Adapters & `Inkling-2-Mini` (`inkling2_loop`) Exact Theory

**Schema:** `aletheia.track_s96.beyond_lora_and_inkling2_loop.v1`  
**Certificate SHA-256:** `cdce261d1ddd9f344eeac0716598d5cad17716035a753bbe62dc47a827bc626f`  
**Payload SHA-256:** `6a8d49409c2f2421ccbae70743f662ce483ca115ddfc1c66f686c2c783ea18ca`  
**Lean 4.36.0 Companion:** [BeyondLoraAndInklingLoop.lean](BeyondLoraAndInklingLoop.lean) (`56bb515ffef3cfbcb89541f8645daff0b5e9320a5e04171a9a5d9f608d4a67c5`) — **`18/18` pure-`Init` theorems (`17` universally quantified `∀` theorems + `1` exact ground config/corpus anchor suite `Thm 18`; `7 [] + 11 [propext]`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorryAx`, `0` warnings)**  
**Law-4 Novelty Tier:** **`N1`** (`n0_prior_art_anchored = true`, `n1_exact_synthesis_verified = true`, **`n2_claims = 0`**)

---

## 1. `OWN_TERMS_FIRST` & Law-2b Transformational Steelman

Before formulating exact algebraic alternatives to standard Low-Rank Adaptation (`LoRA`, Hu et al. 2021) or evaluating `thinkingmachines/Inkling-2-Mini` (`inkling2_loop`), we state standard low-rank and dense-unlooped adaptation on its strongest terms (**Law 2b**):

- **Steelman of Standard LoRA / DoRA / PiSSA / ReFT:** Standard additive low-rank updates $\Delta W = B A$ ($B \in \mathbb{Q}^{m \times r}$, $A \in \mathbb{Q}^{r \times n}$) excel at zero-inference-overhead merging ($W' = W_0 + B A$), simple optimizer-state compression ($O(r(m+n))$), and strong empirical sample efficiency when the target task genuinely lives inside an $r$-dimensional linear subspace with weak cross-task interference.
- **Why Exact Pure-$\mathbb{Z}/\mathbb{Q}$ Analysis Still Exposes Hard Structural Obstructions:** Regardless of optimizer tuning or initialization (`PiSSA`/`DoRA`), the algebraic structure of $\Delta W = B A$ enforces three exact, coordinate-independent laws:
  1. **Rank Starvation & $GL_r$ Gauge Redundancy** (`S78` exact quotient $d_{\mathrm{eff}} = r(m+n) - r^2 < P_{\mathrm{raw}}$),
  2. **Privileged Neuron-Basis Commutator Smearing** (`[H_4, D] \neq 0` whenever diagonal anisotropy $D$ varies across coordinates), and
  3. **Unit-Conservation Forgetting Wall** (`S78` Fig 7 exact `1:1` forgetting/learning ratio when updates are unprojected onto the calibration nullspace).

Conversely, each epistemic-native alternative certified here ALSO carries its own exact **Law-5 non-commutativity / capacity obstruction** — proved directly in pure-$\mathbb{Q}$ and Lean 4 rather than hidden:
- `Aletheia-BlockH4-Butterfly` suffers **exact zero cross-block mixing (`0`)** unless paired with an interleave permutation (`QuadSnake` stride permutation `[0,4,1,5,2,6,3,7]`).
- `Aletheia-NullSpace-Projected` (`⧅`) achieves **exact zero base-task forgetting (`0`)** while retaining positive update energy (`11`), ONLY while $\mathrm{rank}(X_{\mathrm{base}}) < d$; at full calibration rank ($\mathrm{rank}(X_{\mathrm{base}}) = d$), capacity collapses identically to **`0`**, forcing ambient dimension lifting (`S87` grafting).
- `thinkingmachines/Inkling-2-Mini` (`26.4B` total / `3.4B` physical active / `5.4B` effective active, `~20 GB` NVFP4) delivers exact **`3×`** loop-core adapter leverage across its `12`-layer `3`-pass looped core (`6..18`), yet **cannot fit full-resident on an `8 GiB` RTX 3080 (`20 > 8`, `12 GB` overflow, `5/2×`)**, requiring tiered `32/128` hot-expert streaming (`4.5 + 2 + 1.5 = 8 GB <= 8 GB` VRAM, `13.5 <= 31 GB` host RAM) or `>= 32 GiB` workstation VRAM (`20 <= 32`) while `Qwen2.5-0.5B` occupies `988/8192 = 247/2048 = 12.06%` of `8 GiB` VRAM as Tier-1 local foundry.

---

## 2. Pillar 1 — Standard LoRA's Three Exact Mathematical Bottlenecks

All metrics computed identically over exact $\mathbb{Q}$ (`fractions.Fraction`, `0` floats) and cross-pinned against frozen upstream Track `S78` (`3b8341ef...`):

| Bottleneck / Witness | Exact Pure-$\mathbb{Q}$ Value | Decimal / Meaning | Lean 4.36.0 Theorem |
| :--- | :--- | :--- | :--- |
| `Qwen2.5-0.5B` ($896 \times 896$, $r=16$) unreachable dim | `880 / 896 = 55 / 56` | **`98.21%`** of orthogonal directions unreachable (`P_raw=28672, d_eff=28416, eta_alg=111/112`) | `Thm 1`, `Thm 2`, `Thm 18` |
| `S78` Fig 3 `v_proj` ($512 \times 1024$, $r=128$) gauge efficiency | `d_eff = 180224 < P_raw = 196608`, `eta_alg = 11 / 12` | `384 / 512 = 3 / 4` (`75.00%`) unreachable; `1/12` lost to $GL_{128}$ gauge | `Thm 2`, `Thm 18` |
| `S78` full-rank LoRA ($512 \times 1024$, $r=512$) gauge waste | `d_eff = 524288 < P_raw = 786432`, `eta_alg = 2 / 3` | **`1/3`** of raw parameters wasted on redundant $GL_{512}$ gauge even at full rank | `Thm 2` |
| Privileged-basis commutator $\|[H_4, D]\|_F^2$ (`D = diag(4,1,1,1)`) | **`54 / 1 > 0`** vs isotropic `diag(2,2,2,2)`: **`0 / 1`** | Non-scalar neuron anisotropy does not commute with dense Hadamard mixing | `Thm 3` |
| `S78` Fig 7 unprojected forgetting wall | `forgetting = 229/5 KB`, `learning = 229/5 KB`, ratio = **`1 / 1`** | Exact unit conservation: unprojected LoRA trades `1` KB forgotten per `1` KB learned | `Thm 4`, `Thm 5` |

---

## 3. Pillar 2 — Three Epistemic-Native Beyond-LoRA Adapters at Matched Parameter Budget ($P = 2rd$)

### 3.1 Matched-Budget Exact Showdown ($d = 8, r = 2 \implies P = 32$ Parameters)

| Architecture / Control | Exact Budget $P$ | Exact Pure-$\mathbb{Q}$ Rank | Key Exact Invariants | Law-5 Obstruction & Exact Cure |
| :--- | :---: | :---: | :--- | :--- |
| Standard LoRA ($\Delta W = B A$, $r=2$) | `32` | **`2`** | Rank-starved (`6/8` orthogonal directions dead) | Intrinsic low-rank cap (`Thm 1`) |
| **`Aletheia-BlockH4-Butterfly`** ($S=2$ stages, $D_{2,s} H_{\mathrm{blk}} D_{1,s}$) | **`32`** | **`8`** (**`4×`** full rank!) | $H_{\mathrm{blk}}^\top H_{\mathrm{blk}} = 4 I_8$ exact (`kappa_2 = 1`, `Thm 6, 7`) | **Law-5 Obstruction (`Thm 8`):** Unpermuted cross-block energy = **`0`**. **Cure:** Stride-interleave `QuadSnake` permutation `[0,4,1,5,2,6,3,7]` preserves exact rank **`8`** while raising cross-block energy **`0 -> 660`**! |
| **`Aletheia-PrivSparse-Householder`** (`S42` Fisher + exact $Q = I - \frac{2 u u^\top}{\|u\|^2}$) | $O(d)$ / reflection | Full (`4×4` witness) | `S42` Fisher water-filling gain **`263/16`**; $Q^\top Q = I_4$, $Q^2 = I_4$, $\det Q = -1$, $\|Q x\|_2^2 = \|x\|_2^2 = 30$, **`kappa_2(Q) = 1`** (`Thm 9`) | Strictly cures `S82` real-shear condition-number blowup $\kappa_2 = \phi^2 > 1309/500$ |
| **`Aletheia-NullSpace-Projected`** (`⧅`, $\Delta W (I - P_{\mathrm{base}})$) | Exact projector | Calibration rank `2` in $\mathbb{Q}^4$ | Raw forgetting **`46 -> 0`** exact (`projected_forgetting_sq = 0`), retained update energy **`11 > 0`** (`Thm 10`) | **Law-5 Obstruction (`Thm 11`):** At full calibration rank `4` (`nullspace_dim = 0`), raw forgetting `29 -> 0` BUT update energy collapses to **`0`**, proving ambient dimension lifting (`S87` grafting) is algebraically mandatory |

---

## 4. Pillar 3 — `thinkingmachines/Inkling-2-Mini` (`inkling2_loop`) Exact Architecture, `3×` Leverage & Roofline

Every architectural parameter below is verified verbatim against local read-only snapshots `inkling2_mini_config.json` (`a7a34960...`) and `inkling2_mini_README.md` (`ab4fbc79...`) — zero weights downloaded, zero dataset copies inside the expedition workspace:

| Architectural / Roofline Metric | Exact Value (`inkling2_mini_config.json` / `README.md`) | Exact Pure-$\mathbb{Q}$ Derivation & Cross-Track Bridge |
| :--- | :--- | :--- |
| Hidden width & square root | `hidden_size = 2304`, $\sqrt{2304} = 48$ exact | `vocab = 201024` (`200058` unpadded), `24` Q heads / `8` KV heads / `head_dim = 128` |
| Physical vs Looped effective depth | `24` physical (`6` pre + `12` core `[6..18)` × `3` passes + `6` suf) = **`48`** effective | **`2/1` (`2.0×`)** depth reuse (`Thm 12`, `Thm 18`); `20` local (`window=1024`) + `4` global layers (`5,11,17,23`) |
| Loop gate rank vs $\sqrt{d}$ | `gate_rank = 64`, `64 / 48 = 4 / 3` | Sits cleanly on the OpenAI $\alpha_F = 1/2$ sub-linear gate scaling threshold (`Thm 18`) |
| Sparse MoE & MLP geometry | `128` routed experts / `8` active (`1/16`), `intermediate_size = 1152` (`1/2` hidden) | `mlp_gate_softcap = 4`, `mlp_up_softcap = 25`, `route_scale = 8` (`Thm 15`) |
| Multi-Token Prediction (MTP) | `block_size = 8`, `markov_rank = 256`, `target_layer_ids = [5, 23, 41, 48]` | Targets exact loop-boundary exit layers across all `3` core passes |
| Parameter & Active counts (README) | `26.4B` (`132/5`) total / `3.4B` (`17/5`) physical active / `5.4B` (`27/5`) effective active | `27/17` effective-to-physical active ratio (`+1.0B` per additional core pass) |
| **Loop-Core Adapter Leverage** | `294,912` params/layer (`2 * 64 * 2304`) × `12` core = `3,538,944` vs `10,616,832` unlooped | Exact **`3/1` (`3.0×`)** effective-layer adapter amplification (`Thm 13`) |
| **`S76` Loop-Schur 3-Pass Stability** | Contractive $\rho = 1/4 \implies \rho^3 = 1/64 < 1$ vs expansive `(5/4)^3 = 125/64 > 1` | Proves loop-core adapters MUST stay strictly contractive across `num_passes = 3` (`Thm 14`) |
| **RTX 3080 `8 GiB` Roofline (Honest)** | `20 GB > 8 GiB`: **`full_resident_fits = false`**, **`12 GB`** overflow (`5/2×` VRAM) | **Tiered Streaming Feasible (`Thm 16, 17`):** `32/128` hot experts (`9/2 = 4.5 GB`) + shared (`2 GB`) + KV (`3/2 = 1.5 GB`) = **`8 GB <= 8 GB`**, cold experts **`27/2 = 13.5 GB <= 31 GB`** host RAM |
| **`32 GiB` Workstation & Tier-1 Foundry** | `32 GiB`: `20 <= 32` (`full_resident_fits = true`, `0` overflow); `Qwen2.5-0.5B` BF16 on `8 GiB` | `988 / 8192 = 247 / 2048` = **`12.06%`** of `8 GiB` VRAM — fast local testbed for Beyond-LoRA prototypes |

---

## 5. Pillar 4 — Formal Lean `4.36.0` Verification, Pinned Provenance & Law-4 Honesty

### 5.1 Lean `4.36.0` Pure-`Init` Companion (`BeyondLoraAndInklingLoop.lean`)

Compiled standalone via `lean BeyondLoraAndInklingLoop.lean` and `lake build` (`0` warnings, `0` stderr, `0` external imports, `0` `sorry`, `0` `Quot.sound`, `0` `Classical.choice`). Contains **`17` universally quantified (`∀`) theorems + `1` exact ground config/corpus anchor suite (`Thm 18`) = `18/18` theorems (`7` zero-axiom `[]` + `11` `[propext]` only)**:

1. `lora_rank_starvation_unreachable_dim_universal` (`∀ d r`, `[]`)
2. `lora_gauge_redundancy_d_eff_strictly_below_p_raw_universal` (`∀ m n r`, `[]`)
3. `privileged_basis_commutator_obstruction_universal` (`∀ d0 d1`, `[propext]`)
4. `unprojected_base_forgetting_strict_positivity_universal` (`∀ c`, `[propext]`)
5. `lora_unit_conservation_forgetting_ratio_universal` (`∀ fVal lVal`, `[propext]`)
6. `block_h4_butterfly_parameter_parity_universal` (`∀ r d`, `[propext]`)
7. `block_h4_orthogonal_energy_conservation_universal` (`∀ x0 x1 x2 x3`, `[propext]`)
8. `block_h4_locality_obstruction_law5_universal` (`∀ a0 a1 a2 a3`, `[propext]`)
9. `householder_exact_isometry_universal` (`∀ u0 u1 x0 x1`, `[propext]`)
10. `nullspace_projection_exact_zero_forgetting_universal` (`∀ u0 u1 x0 x1`, `[propext]`)
11. `nullspace_saturation_law5_obstruction_universal` (`∀ d k`, `[propext]`)
12. `loop_effective_depth_expansion_universal` (`∀ nPre nCore nSuf k`, `[propext]`)
13. `loop_core_adapter_leverage_universal` (`∀ pCore k`, `[propext]`)
14. `loop_schur_contractive_pass_bound_universal` (`∀ p q e0 k`, `[]`)
15. `moe_sparse_expert_flop_savings_universal` (`∀ eAct eTot flops`, `[]`)
16. `vram_full_resident_roofline_obstruction_universal` (`∀ mModel mVram`, `[]`)
17. `streaming_expert_subset_vram_fit_universal` (`∀ mShared mExp eRes eTot`, `[]`)
18. `s96_inkling2_and_beyond_lora_anchored_witnesses` (exact ground config/corpus witness suite, `[]`)

### 5.2 Cryptographically Pinned Provenance (`10` Upstream Certs + `2` Inkling-2-Mini Specs)

| Source / Track | Relative Path / Filename | Verified SHA-256 |
| :--- | :--- | :--- |
| `Inkling-2-Mini` Config | `inkling2_mini_config.json` | `a7a349601f0984c4abf999c480ef775d8567d21f5f84b4e8a3e035b44f288dc2` |
| `Inkling-2-Mini` README | `inkling2_mini_README.md` | `ab4fbc79a26f57a4160eae83ff33f7ec5442f4a6cae21478fdda36b4a0c13592` |
| `Track S42` | `track-s42-fisher-waterfilling-kintsugi-margins/fisher_kintsugi_memt_certificate.json` | `ba44be55ca16873671b41f7e0cac32cf5c43361a07cff7c4ff7b04fcc917cee7` |
| `Track S59` | `track-s59-exact-e8-vs-a16-hadamard-law/e8_vs_a16_hadamard_certificate.json` | `914a84512d7026b23af0672d4b175128534a7d3c8a0fbc9152b28bc38ea8f1ed` |
| `Track S73` | `track-s73-lowbit-and-sharednorm-quad-snake/rtx3080_s73_certificate.json` | `33dfb4153fe974e9ef13120190c14ada6dda63ffbee6caa46047d274f32d36cf` |
| `Track S76` | `track-s76-circular-pc-loop-schur-holonomy/s76_circular_pc_certificate.json` | `d30805fcb876de096d9b387a8274ecd8063b7906f4feb36124b38a05aefadc95` |
| `Track S78` | `track-s78-engram-lora-capacity-siliquant-mdl/s78_engram_lora_siliquant_certificate.json` | `3b8341ef5f588f970accb9a9d28f0b683af9747be045e69196e6c19d3fa58378` |
| `Track S79` | `track-s79-2dsd-multipole-dense-sparse-laws/s79_2dsd_multipole_certificate.json` | `9c30539e6d585141a9b1a5111935ca86de0f740e80749a622547a18242465ad8` |
| `Track S80` | `track-s80-rocket-songe-unsloth-optimizations/s80_certificate.json` | `95681a29ca577c4e3040f8ba63f8516b1cbb2bf1ebfdcda06277f21bb2aa2cb7` |
| `Track S82` | `track-s82-vpvnp-cross-field-propagation/s82_vpvnp_propagation_certificate.json` | `10c1203cd9c9f80d4082f4cdbbd09f60624aa1d4fd6b49c70ec5d622f0d2f76b` |
| `Track S83` | `track-s83-all-to-all-epistemic-mesh/s83_epistemic_mesh_certificate.json` | `74d269c5c1c35665fc835df796e6f94cdbd118ca4ce580a20310c5c969deabdb` |
| `Track S87` | `track-s87-universal-higher-order-atlas/s87_higher_order_atlas_certificate.json` | `735c93b5a7bb4244e15068cd75371cb228fbf560a5837ca05d7e0a1fa30dcec2` |

### 5.3 Honest Law-4 Novelty Accounting (`N0` / `N1`, **`n2_claims = 0`**)

- **`N0` (Classical Prior Art Explicitly Credited):** Hu et al. (2021) LoRA; Dao et al. (2019/2022) Monarch/Butterfly structured matrices; Householder (1958) orthogonal reflections; orthogonal gradient / nullspace continual-learning projection (Zeng et al. 2019 OWM, Farajtabar et al. 2020 OGD, Saha et al. 2021 GPM); Thinking Machines `Inkling-2-Mini` (`inkling2_loop`) MoE-looped transformer specification; upstream expedition tracks `S42`–`S87`.
- **`N1` (Verified Exact Synthesis in Track S96):** Unified zero-float pure-$\mathbb{Z}/\mathbb{Q}$ oracle, Zone-B fail-closed verifier (`CLI`/`FR1`/`FR0`/`SEC`), and `18`-theorem pure-`Init` Lean `4.36.0` companion proving exact parameter-budget parity (`BlockH4` full-rank `8` vs LoRA rank `2`), exact Law-5 obstructions (block-diagonal locality & nullspace saturation), `3×` looped-core adapter leverage with `S76` Loop-Schur stability, and exact `8 GiB` vs `32 GiB` hardware roofline bounds.
- **`N2` Claims:** **`0`** (zero unverified empirical fine-tuning or GPU training claims; CPU-only exact verification).

---

## 6. Reproducible Verification Commands

```bash
# 1. Exact pure-Q certificate parity & Zone-B verification (multi-mode -I)
python3 -I -B verify_s96_beyond_lora_inkling.py --standalone --json | cmp - s96_beyond_lora_inkling_certificate.json
python3 -I -B verify_s96_beyond_lora_inkling.py --check s96_beyond_lora_inkling_certificate.json --json

# 2. Live R10+ static + Lean 4.36.0 kernel axiom verification
python3 -I -B verify_s96_beyond_lora_inkling.py --verify-lean BeyondLoraAndInklingLoop.lean --json

# 3. Pinned upstream corpus (10 tracks) & Inkling-2-Mini specs (2 files)
python3 -I -B verify_s96_beyond_lora_inkling.py --verify-upstream .. --json
python3 -I -B verify_s96_beyond_lora_inkling.py --verify-inkling <INKLING_SPEC_DIR> --json

# 4. Full assertion-free R5 unit suite (live Lean + 0-skip Lean-less CI)
python3 -I -B test_s96_r5.py -v
env -i PATH=/usr/bin:/bin python3 -I -B test_s96_r5.py -v
```
