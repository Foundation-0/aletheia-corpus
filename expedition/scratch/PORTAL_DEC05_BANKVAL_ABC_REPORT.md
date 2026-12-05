# Portal Excavation, Interposition & Braid Report — Dec 05 Wave 2 (6 URLs, 4 Clusters)

**Target Portals:** Cluster C (`Miyamoto-Renya/ABC-RESEARCH`), Cluster D (`labs.datologyai.com/blog/generative-curriculum-learning` + `arXiv:2612.04319v1`), Cluster E (`zenodo.org/records/24842983` / `Atlasik/sun-polynomial-counterexample`), Cluster F (`RiddleHe` `bank_of_values` blog + `RiddleHe/nanochat@research/bank_of_values`)  
**Method Compliance:** Aletheia Laws 1–5, `SOP-9`, `SOP-10`, `SOP-12`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`, `SOP-22`/`22b`; `0` CAPTCHA/403 bypasses (all 6 URLs `HTTP 200`); `0` upstream bytes copied into `expedition/` (all external inspections quarantined read-only under `$HOME/.cache/portal_excavation_dec05/`); `0` edits to `cartography/operator_cards.json`.  
**Companion Deliverables:**
- Nested Link DAG (`SOP-18`, `SOP-9`, `SOP-10`): `scratch/LINK_DAG_DEC05_BANKVAL_ABC.json`
- Isolated Candidate Operator Cards (`OPERATOR_CARD_V2`, `TMP_BV_*`): `scratch/CARDS_PORTAL_DEC05_BANKVAL_ABC.json`
- Independent Exact-$\mathbb{Z}/\mathbb{Q}$ Verifier: `scratch/verify_portal_dec05_bankval_abc.py` (`3x -I` bit-exact stdout `sha256:546c3f13e4412981ff1fe06bb28517b183c06ded0c707fa068e8fa8988cc8930`, `payload_sha256:a47174934b0a22f1b3de5b97cf2882d12a5db51492eebd95e971803089b4d906`, `6/6` `R5` controls PASS, `aletheia audit-check PASS`)
- Turn-0 7-Pillar Interposition JSONs (`SOP-19`): `scratch/interpose_dec05_bankval_{abc,gcl,sunpoly,bov}.json`

---

## 1. Executive Verdicts & License-First Quarantine Matrix

| Cluster / Temp Card ID | Primary Sources | License & Quarantine (`Law 4`) | Novelty & Oracle Tag | Verdict | Core Operator / Primary Obstruction |
|---|---|---|---|---|---|
| **Cluster C** (`portal:TMP_BV_C_abc_cyclic_slab`) | `github.com/Miyamoto-Renya/ABC-RESEARCH` | **Apache-2.0** (`LICENSE` file verified; GH API `NOASSERTION`); RO external cache (`0` bytes in `expedition/`) | `N2` upstream (`UNCOMPILED_SOURCE`, remote CI failing) / `exact` finite-$\mathbb{Q}$ checks (`19/19` slab rank, `9/9` $Q_0$) | **PARTIAL_OBSTRUCTED** | Genuine elementary composite-modulus $Q_0$ + $\mathbb{F}_q$ cyclic-ideal Vandermonde slab + Fejér bucketing (`0` `sorry`/`admit`/`axiom` in `132` files), **BUT** `Lean Action CI` fails (`runs/47348669183`, `v4.37.0-rc1`), README `C^n` prose mismatches formal `(log(n+2))^(4n)`, and `W0=exp(40000)` (`>10^{17371}`) is strictly galactic (`CS-09`). |
| **Cluster D** (`portal:TMP_BV_D_datology_gcl`) | `labs.datologyai.com/blog/generative-curriculum-learning`, `arXiv:2612.04319v1` | **CC BY-NC-SA 4.0** (paper); read-only analysis | `N2` literature (`sampled` 3–6 seeds, `<=1.7B`/`10BT`) + `N1` `P443`/HALO/LoRA-K1 transfer | **PARTIAL_OBSTRUCTED** | Rubric-conditioned rewriting (`R_1..R_K`, `95/5` + `20%` Uniform Ending) yields `+5.7/+7.2 pp` (1BT) and `+3.5/+5.1 pp` (10BT) `pass@8` while reverse `G7->G1` drops `-2.5/-4.0 pp`. Scalar web scores (`length`/`zlib`/`PPL`/`PDPC`) hurt `DCLM` (`-7.8 pp`) and invert/miss grades (Spearman `0.02..0.60`); unverified above `1.7B` or dynamic schedules. |
| **Cluster E** (`portal:TMP_BV_E_zenodo_sunpoly`) | `zenodo.org/records/24842983` (`10.5281/zenodo.24842983`), `Atlasik/sun-polynomial-counterexample` | **CC-BY-4.0** (Zenodo); GitHub repo **unlicensed (`None`)**, quarantined RO | `N2` formal disproof (`PROVED_LEAN` `4.33.1`, `0 sorry`) + **`N1` tightening** (`exact` $\mathbb{Z}[x]$) | **VERIFIED** | $f=-(4x^2+x-1)^2$ makes $f+g^2=(g-h)(g+h)$ split into $(2x-1)(4x+3)$ or $(2x+1)(4x-1)$ at unit-cofactor cases via `evalRingHom 2`. We prove exact **`4\|a` 2-adic parity necessity** for quadratics AND an even tighter **degree-2 primitive** counterexample $f_1=-(15x+2)^2$ (`2h_1-1=3(10x+1)`, `2h_1+1=5(6x+1)`). |
| **Cluster F** (`portal:TMP_BV_F_riddlehe_bank_of_values`) | `riddlehe.github.io/blog/...`, `RiddleHe/nanochat@research/bank_of_values`, `bank-of-values.pdf` | **MIT** (`RiddleHe/nanochat`, fork of `karpathy/nanochat`); RO external cache | `N2` empirical (`780M` single-seed ClimbMix) + **`N1` architecture/KV correspondence** | **PARTIAL_OBSTRUCTED** | Replacing `W_V` with shared `RMSNorm(Emb)` in all 6 global full-attention layers (`SSSL`) collapses 12 heads to 1 Q/K head, cuts params `5.14%`, beats baseline BPB (`0.7240` vs `0.7244`, `+7.77%` tokens at `3.91e19` FLOPs), eliminates per-layer global V-cache (`23/96 = 23.96%` KV cut on MHA; `4x` global cut on `Gemma-4`-style `k_eq_v`), and converges on SWA/Global split + `sink_logit` with `SiliGemma-4`/`A3`. Blocked on pretrained hot-swap (`PRETRAINED_BASIS_GAP`) and SWA layers (`0.7264`). |

---

## 2. Outbound Link DAG, Branches (`SOP-9`), Author Graphs (`SOP-10`) & `SOP-23`

Full machine-readable depth `0 -> 1 -> 2` DAG is stored in `scratch/LINK_DAG_DEC05_BANKVAL_ABC.json`. Key findings:
1. **`Miyamoto-Renya/ABC-RESEARCH` (Cluster C):** `1` branch (`main`), `0` open PRs, `3` stars, `132` `.lean` files (`leanprover/lean4:v4.37.0-rc1`). CI history shows `Blueprint` green (`runs/47348669825`), while `Lean Action CI` failed on both `fde87899` (`54m`) and `799aa19f` (`86s`, `"limit lake build parallelism (-j 1) to prevent OOM"`). Author public GitHub graph (`11` repos): `LaplacesScissors` (`MIT`, `33★`), `aeon-crypto` (`MIT`, `3★`), `NCA_Simulator` (`MIT`, `3★`), `BCI-lang`/`carlos`/`loom`/`Sejong` (`Apache-2.0`). `0` HF repos.
2. **DatologyAI (`arXiv:2612.04319v1`, Cluster D):** Outbound links include `github.com/huggingface/math-verify` (`v0.9.0`), `huggingface.co/datasets/AI-MO/NuminaMath-1.5`, sibling Datology posts (`datasmith`, `finetuners-fallacy`, `follow-the-gradient`), and open-source data loader `datologyai/zephon` (`github.com/orgs/datologyai`, `15` public repos incl. `zephon`, `torchtitan-zephon`, `Megatron-LM-zephon`, `DatBench`, `luxical`, `evalchemy`, `XPretrain`, `datacomp`; `0` public HF repos).
3. **`Zenodo 24842983` / `Atlasik` (Cluster E):** `Atlasik/sun-polynomial-counterexample` (`1` branch `main`, `0` PRs, `license: None` — quarantined!) links to `oeis.org/A185636` (Zhi-Wei Sun's `arXiv:1211.1588`, `arXiv:1402.6641`) and `mathlib4@0df444a3`. Author graph (`4` repos): `open-math-agents` (`open-math-agents.vercel.app`, `license: None`).
4. **`RiddleHe/nanochat` (Cluster F):** `10` branches (`master`, `research/bank_of_values` [`17` ahead / `10` behind `master`, `261` changed files], `research/skip-ahead` [`10` ahead, patchscope/entity-relay ablations], `reasearch-looping`, `looping-perloop-muon`, `looping-step15-local`, `codex/*`), `5` open PRs (`#27`, `#26`, `#24` looping, `#16` Patchscope causal relay, `#11` TIS support). Notable public author repos (`RiddleHe`): `gpt-oss-alignment` (`125★`), `llm-interp` (`91★`), `kv-cache-os` (*Filesystem for kv cache*, unlicensed), `qwen3.cu` (*CUDA implementation of qwen3-30b-A3b-thinking*, `3★`, unlicensed), `flash-attention-deterministic` (`BSD-3-Clause`), `MoMento` (`MIT`); plus `9` public HF repos (including on-policy Qwen3-8B distillation from Qwen3-30B-A3B).
5. **`SOP-23` Upstream Opportunities:**
   - `RiddleHe/nanochat` (`MIT`): `SingleQKEmbeddingAttention` (`gpt_base_single_qk_embed_no_embed_norm.py:79-86`) still writes full `D`-wide `embedding_cache` into every simplified layer's uniform KV slot at inference; a clean PR/benchmark could add shared global embedding-cache indexing / `W_emb` lookup to realize the paper's `12.5%`–`23.96%` KV savings in live decoding (requires benchmark + `apros` before any upstream action).
   - `Miyamoto-Renya/ABC-RESEARCH` (`Apache-2.0`): Informational issue candidate noting `Lean Action CI` failure on `v4.37.0-rc1` and the `(log(n+2))^(4n)` discrepancy vs `README.md` `C^n` prose.

---

## 3. Stage A -> Stage B Exact-Operator Distillation & Cross-System Correspondence (`Laws 2–5`)

### <a id="cluster-c-abc-research"></a>3.1 Cluster C: `Miyamoto-Renya/ABC-RESEARCH` — Steelman & Forensic Audit
- **Steelman Verification (Honesty Check):** Inspecting all `132` `.lean` files (`$HOME/.cache/portal_excavation_dec05/abc-ro`) reveals **`0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, and `0` `unsafe`** outside comments (early grep hits were Korean docstrings saying `'sorry', 'admit' 0개`). In `CyclicIdealFatPointAndSingleLog3Abc.lean`, `rad130` is genuinely $\prod_{p \mid abc} p$, `W0 = exp 40000` and `C = 40000^2 * exp(40000) / log 2` are explicit universal constants independent of $(a,b,c)$.
- **Exact Operators (`Stage B`):**
  1. **Composite Modulus Extraction (`composite_modulus_Q0_bounds`):** For $d = \lfloor \log c / (2W) \rfloor$, $Q_0 = \prod_{p \mid c} p^{\lfloor v_p(c)/d \rfloor}$ satisfies $Q_0^d \mid c$ and $c \le Q_0^d \cdot \operatorname{rad}(abc)^d$, yielding $\log Q_0 \in [W, 3W]$ and bypassing single-prime bottlenecks. Verified on `9/9` exact-$\mathbb{Z}$ witness checks in `verify_portal_dec05_bankval_abc.py`.
  2. **Unit-Fiber & Fejér Prime-Band Clustering:** Pigeonhole over $(\mathbb{Z}/Q_0\mathbb{Z})^\times \times (\operatorname{Fin} s \to \operatorname{Fin} m)$ (`s = \omega(ab)`) plus a Fejér-kernel equidistributed prime $q \in [X/16+1, X]$ yields slab directions $v \in \mathbb{Z}^m$ with $v_i \equiv i \pmod m$ and tight exponent cancellation.
  3. **Cyclic-Ideal Slab Injectivity (`cyclic_ideal_slab_injectivity`):** Vanishing of `evalWeightRat` on `slabS m q v` forces zero polynomial over $\mathbb{F}_q$ via Taylor-shift ideals $(I_1, I_2)$, extracting a full-rank minor whose modular determinant gives `(log Q - t)/2 <= log B_max / D + t/(m+1) + 12(m+2)2^m`. Independently verified at `(m=2, q=3)`: exact-$\mathbb{Q}$ rank `19 == 19` basis functions over `182` slab points!
  4. **Cartesian Fat-Point $\sqrt{W\log W}$ Trade-Off (`cartesian_tuple_sqrt_log_abc_bound`):** Balances $W/m + C_2 m \ll \sqrt{W\log W}$ at $m \asymp \sqrt{W/\log W}$.
- **Forensic Obstructions (`Law 4`):**
  1. **Uncompiled Remote Status:** `Lean Action CI` currently fails (`v4.37.0-rc1`); local host holds Lean up to `v4.36.0` (`NO` full build run locally). Tagged `UNCOMPILED_SOURCE`.
  2. **Prose vs Theorem Mismatch:** `README.md` advertises `"single-exponential C^n dependence ... zero-n^n"`, whereas `c_exp_archimedean_n_log_baker` (`L4125`) and `c_exp_padic_n_log_baker` (`L6649`) contain `(Real.log ((n : ℝ) + 2)) ^ (4 * n)` (`exp(4n log log(n+2))`, super-exponential in $n$, strictly between $C^n$ and $n^n$).
  3. **Galactic Threshold (`CS-09`):** `W₀ = exp(40000) > 10^{17371}` (`log10(W0) > 200000000/11513 = 17371.66`); `NO_FORCED_BRIDGE` to finite silicon/quantization.

### <a id="cluster-d-generative-curriculum-learning"></a>3.2 Cluster D: DatologyAI Generative Curriculum Learning (`arXiv:2612.04319v1`)
- **Exact Operator (`Stage B`):** Fix ordered stage specifications $(R_1, \dots, R_K)$ (`K=7` K-12 math grades via `GPT-OSS-20B`; `K=4` Python parts via `DeepSeek-V4.1-Flash`), generate $y_{i,g} \sim p_\theta(y \mid x_i, R_g)$, and schedule batches with **95/5 active-stage mixing** (or **Uniform Ending**: `61,035/76,294 ≈ 80%` progressive $B_1 \to B_K$ followed by `20%` reserved uniform mix during LR decay).
- **Verified Empirical Signal & Diagnostic Power (`Tables 1, 2, 4, 5, 6`):**
  - On `Qwen3-1.7B`, forward `G1 -> G7` improves MATH-500 / GSM8K `pass@8` by **`+7.2 / +5.7 pp` (`1BT`)** and **`+5.1 / +3.5 pp` (`10BT`)**; `50/50` `Math-Synth + DCLM` keeps **`+5.2 pp`** on MATH-500 (`1BT`); `Code-Synth` (`0.72BT`) improves `MBPP Pro` `pass@20` **`+5.5 pp`** (`80/20`) / **`+4.2 pp`** (`95/5` linear).
  - **Directional Causality Control:** Reversing `G7 -> G1` drops below Uniform (`-2.5 pp` MATH-500 `95/5`, `-3.8 / -4.0 pp` `100/0` at 1.7B), whereas `Rev. comp. + inter.` still gains `+5.4 / +5.7 pp` (`Table 2`), exposing compression ordering as genre-clustering rather than progression. On `DCLM`, all score curricula hurt GSM8K (`-0.8` to `-7.8 pp`).
- **Exact Transfers (`N1`) & Firewalls (`Law 5`):**
  1. **`HALO` RL/SFT (`Gemma-4-31B-it` / `Muse-Glimmer-30B`, `OrthTriad` / `J_q-CISPO`):** Directly transfers as **rubric-rewritten progressive multi-turn safety/reasoning stages (`95/5` + `20%` Uniform Ending)** paired with a mandatory **reverse-order negative control (`B_K -> B_1`)** and **`Portal 455` hitchhiking monitor** (`Uniform Ending` anchors hidden safety subspace against `Q_hat` drift).
  2. **`Track 2B` `LoRA-K1` Recovery (`SiliQuant`):** **Conditional `N1` + explicit firewall:** `Table 1` (`DCLM`) predicts that naive `length`/`compression`/`PPL` reordering of general PTQ calibration text (WikiText-2/FineWeb) will **FAIL (`<= Uniform`)**. Any `LoRA-K1` curriculum must test **error-magnitude / rubric-structured stages (`95/5` + `20%` Uniform End)** against a **reverse (`B_K -> B_1`) control**!
  3. **`P443` DuoDiscover (`arXiv:2610.17184v1`):** `App. A.6` proves scalar proxies fail monotonicity against stage rubrics (`Spearman: 0.02–0.06` PPL, `0.21` PDPC, `0.35` zlib -> exact-$\mathbb{Q}$ stylized `Kendall-tau = 4/21 < 0.50`), motivating **`P443`'s noise-filtered Kendall-$\tau \ge 0.5$ yardstick gate** BEFORE full training + adding `GCL`'s **reverse-order control** to distinguish progression from topic clustering (`#1` new `braid_hypergraph` pair: `TMP_BV_D -> P443` at `176/5 = 35.200`).

### <a id="cluster-e-zenodo-24842983"></a>3.3 Cluster E: `Zenodo 24842983` (`SunPolynomial`) & `N1` Algebraic Tightening
- **Steelman Audit (`CC-BY-4.0` Archive):** `SunPolynomial.lean` (`61` lines, Lean `4.33.1`, `0 sorry`, `[propext, Classical.choice, Quot.sound]`) disproves Zhi-Wei Sun's conjecture (i) on OEIS `A185636` via $f(x) = -h(x)^2$ with $h(x) = 4x^2 + x - 1$:
  $$f + g^2 = (g - h)(g + h)$$
  Irreducibility in $\mathbb{Z}[x]$ requires one factor to be a unit $\pm 1$, reducing the cofactor up to sign to $2h - 1 = (2x-1)(4x+3)$ or $2h + 1 = (2x+1)(4x-1)$, ruled out by `evalRingHom 2` ($\{3, 11, 5, 7\}$ are non-units in $\mathbb{Z}$).
- **New `N1` Tightening & `SOP-16` Bridge (`verify_portal_dec05_bankval_abc.py`):**
  1. **2-Adic Quadratic Parity Obstruction (proved in exact $\mathbb{Z}$):** For ANY quadratic $h(x) = a x^2 + b x + c$, $2h \pm 1 = 2ax^2 + 2bx + (2c \pm 1)$ has even middle coefficient and odd constant term; splitting both forces odd constant factors $r,s$, hence equal leading-factor parities, hence $4 \mid 2a$ and when $a=2$ a square-difference $\Delta_--\Delta_+ = 2 \pmod 4$ impossibility (`verify_portal_dec05_bankval_abc.py` confirms `min a = 4` across `1 <= a <= 6`). Thus $a=4$ (`4x^2+x-1`) is minimal positive leading coefficient for quadratic $f=-h^2$!
  2. **Primitive Degree-2 Counterexample (`N1`):** Dropping the quadratic-$h$ assumption to linear $h_1(x) = 15x + 2$ yields $f_1(x) = -(15x+2)^2 = -225x^2 - 60x - 4$ ($\deg f_1 = 2$, primitive), where $2h_1 - 1 = 3(10x+1)$ and $2h_1 + 1 = 5(6x+1)$ BOTH fail irreducibility in $\mathbb{Z}[x]$ via non-unit integer content!
  3. **`Bayt al-Ḥikma` (`SOP-16`):** Connects cleanly via `Track S90` (`HeritageExactOperators.lean`) modular/evaluation irreducibility obstructions (al-Karajī / al-Samaw'al $\mathbb{Z}[x]$ arithmetic & Khayyām mod-2/mod-8 irreducibility barrier); `NO_FORCED_BRIDGE` to silicon/RL.

### <a id="cluster-f-riddlehe-bank-of-values"></a>3.4 Cluster F: `RiddleHe/nanochat@research/bank_of_values` vs `Gemma-4` / `SiliQwen-4` / `.slqw v5`
- **Exact Operator (`Stage B`):** In a 24-layer `SSSL` (`D=1536, H=12, d=128`) decoder, depth-routing attention (`attn_res_qkv`) reveals that $V$-matrices concentrate weight on layer-0 token embeddings `Emb` across all depths. Setting $V_j = e_j = \mathrm{RMSNorm}(\mathrm{Emb}[t_j]) \in \mathbb{R}^D$ across all $H$ heads lets the output average factor out of the sum:
  $$y_i = W_O \left(\frac{1}{H}\sum_{h=1}^H \sum_{j \in \mathcal{C}_i} a_{hij} e_j\right) = W_O \sum_{j \in \mathcal{C}_i} \bar a_{ij} e_j$$
  eliminating $W_V$ and collapsing $H$ Q/K heads into **1 head** (`c_q: D->d`, `c_k: D->d`), scaled by `a_scale` + optional softmax `sink_logit` (`gpt_base_single_qk_embed_no_embed_norm.py:44-62`).
- **Exact Correspondence & Obstructions vs Our Stack:**
  1. **SWA vs Global Layer Invariant (`Gemma-4 k_eq_v` Convergence):** Both `Gemma-4` (`50 SWA : 10 Global` on `31B`; `25 SWA : 5 Global` on `26B-A4B`) and `RiddleHe` (`18 SWA : 6 Global`) keep independent multi-head $W_V$ on **SWA** layers (`BoV` on 6 SWA layers degrades BPB `0.7244 -> 0.7264`) and eliminate $W_V$ **ONLY on Global Full-Attention layers** (`0.7240` vs `0.7244`; dropping final `L24` reverts to `0.7246`).
  2. **Source & Head Difference (`k_eq_v` vs `SingleQKEmbed`):** `Gemma-4` `k_eq_v` sets $V = K = W_K x_\ell$ (`H_kv=4, d=512`), cutting global KV $2\times$ (`11,520 B/tok` NVFP4 on `31B`). `SingleQKEmbed` sets $V = \mathrm{RMSNorm}(\mathrm{Emb}[t_j])$ (proved superior to `RMSNorm(x_\ell)` control `0.7240 vs 0.7251`) and cuts $H_{\text{kv}} \to 1$, yielding **`4x` global KV cut (`11,520 -> 2,880 B/tok`, saving `1,132,462,080 B = 1.055 GiB` at `128K` context)** on `Gemma-4`-scale global layers, and **`23/96` (`23.96%`)** total KV reduction on uniform MHA (`1/8 = 12.5%` V-only + `11/96` K-head shrinkage).
  3. **`SiliQwen-4` `TokenPage` PLE + `.slqw v5` `A3` Bridge:** `SiliQwen-4 v2` (`converged_v2_registry.py:389-400`) already offloads `embed_tokens` + `20.48B` PLE via CPU-mmap `TokenPage` (`TR-harmony` permutation + `Center-2`), while `A3` in `.slqw v5` already implements `k_eq_v` + `attn_sink` (`sink_logit` exact match!). Coupling `SingleQKEmbed` inference directly to `TokenPage` `embed_tokens` eliminates the redundant per-layer `embedding_cache` allocation still present in `RiddleHe/nanochat`.
  4. **Hard Firewall (`PRETRAINED_BASIS_GAP`):** Cannot drop onto frozen pretrained `Gemma-4-31B` / `Qwen4-35B` without retraining or distillation (`P0` basis misalignment).

---

## 4. Turn-0 7-Pillar Interposition (`SOP-19`) & Native C11 `braid_hypergraph` Preview (`70 -> 74`)

- **7-Pillar Interposition (`portal_ingest_interpose.py`):**
  - `abc` (`3/7` pillars: `pure_math_formal(5)`, `architecture_silicon(1)`, `historical_heritage(1)`; top RAG: `track-s62b`, `track-s19a`, `Foundation-0/ramanujan`, `Foundation-0/gfq-codes`).
  - `gcl` (`1/7`: `verification_swarm(1)`; top RAG: `portal:P216`, `portal:P127`, `Moissanite-Labs/scry`).
  - `sunpoly` (`1/7`: `pure_math_formal(3)`; top RAG: `track-s161-z123-affine-zpoly-disproof`, `track-s90/HeritageExactOperators.lean`).
  - `bov` (`2/7`: `architecture_silicon(1)`, `verification_swarm(1)`; top RAG: `track-s220-kv2bit-ropebias-had16`, `track-s187-siligemma-v2`, `Moissanite-Labs/sililoop`).
- **RO Native `braid_hypergraph` Preview (`libbraid_hypergraph.so`, `70 -> 74` cards, `19/32` hazards, `C11 FNV-1a=0x77036c8606184ee4`, `100%` C11=Py parity):**
  - **Counts (`70 -> 74`):** Pairs `194 -> 236` (`+42`), Triples `235 -> 312` (`+77`), `2-hop` `223 -> 373`, `3-hop` `210 -> 424`, Rejections `5 -> 5` (`4` permanent firewalls), Unresolved `27 -> 33`, DI-flagged `318 -> 743`.
  - **Top Constructive New Pairs (`Smith EV/cost`):**
    1. `176/5` (`35.200`): `TMP_BV_D -> portal:P443_duodiscover_yardstick_fidelity` (`PROXY_GOODHART_RANK_DRIFT`, `DI=[PROXY_GOODHART_RANK_DRIFT]`)
    2. `30/1` (`30.000`): `TMP_BV_E -> portal:P454_79jke_radius_three_parity` (`PROSE_VS_KERNEL_VERIFICATION_GAP`, `DI=[]`)
    3. `138/5` (`27.600`): `TMP_BV_E -> rag:track_s158_sop_gap_curator` (`PROSE_VS_KERNEL_VERIFICATION_GAP`, `DI=[]`)
    4. `16896/625` (`27.034`): `TMP_BV_D -> thread:10_p440_cmopd_band_l1_dyadic_ci` (`ZERO_REWARD_COLLAPSE_STAGE1`, `DI=[PROXY_GOODHART_RANK_DRIFT]`)
    5. `17754/725` (`24.488`): `TMP_BV_F -> thread:07_p438_goedel_prover_v3_guard` (`BF16_KV_8GB_OOM`, `DI=[PRETRAINED_BASIS_GAP]`)
  - **Top Constructive New Triples:**
    - `672/25` (`26.880`): `TMP_BV_E + P451 -> track_s158_sop_gap_curator` (`DI=[FIXED_POINT_CONDITIONING_DISCONTINUITY]`)
    - `24624/1025` (`24.023`): `study:p387_bw16_had16 + TMP_BV_F -> kill:qsa_zero_shot_cataglyphis` (`BF16_KV_8GB_OOM`, `LOW_BIT_CUBIC_BIAS_D3`, **`DI=[PRETRAINED_BASIS_GAP]`** — confirms BoV cannot resurrect frozen PTQ without training!)
  - **Destructive-Interference Walls:** `PRETRAINED_BASIS_GAP` (`TMP_BV_F` on frozen weights), `BITWIDTH_127B_OVERFLOW_GALACTIC_SCALE` + `REMOTE_LEAN_CI_FAILURE` (`TMP_BV_C`), and `PROXY_GOODHART_RANK_DRIFT` (`TMP_BV_D` on unvalidated scalar web proxies).

---

## 5. `SOP-12` Preregistered Stage-1 Hypotheses (Matched Nulls + Kill Gates)

1. **`EXP-Q-P459-GCL-HALO` (Cluster D -> HALO RL/SFT + `P443`):**
   - *Hypothesis:* Rubric-rewritten progressive safety/reasoning curriculum (`R_1 -> R_K`, `95/5` mix + `20%` Uniform Ending) improves `pass@8` and reduces Stage-1 zero-reward collapse over Uniform shuffling at equal token/API budget, while keeping `P443` Kendall-$\tau \ge 0.5$ against `P455` hitchhiking drift.
   - *Matched Nulls:* (a) Uniform shuffled same synthetic pool; (b) Reverse order (`R_K -> R_1`, `95/5`); (c) Uncalibrated scalar length/PPL curriculum (`tau < 0.5`).
   - *Kill Gates:* `KG-1`: Forward `<=` Uniform OR `<=` Reverse by `< +2.0 pp`; `KG-2`: Uncalibrated `tau < 0.5` fails gate; `KG-3`: Hitchhiking safety probe degrades `> 1.5%` vs Uniform.
2. **`EXP-Q-P460-GCL-LORA-K1` (Cluster D -> Track 2B `LoRA-K1` Recovery):**
   - *Hypothesis:* Structured error-tier `LoRA-K1` ES calibration (`95/5` + `20%` Uniform End) beats uniform WikiText-2 calibration under fixed `<=1000`-step budget.
   - *Matched Nulls:* Uniform shuffled chunks; Reverse difficulty chunks; length-ordered WT2 (`2612.04319` `DCLM` negative control).
   - *Kill Gates:* `KG-1`: Held-out NLL delta `<= 0` vs Uniform after matched ES variance; `KG-2`: Length/PPL ordering fails `<= Uniform` (confirming `DCLM` obstruction).
3. **`EXP-Q-P461-BOV-TOKENPAGE-KV` (Cluster F -> `SiliGemma` / `nanochat` `TokenPage` KV):**
   - *Hypothesis:* Pairing `SingleQKEmbed` global full layers + `TokenPage` `Center-2` CPU-mmap `RMSNorm(Emb)` lookup + `A3` `sink_logit` in a trained small hybrid model (`SSSL` / `5:1` SWA:Global) matches `k_eq_v` BPB while reducing global KV memory `4.0x` (`11,520 -> 2,880 B/tok` NVFP4 eq.) and keeping `majflt` overhead `< 2%` latency.
   - *Matched Nulls:* `k_eq_v` (`V=K`, `H_kv=4`); `SingleQK` with `RMSNorm(x_\ell)` (`CurrentInput`); `SingleQK` applied to SWA layers.
   - *Kill Gates:* `KG-1`: Val BPB worse than `CurrentInput` or `SWA`-modified control; `KG-2`: Live `TokenPage` lookup stalls token latency `> 5%` over GPU `k_eq_v` cache.
4. **`EXP-Q-P462-SUNPOLY-LEAN436` (Cluster E -> `SunPolynomial` Degree-2 Formalization):**
   - *Hypothesis:* Both the `4 | a` quadratic parity theorem and the tightened degree-2 primitive counterexample $f_1 = -(15x+2)^2$ compile cleanly in Pure-`Init` / Mathlib Lean `4.36.0` with `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 native_decide`).
   - *Matched Null:* Monic/odd-leading quadratic $h = x^2 + x + 1$ failing `evalRingHom` split check.
   - *Kill Gate:* Any `sorryAx` or `Lean.ofReduceBool` in `#print axioms`.
