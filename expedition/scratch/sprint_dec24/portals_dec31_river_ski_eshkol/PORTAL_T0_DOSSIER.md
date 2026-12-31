# PORTAL T0 DOSSIER — Lossless Harvest & SOP-19 Interposition (LPI-455)

**Scout run:** 2026-12-31T19:33Z · **Working dir:** `scratch/sprint_dec24/portals_dec31_river_ski_eshkol/` · **Raw store:** `raw_t0/`
**Rules honoured:** public URLs only; zero CAPTCHA/403/JS-gate bypass (none encountered — every URL returned HTTP 200); zero skimming; no multi-GB weights downloaded (HF fetched metadata + small text/JSON/py only). `PYCACHE=0` (`python3 -I -B` throughout).

---

## 1. Inventory table (Portal · URL · HTTP · raw file · bytes · SHA-256)

All hashes are SHA-256 of the file as saved in `raw_t0/`. HTTP status as observed at fetch time.

| # | Portal | URL | HTTP | Raw file(s) | Bytes | SHA-256 (first 16) |
|---|--------|-----|------|-------------|-------|--------------------|
| 1 | HN 51110077 (item) | `hacker-news.firebaseio.com/v0/item/51110077.json` | 200 | `hn_51110077_item.json` | 1,295 | `89bdb88b4a2642d6` |
| 1 | HN thread root story 51102377 | `.../item/51102377.json` | 200 | `hn_51102377_story.json` | 890 | `fc033f62c123ecb2` |
| 1 | HN comment tree (15 top + children) | Firebase API walk | 200 | `hn_51110077.json` | 19,794 | `48c7d20fb6420594` |
| 1 | HN item HTML page | `news.ycombinator.com/item?id=51110077` | 200 | `hn_51110077_page.html` | 9,282 | `9ba80fc162fb2b66` |
| 1 | HN target: `constantterm/gln` repo | `github.com/constantterm/gln` | 200 | `hn_target_gln.html` | 233,344 | `2009ac99d253a16a` |
| 1 | HN target: SciAm article | `scientificamerican.com/article/was-maths-grand-unified-theory-just-solved-by-ai/` | 200 | `hn_target_sciam.html` | 139,119 | `6dbd727310196b8a` |
| 1 | HN target text (extracted) | — | — | `hn_target.txt` | 10,439 | `d8c4bed881f685bc` |
| 2 | River-1-Base HF metadata | `huggingface.co/api/models/riverai-org/River-1-Base` | 200 | `hf_river_model.json` | 14,371 | `6a9e1ff213f98dcb` |
| 2 | River HF org models | `huggingface.co/api/models?author=riverai-org` | 200 | `hf_river_org_models.json` | 732 | `8a016f0cb7456d0a` |
| 2 | River config.json | `.../resolve/main/config.json` | 200 | `hf_river_config.json` | 2,325 | `49dd253e6a0260ae` |
| 2 | River README.md | `.../resolve/main/README.md` | 200 | `hf_river_README.md` | 7,275 | `9e8ad87e27cbf2ea` |
| 2 | River modeling_river1.py | `.../resolve/main/modeling_river1.py` | 200 | `hf_river_modeling_river1.py` | 73,044 | `47b963ff713c4d8b` |
| 2 | River numerics_river1.py | `.../resolve/main/numerics_river1.py` | 200 | `hf_river_numerics_river1.py` | 16,416 | `8a85ff16f58afff9` |
| 2 | River configuration_river1.py | `.../resolve/main/configuration_river1.py` | 200 | `hf_river_configuration_river1.py` | 10,502 | `eb8e4f474634331a` |
| 2 | River engram.json | `.../resolve/main/engram.json` | 200 | `hf_river_engram.json` | 729,081 | `b3aedbab576654498` |
| 2 | River safetensors index | `.../resolve/main/model.safetensors.index.json` | 200 | `hf_river_model.safetensors.index.json` | 190,523 | `5c42c971de54f68e` |
| 2 | river.ai page | `river.ai/river-1-base` | 200 | `river_ai_page.html` / `.txt` | 82,983 / 6,126 | `6bbbff30e4476575` / `fc962cd260685aaf` |
| 3 | Eshkol landing | `eshkol.ai/` | 200 | `eshkol_landing.html` / `.txt` | 25,195 / 630 | `a717aa9de82e67d1` / `3fbbfb4fd29f47d1` |
| 3 | Eshkol install.sh | `eshkol.ai/install.sh` | 200 | `eshkol_install.sh` | 5,843 | `67abb1ffd5e5982e` |
| 3 | Eshkol repo README | `github.com/tsotchke/eshkol` (gh api) | 200 | `eshkol_README.md` | 75,277 | `ad548bce2766c6ee` |
| 3 | Eshkol full git tree | `gh api .../git/trees/master?recursive=1` | 200 | `eshkol_tree.txt` | 339,388 | `bb5026601909c399` |
| 3 | Eshkol Lean proofs (8 files) | `raw.githubusercontent.com/tsotchke/eshkol/master/...` | 200 | `eshkol_lean/*.lean` | 2.8K–44.6K ea | see §3 |
| 4 | sigilante author-graph (p1+p2) | `gh api users/sigilante/repos?per_page=100[&page=2]` | 200 | `sigilante_repos.tsv` / `_p2.txt` | 7,054 / 1,903 | `2609f33f4f7988ab` / `9d424593a12b4043` |
| 4 | lean-ski README | `github.com/sigilante/lean-ski` (gh api) | 200 | `lean_ski_README.md` | 348,430 | `8dd33b6283a8486e` |
| 4 | lean-ski git tree | `gh api .../git/trees/master?recursive=1` | 200 | `lean_ski_tree.txt` | 55,947 | `a2ef547af8e2c04c` |
| 4 | lean-ski branches / PRs | `gh api .../branches`, `.../pulls?state=open` | 200 | `lean_ski_branches.txt` / `_prs.tsv` | 75 / 136 | `a735c6755717...` / `e0b8dd03ccac977` |
| 4 | lean-ski cube modules (4 files) | `raw.githubusercontent.com/sigilante/lean-ski/master/Ski/...` | 200 | `lean_ski_modules/{WeakBases,CubeInterior,SI3Decidability,Audit}.lean` | 31.5K–987K ea | see §4 |
| 4 | paper-ski-in-ski source | `raw.githubusercontent.com/sigilante/paper-ski-in-ski/master/{mss.tex,PAPER.md,...}` | 200 | `paper_ski/{mss.tex,PAPER.md,NEXT-STEPS.md,REVIEW.md}` | 6.5K–60.7K ea | see §4 |
| 5 | Olverian research index | `olverian.com/research/` | 200 | `olverian_research.html` / `.txt` | 13,617 / 4,751 | `655c6e5308bbd76b` / `4088157e90c2b1ee` |
| 5 | Olverian app + license + overview | `olverian.com/app/`, `/app/LICENSE-NONCOMMERCIAL.txt`, `/` | 200 | `olverian_app.html`, `olverian_app_LICENSE-NONCOMMERCIAL.txt.html`, `olverian_overview.html` | 20,322 / 879 / 14,227 | `2f175478903d585b` / `de12c5b862278a04` / `cf7fec2c2669a092` |
| 6 | Riyabisht neuromorphic blog | `riyabisht.com/blog/neuromorphic-computing-or-analog-computing/` | 200 | `riyabisht_neuromorphic.html` / `_full.txt` | 42,920 / 20,210 | `388105ee875afb69` / `931b19bf2752493` |
| 6 | Depth-1 arXiv 2110.10857 | `arxiv.org/abs/2110.10857` | 200 | `arxiv_2110.10857.html` | 41,404 | `80b29d8fce52f614` |
| SOP-19 | Interposition JSONs (6) | `portal_ingest_interpose.py --json` | — | `interpose_{hn,river,eshkol,ski,olverian,riyabisht}.json` | 8.4K–11.8K ea | see §7 |

No CAPTCHA, 403, or JS-gate was encountered on any URL.

---

## 2. Portal 1 — HN 51110077 (Langlands / `constantterm/gln`)

**What it is.** HN item 51110077 is itself a *comment* (by `AnotherGoodName`) inside the thread of story **51102377**: *"Langlands reciprocity for GL_n over number fields and Grand Riemann Hypothesis"* (by `eab-`, score 339, 219 descendants). The story URL is **`https://github.com/constantterm/gln`**; the story text links a Scientific American article (Dec 29, 2026, Joseph Howlett).

**Exact factual summary (verbatim key facts).**
- `gln` repo README: *"12/25/66–12/25/26, anonymous, Langlands reciprocity, Ramanujan, Selberg, etc. for GL_n over number fields, algebraicity of λ = 1/4 Maass forms, grand Riemann, Riemann and automorphy for motives, Fontaine–Mazur for abelian varieties, etc. may be found in Challenge.lean. Eclectic fun, too: cusp forms as covers, and play with anabelian reciprocity."* Apache-2.0, 2.9k stars, 605 forks, 247 issues, 17 PRs.
- Top-level dirs: `AbcConjecture, AbelianVarieties, AlgebraicGeometry, AnabelianGeometry, ArtinConjecture, AutomorphicForms, ForMathlib, Functoriality, GaussianModel, Motives, PCurvature, PadicHodgeTheory, Reciprocity, Results, ZilberPink`, plus `Challenge.lean`.
- SciAm: anonymous AI-using researcher posted a claimed proof of a large swath of the Langlands program — ~18 million lines of code, ~100 GB GitHub drop; an independent AI-assisted audit by MIT's Andrew Sutherland reportedly found no errors (ongoing). Speculation that Levent Alpöge (Anthropic) is the author; README is a 269-char description with dates "12/25/66–12/25/26".
- HN comment 51104381: the `gln` repo contains the *unredacted* version of an earlier redacted release; 100-column line breaks match `constantterm/gln` to the redacted `Deicyde/alpoge-dec14` files (Lean, `Arithmetic/project-02/src/P/M64817.lean`).
- Comment 51110077 (the item itself): the "absolute shtuka" core is a few hundred lines that generalizes many prior function-field proofs (e.g. Weil's 1949 RH-in-function-fields proof), enabling an agent (e.g. Astra) to generalize them.

**Stripped primitives → SOP-19 interposition** (`raw_t0/interpose_hn.json`, pillars_hit **5/7**). Bare operators: Langlands reciprocity for GL_n; automorphic forms ↔ number fields; motives/abelian varieties; Mumford–Tate, theta models, monodromy; p-adic Hodge theory; anabelian geometry; Zilber–Pink; Maass λ=1/4; Ramanujan/Selberg; ABC; Lean-4 kernel-checked certificate; axiom footprint.
Top hits: **pure_math_formal (score 10)** → archive `track-s204` (quotient-lp-bounds Farkas Peeling) and `track-s21h` (exact-rational Lean 4.36 certificate compiler); **historical_heritage (2)**, **verification_swarm (2)** → `track-s160`, `track-s168` (Aletheia velocity engine); **architecture_silicon (1)**, **bio_connectome (1)**. RAG hits gated `EXACT_OPERATOR_VERIFIED` (8).
**Law-4 novelty tag: N1** — the Langlands-for-GL_n *claim* is new external content, but the formal-certificate/exact-operator machinery already exists in our archive (S204/S21h). **Law-5 discipline:** we record only the exact operator/obstruction (reciprocity + kernel-checked certificate); we do not smuggle the unverified "proof" as established.

**Next frontier strikes.** H4-restricted / external-verification: independently re-verify `gln` `Challenge.lean` (kernel-check, axiom audit) before treating any Langlands consequence as real. H4-clean: cross-link the *motives/abelian-varieties* formal content against our `pure_math_formal` quotient-lp/point-charges tracks.

---

## 3. Portal 2 — River-1-Base (H4-RESTRICTED: ML architecture)

**What it is.** A 2.66T-parameter open-weight sparse Mixture-of-Experts foundation model from `riverai-org` (HF) / River AI, released Dec 31, 2026. Custom HF architecture `river_1` with self-contained PyTorch reference code.

**Exact factual summary (verbatim specs).**
- **2.66T total / 52.8B active params per token (50.4× sparsity)**; 62 layers (46 local SWA + 16 global projected-MLA); hidden 8,192; native **1,048,576-token** context; vocab 128,256 (BOS=128000, EOS=128001); trained on **15.42T tokens**; ~4.88×10²⁴ FLOPs; 57.3% MFU on 2,304× NVIDIA GB300; ~1.38M GPU-hours (~$7.5M).
- **MoE:** latent MoE `latent_dim=4096`, **1,536 routed experts (top-16, intermediate 2048)** + 2 shared experts (4096); quantile-balanced router.
- **Attention:** local GQA (64 Q / 16 KV heads, head_dim 128, sliding_window 2048, partial RoPE rotary_dim 64 θ=10000); global projected-MLA (latent 512, 32 KV heads, NoPE, clipped SSMax).
- **Residual:** 4-stream DS-mHC (Sinkhorn 20 iters, simplex pre, softcap 3.0 post).
- **Conditional memory "Engram":** layers 1 and 30, max_ngram=4, 8 heads, dim 160, ~733.3M rows/layer (`engram.json`, SplitMix64 hash).
- **Numerics contract:** selective **NVFP4** (E2M1) + **MXFP8** (E4M3) GEMMs, BF16-pair SwiGLU, FP32 DS-mHC controllers/router; weights BF16 in **254 safetensors shards (4,957.64 GiB / 5.32 TB)**.
- Org models: `riverai-org/River-1-Base`, `riverai-org/river-decider-v0`. No datasets/spaces. **No GitHub repo linked** (only a git-lfs spec URL).

**Stripped primitives → SOP-19 interposition** (`interpose_river.json`, pillars_hit **4/7**). Bare operators: sparse MoE top-k routing; low-precision quantization (NVFP4/MXFP8/BF16); low-rank latent attention; sliding-window attention; n-gram conditional memory; pretraining-compute scaling 6ND; GPU MFU/goodput; benchmark held-out loss.
Top hits: **optimization_quantization (score 5)** → archive `track-s77` (Mellin-GLU × siliquant lattice quantization) and `track-s67` (BlockH4/H8 CEER); **architecture_silicon (1)**, **pure_math_formal (1)**, **verification_swarm (1)**. RAG hits gated `EXACT_OPERATOR_VERIFIED` (8) incl. `track-s220`/`s223` (KV/Hadamard) and `track-s234` (siliqwen).
**Law-4 novelty tag: N1** — 50.4× sparsity + Engram conditional memory is a novel combination, but the quantization/sparsity primitives overlap heavily with our `siliquant`/BlockH4 archive (S77/S67). **Law-5 discipline:** report only exact operator specs; do not import the marketing efficiency claims as verified.

**Next frontier strikes.** H4-restricted only: the Engram n-gram conditional-memory table (733M rows) and the DS-mHC simplex residual are candidate exact operators for our `optimization_quantization`/`architecture_silicon` pillars — but require the H4 gate (ML/hardware). Do **not** download weights.

---

## 4. Portal 3 — Eshkol AI (compiled Scheme + compiler-native AD + Lean kernel)

**What it is.** Eshkol: *"The derivative is a compiler primitive."* A compiled R7RS Scheme language (C++, LLVM 21, GPU, WebAssembly) with compiler-native automatic differentiation, exact rational/bignum arithmetic, deterministic arena memory. Repo `tsotchke/eshkol` (MIT, C++, 198 stars, default branch `master`).

**Exact factual summary (verbatim key facts).**
- Three-axis `Eshkol-Core` architecture (ADR-0066): (1) **polarized quantitative sequent IR** `λ̄μ̃μ_Q` + 2LTT with QTT multiplicities **{0 erased / 1 linear / ω unrestricted}** driving type erasure and `noalias nonnull align 16` LLVM emission; (2) deterministic memory model **OALR ABI v2** (32-byte aligned headers, lexical regions, zero-GC); (3) **differentiation engine DiLL/CRDC** — forward JVP, Taylor jets, static zero-tape reverse VJP, DBSP incremental change-actions all from **Differential Linear Logic co-dereliction**, with a unit-verified **Danos–Regnier proof-net checker** (`lib/hir/hir_diff_net.cpp`).
- HoTT foundations; 2-level type theory separates strict compile-time shapes/proofs from fibrant HoTT paths.
- **Lean 4 verification:** 85 `.lean` files. `proofs/lean/` includes Grothendieck eras (`EshkolGrothendieckBeyondFrontiers/Era1Functional/Era2SGAMotivesGRR/Era3EsquissePerfectoid/Era3StacksDerivators/PillarsSixOps`), `EshkolKernelK1/K2/K3`, `EshkolSBLCRelaxation`, `EshkolStochasticBLCConfluence`, `EshkolProbabilitySheafHoare`. `verification/lean-kernel/EshkolCoreSoundness.lean` proves QTT-0 erasure non-interference, QTT-1 linear non-aliasing, 2LTT Exo/Fibrant UIP separation, DiLL Leibniz + Chain rules. `verification/` also has `blc-link`, `blc-memo`, `blc-stream`, `consumption`, `nested-regions`, `matmul`, `authorization` (Steane). CI: `lean-proof-replay.yml`, `lean-proofs-math.yml`.
- **Axiom/sorry status:** fetched `.lean` files contain **zero `sorry`/`axiom`/`admit`**. Release v1.4.0-connection registers **1,798 CTest cases**; Lean proof replay pinned to Lean 4.35.0.

**Stripped primitives → SOP-19 interposition** (`interpose_eshkol.json`, pillars_hit **3/7**). Bare operators: compiler-native AD (JVP/VJP/Taylor jets) from differential linear logic co-dereliction; proof-net correctness (Danos–Regnier); quantitative type theory multiplicities {0,1,ω}; 2LTT strict/fibrant UIP; dependent types; Lean-4 kernel soundness certificate; exact rational arithmetic; deterministic arena allocation; beta reduction/confluence; stochastic λ-calculus.
Top hits: **architecture_silicon (3)**, **pure_math_formal (3)**, **historical_heritage (2)**. **Direct RAG collision: `track-s241-eshkol-taylor-ad` — "S241 Stage-1 Report: Pure-Q Taylor-Tower Exact AD & Schur Certificate Engine"** (`EXACT_OPERATOR_VERIFIED`), plus `track-s71` (ProximityBarrierSilicon.lean).
**Law-4 novelty tag: N1** — the Taylor/AD exact-operator core is **already in our archive (S241)**; the QTT/2LTT/sequent-IR + Lean-kernel-soundness layer is genuinely new formal work but overlaps our `pure_math_formal` certificate tracks (S204/S21h). **Law-5 discipline:** credit S241 as the prior exact-operator anchor; do not re-claim it.

**Next frontier strikes.** H4-clean (pure math/Lean): the QTT multiplicities + 2LTT UIP separation + DiLL co-dereliction and the Grothendieck/Weyl/Dieudonné proofs are strong candidates to interpose against `pure_math_formal` (quotient-lp/incentre/point-charges) and the `verification_swarm` (Aletheia/mutation) pillar. The author-graph (`tsotchke`) and the sigilante/SKI cluster both use quantitative/linear type theory — a high-value cross-link.

---

## 5. Portal 4 — sigilante: lean-ski + paper-ski-in-ski (H4-CLEAN: pure math / Lean 4)

**What it is.** SKI combinatory logic formalized in Lean 4 by **N. E. Davis** (ORCID 0000-0002-1131-8319) under **ZeroAttest Research**, Champaign IL. Two repos: `sigilante/lean-ski` (Lean 4, MIT) and `sigilante/paper-ski-in-ski` (TeX; JFP submission).

**Exact factual summary (verbatim key facts).**
- **lean-ski:** SKI in Lean 4 — inductive relational semantics for normal-order reduction, fuel interpreter proved to agree, execution-trace certificates, Scott constructors. **"All proofs are kernel-checked with no `sorry`."** `Ski/Audit.lean` is elaborated at `lake build` and **fails the build** if any theorem's axiom footprint grows past **`{propext, Quot.sound}`**, if any `sorry` appears, or a cited name is renamed. No `native_decide`, no `partial def`. Toolchain **Lean 4.31.0**, no Mathlib core deps. **2,108 `.lean` files**; 585 top-level `Ski/*.lean` modules.
- **Open questions resolved (pure S & weak bases):** HNF decidability of pure S ("Dance of the Starlings" Q10; Waldmann 2000) via a 38-block `fold : Term → Fin 38` invariant over 9,725 three-item windows; no ground/head-recurrence loops; **no fixed-point combinator in pure S**; minimum **8-leaf** non-periodic head reduction (`w8`); spine-length modularity (m=2 both parities; refuted m=3,5,6 by `w12`/`w11`); word problem (partial — exact `=_β` partition of all 892 `fold=36` size-≤10 terms + infinite antichain).
- **The 3-Axis Conservation-Law Cube** (`Ski/WeakBases.lean`, `CubeInterior.lean`, `SI3Decidability.lean`): all 8 vertices in the non-erasing (Law 1) hyperplane — none defines `K` or `c₀`. Axes break independent laws (**X:+I** breaks Law 2 `isApp`; **Y:+B** breaks Law 4 `NoLinRightNest`; **Z:+C** breaks Law 3 `M2` right-projection). Vertices `{S}`,`{S,I}`,`{S,B}`,`{S,C}`,`{S,B,I}`,`{S,C,I}`,`{S,B,C}`,`{S,B,C,I}≡{I,J}`. **`{S,B,C,I}` and `{I,J}` achieve full λI-completeness / Turing universality** (`sbci_minimal_phase_transition`, `B_ij/C_ij/W_ij`); **`{S,B,W,I}`** has all positive Church numerals + Turing's Θ yet enforces **Church lower bound φ(n) ≥ n** (`sbwi_church_lower_bound`), ruling out predecessor (`no_pred_in_SBWI`), bounded zero-tests, and absorption (`no_absorb_in_SBWI`).
- **Axiom/sorry status:** fetched cube modules (`WeakBases`, `CubeInterior`, `SI3Decidability`) contain **zero `sorry`/`axiom`**. `Audit.lean` notes a few fan-theorem results (`OracleFan.fan`, `cantor_fan`, `cantor_lift_oracle`, `OracleBar.pointwise_obar`) use **`Classical.choice`** ("the fan theorem is the one classical step") — these are outside the gate.
- **Branches (lean-ski):** `bare-shift, eta-lift, hnf-death, jet-fs-sat, kiri/a6-b14-wall3, master, p2-calls`. **Open PRs: 1** — #257 "feat(A6B14Wall3): Block 22 & 14 Wall 3 spine reductions…" (by sigilante).
- **paper-ski-in-ski:** *"A self-interpreter for SKI: Authoring semantics for new symbols"* (JFP style, `jfp-epi`). A metacircular self-interpreter as a **closed term of basis {S,K,I} weighing 618 atoms**, running on an encoding of itself in **504,930 contractions**; fuel-adequacy theorem (budget k admits exactly terms reaching WHNF in < k contractions); census over `{B,C,K,W}` (representation needs weakening, iteration needs contraction, contraction alone costs normalization); no SKI term quotes every live term. Full LaTeX source present (`mss.tex`, `mss.bib`, `appendix.tex`). Only `master` branch, no open PRs.
- **SOP-10 author-graph scan (`sigilante`):** **195 public repos** (100 + 95). Heavily **Urbit/Hoon**, plus a **Lean cluster**: `lean-ski`, `lean-nock`, `lean-pokemon`, `lean-wallets` (machine-checked Nockchain wallet signatures), and **SKI/combinator siblings**: `avon` (SKI solid-state interpreter, C), `aviary` (Jupyter kernel for combinator calculi), `SKIjack`, `SKIland`, `SKIlark`, `SKInock`, `ski-tools`, `skitrace`, `artifact-metacircular-ski`, `jock-combinators`, `combinator-benchmarks`, `paper-combinators`, `paper-skijack`, `paper-ski-in-ski`, and `nock-zkvm` (Nock zkVM with end-to-end soundness proof). Note `nealedavis.github.io` / `davis2022-mtaconf` confirm sigilante = N. E. Davis.

**Stripped primitives → SOP-19 interposition** (`interpose_ski.json`, pillars_hit **2/7**). Bare operators: combinators S,K,I,B,C,W; beta reduction/normal-order; WHNF; confluence/Church–Rosser; no fixed-point combinator in pure S; Church numerals + lower bound φ(n)≥n; conservation laws (non-erasing, no-K, M2/M3); weak-base phase transition; {S,B,C,I} λI-complete/Turing-universal; HNF decidability; word-problem separation; metacircular self-interpreter (618 atoms / 504,930 contractions); fuel-bounded adequacy; Lean-4 kernel certificate, axiom footprint {propext, Quot.sound}, zero sorry, constructive witnesses/lower bounds.
Top hits: **pure_math_formal (score 5)** → archive `track-s204` (quotient-lp-bounds Farkas) and `track-s21h` (exact-rational Lean 4.36 certificate compiler); **architecture_silicon (2)**. RAG hits gated `EXACT_OPERATOR_VERIFIED` (8).
**Law-4 novelty tag: N2** for the specific SKI conservation-law-cube / weak-base phase-transition results (genuinely novel pure math); **N1** for the Lean-certificate/exact-operator *method* (already in archive S204/S21h). **Law-5 discipline:** the cube results are exact operator/obstruction statements (no-K, no-pred, lower bounds) — report them as such, not as smuggled universality claims.

**Next frontier strikes.** H4-clean (preferred): the conservation-law cube and weak-base phase transition are pure math — prime candidates to interpose against `pure_math_formal` (quotient-lp/incentre/point-charges) and `verification_swarm` (mutation testing of the cube obstructions). Author-graph next strikes: `lean-nock`, `nock-zkvm`, `avon`, `SKIlark` (co-derivation theorem), and the `paper-combinators`/`paper-skijack` siblings.

---

## 6. Portal 5 — Olverian Research (H4-RESTRICTED: ML model / on-device)

**What it is.** Olverian B0: a **425M-parameter language model** trained from scratch on **270B tokens** with **native latent memory (`.omem`)** — documents are compiled once into portable memories consulted directly by the model's layers, running **100% locally in the browser via WebGPU**. Non-commercial evaluation license.

**Exact factual summary (verbatim key facts).**
- 425M params / 270B pretraining tokens; 415.5 MiB INT8 weights cached locally; ~192 ms median TTFT at 72k tok; 250k+ tok stress on 16 GB Mac Mini M4; 55–90+ tok/s in browser.
- Reading benchmarks (n=300/task, zero document tokens in prompt): SciQ-EN **95.33%** with correct `.omem` (+27.33 pts over No-Memory 68.00%); Belebele-ES 44.67%; BoolQ-EN 62.67%. Base-model ES avg **51.09% (#1)** — +3.84 pts over Qwen2.5-0.5B (18T tokens) on 66× fewer tokens.
- 200-item blind graduation suite: 100% zero role/prompt leakage; 78.33% literal fact coverage; 63.33% counterfactual policy adherence; 4/4 multi-turn anti-echo probes.
- Honest limits: dense 20k+ token papers, competition math, nested Python branch tracing weak → motivates **B1 (1.18B)** (training).
- License (`/app/LICENSE-NONCOMMERCIAL.txt`): personal/academic/non-commercial use only; no commercial use, redistribution, or distillation of weights.
- Overview references **arXiv 2612.29429** in a demo transcript (a lead, not a research link). No GitHub/arXiv research links on the index page.

**Stripped primitives → SOP-19 interposition** (`interpose_olverian.json`, pillars_hit **3/7**). Bare operators: 425M-param LM; native latent memory compiled from documents into portable memory files (alternative to RAG / prompt context window); on-device WebGPU inference; context window/cache; TTFT latency; held-out loss & pretraining-compute scaling; standard benchmarks (HellaSwag/ARC/PIQA/BoolQ/SciQ); zero/few-shot reading; memorization/data-leakage/contamination guards; INT8 quantization.
Top hits: **verification_swarm (score 6)** → archive `track-s160` (wave-21 exact operators) and `track-s168` (Aletheia velocity engine); **optimization_quantization (2)** → `track-s77` (siliquant lattice quantization), `track-s67` (BlockH4); **architecture_silicon (1)**. RAG hits gated `EXACT_OPERATOR_VERIFIED` (8) incl. `track-s220`/`s223` (KV/Hadamard).
**Law-4 novelty tag: N1** — the `.omem` native-latent-memory approach is a novel *system* idea, but it overlaps our `verification_swarm` (benchmark/contamination) and `optimization_quantization` (INT8/BlockH4) archive. **Law-5 discipline:** report only the exact mechanism (compile documents into layer-consulted memory); do not import benchmark superiority claims as verified.

**Next frontier strikes.** H4-restricted only (ML model). The `.omem` "compile documents into layer-consulted memory" mechanism is a candidate exact operator for `optimization_quantization`/`verification_swarm`, but gated behind H4. Low priority vs the H4-clean SKI/Eshkol math.

---

## 7. Portal 6 — Neuromorphic vs Analog Computing (H4-RESTRICTED: hardware / analog)

**What it is.** Riya Bisht blog post (April 2026): *"How do I assign a physical address to a memristor? Neuromorphic Computing or Analog Computing."* First CS hire at the Molecular Neurocomputing and Cognitive Systems (MoNCS) Lab, CeNSE, IISc Bangalore. Systems for molecular-memristor brain-inspired in-memory computing; hardware–software co-design.

**Exact factual summary (verbatim key facts/equations).**
- **Von Neumann bottleneck:** memory and processing physically separate; moving data costs more energy than computing; brain ~**20 W** with memory and computation intertwined at synapses.
- **Core equations:** `y = w1·x1 + w2·x2 + w3·x3`; **Ohm's law I = V/R, conductance G = 1/R**; **Kirchhoff's Current Law** sums currents at a node. Programmable conductances = weights, applied voltages = inputs → read out a current proportional to the dot product.
- **Crossbar array:** rows = input voltages, columns = weight conductances, memristive devices at intersections; current-summing node + transimpedance triangles convert current→voltage before ADC → **vector-matrix multiplication (VMM)** in the analog domain.
- **Negative weights:** differential pair — two conductances, take the difference of currents.
- **Memristor:** programmable conductance states (molecular materials). Reference Fig.1: Sharma et al., *"Linear, symmetric, self-selecting 14-bit molecular memristors"* (CC BY 4.0).
- **The "physical address" problem:** how to memory-map / linker-script a molecular device grid (wires + devices, no inherent address); memory-mapped registers / custom instructions; DAC → **Dot Product Engine (DPE)** → ADC → peripherals. Estimated **~95%** of target workloads mappable to analog cores; pooling/activations digital.
- **Recommended depth-1 papers:** NeuRRAM chip; IBM 64-core mixed-signal in-memory computing chip. Many DOI links (Nature/Nano/Materials memristor papers). Depth-1 arXiv fetched: **2110.10857** = *"Vortex: Extending the RISC-V ISA for GPGPU and 3D-Graphics"* (Tine et al., MICRO'21) — a general ISA reference, not the NeuRRAM paper.

**Stripped primitives → SOP-19 interposition** (`interpose_riyabisht.json`, pillars_hit **3/7**). Bare operators: Von Neumann bottleneck / memory-compute separation; energy-delay; Ohm's law I=V/R, G=1/R; Kirchhoff current summation; crossbar-array VMM y=Σ w_i x_i as analog current summation; differential conductance pairs for negative weights; DAC/ADC analog-digital interface; in-memory computing; neuromorphic/spiking networks; hardware–software co-design; physical address/memory map; roofline/memory bandwidth.
Top hits: **architecture_silicon (score 3)** → archive `track-s164` (HoloSphere-V5 FWHT/Monarch) and `track-s156b`; **bio_connectome (2)** → `track-s162` (FlyEM MaleCNS connectome × neuro) and **`track-s102`** (Drosophila MaleCNS exact operators + Lean 4.36 formalization); **physical_engineering (1)**.
**Law-4 novelty tag: N1** — analog crossbar VMM via Ohm+KCL is a classical, well-known primitive (not novel), but the molecular-memristor *physical-address/memory-map* problem is a fresh systems framing adjacent to our `physical_engineering`/`bio_connectome` (S102) tracks. **Law-5 discipline:** Ohm/KCL/crossbar are textbook operators — tag N1 and do not present them as novel.

**Next frontier strikes.** H4-restricted (hardware/analog). The crossbar-VMM-as-current-summation operator and the memristor physical-address problem are candidates for `physical_engineering` (OptiFab/point-charges) and `bio_connectome` (S102), but gated behind H4. Low priority vs H4-clean math.

---

## 8. SOP-19 interposition outputs (6 JSON)

Saved to `raw_t0/interpose_<slug>.json` via `python3 -I -B portal_ingest_interpose.py --title <t> --file <primitives> --json`:

| slug | pillars_hit | top pillar (score) | notable archive/RAG collision |
|------|-------------|--------------------|-------------------------------|
| `hn` | 5/7 | pure_math_formal (10) | track-s204, track-s21h |
| `river` | 4/7 | optimization_quantization (5) | track-s77, track-s67, track-s234 (siliqwen) |
| `eshkol` | 3/7 | architecture_silicon (3) / pure_math_formal (3) | **track-s241-eshkol-taylor-ad** (direct) |
| `ski` | 2/7 | pure_math_formal (5) | track-s204, track-s21h |
| `olverian` | 3/7 | verification_swarm (6) | track-s160, track-s168 |
| `riyabisht` | 3/7 | architecture_silicon (3) | track-s102, track-s162 (bio_connectome) |

All RAG hits carry `gate_status = EXACT_OPERATOR_VERIFIED`; Law-5 guard string: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

---

## 9. Cross-cutting author-graph & novelty notes

- **Author-graph (SOP-10):** `sigilante` = N. E. Davis / ZeroAttest — 195 public repos, Lean+SKI+Urbit cluster. `tsotchke/eshkol` shares the quantitative/linear-type-theory and Lean-kernel-verification theme — a high-value cross-link to the sigilante SKI cluster. The HN `gln`/`constantterm` + `Deicyde/alpoge-dec14` repos form a separate Langlands/motives graph.
- **Novelty (Law-4) summary:** ski = **N2** (cube results) / N1 (certificate method); eshkol = **N1** (AD core already tracked as S241; QTT/2LTT layer new); hn = **N1**; river/olverian/riyabisht = **N1** (H4-restricted, overlapping existing quantization/bench/physical tracks).
- **Law-5 non-smuggling:** every interposition reports only exact operator/obstruction primitives; unverified external claims (the `gln` "proof", River/Olverian efficiency/benchmark numbers) are recorded as claims, not established facts.
- **H4 split:** H4-clean pure math/Lean = **Portal 4 (ski)** and the Lean/formal layer of **Portal 3 (eshkol)**. H4-restricted ML/arch/hardware = **Portal 2 (river)**, **Portal 5 (olverian)**, **Portal 6 (riyabisht)**. Portal 1 (HN/Langlands) is external-verification gated.

*End of dossier.*
