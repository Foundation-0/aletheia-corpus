# NYE 9-Portal Harvest & SOP-19 Turn-0 Interposition

**SOP-9/10/18/19/26 lossless T0 excavation · bare-operator interposition**
**Working dir:** `portals_dec31_nye_9portal_drop/` · **Raw evidence:** `./raw/` (17 files) · **Interposition hits:** `./interpose_hits.json`
**Constraint honored:** no `lake build`, no GPU jobs, no 3rd-party PRs/issues opened. All `gh api` calls read-only.

---

## Portal census (9/9 accounted)

| # | Portal | Source | Status |
|---|--------|--------|--------|
| 1 | `arxiv:2612.47880v1` — ATR₀ does not prove Fraïssé | `raw/arxiv_2612_47880v1.html` | audited |
| 2 | `github:poteto/brainmaxxing` | README + meta + tree + 4 open PRs + user repos | audited |
| 3 | `microsoft.github.io/TRELLIS.3/` | `raw/trellis3_site.html` | audited |
| 4 | `github:microsoft/TRELLIS.3` | README + meta + tree + branches | audited |
| 5 | `arxiv:2612.49085v1` — TRELLIS.3 paper | `raw/arxiv_2612_49085v1.html` | audited |
| 6 | `github:CassOnMars/dsarho` | README + meta + tree + src + user repos | audited |
| 7 | `zenodo:25848114` — PolySatElim | md + `.lean` + receipt + sources + meta | audited (Law-2 + Law-3) |
| 8 | `arxiv:2612.47081v1` — Dyson/1D RSB | `raw/arxiv_2612_47081v1.html` | audited |
| 9 | Quanta — strange physics that gave birth to AI | `raw/quanta_strange_physics_ai.html` | audited |

---

## Portal 1 — `arxiv:2612.47880v1`: ATR₀ does not prove Fraïssé's conjecture

**Author:** Alakh Dhruv Chopra (Ghent). **Field:** reverse mathematics / proof theory (math.LO).

**Main theorem (Theorem 3):** Over `RCA₀`, `ATR₀` does **not** prove Fraïssé's conjecture `FRA` (countable linear orders are wqo under embeddability), nor that signed trees of rank below `ω²` (`ST_{ω²}`, ≼) are wqo.

**Mechanism / operators:**
- **Signed trees** (Montalbán): well-founded subtrees of `Seq` (finite sequences of positive naturals) with a sign function `s_T : T → {+,−}`, ordered by sign-and-extension-preserving **homomorphisms** `T ≼ T′`. By Montalbán, wqo of `ST` ≡ `FRA`.
- **Well-founded trees `T^ω(Q)`** with ordinal ranks on internal vertices strictly increasing away from root; inductive quasi-order `≤_T` (Def 6) and rank-shifted variant `≤_T^ν` under weakly-increasing partial maps `ν` (Def 7).
- **Dependent sequences** (Def 9): finite sequences `⟨x₀…x_{n−1}⟩` with `x_i ∈ T^i(Q)` — ranks in `x_i` refer to earlier indices. Ordered by `⊑` via weakly-increasing `ν : |x|→|y|` (Def 10). This is the **central intermediate representation**.
- **Order-reflecting maps (the bare operators):**
  - `S :` dependent sequences over `T^ω(2̄)` → `ST_{ω²}`, `S(x) = {σ ∈ Seq | x[σ] defined}`, sign = label of leaf `x[σ]₀`. Theorem 21: `S(x) ≼ S(y) ⟹ x ⊑ y` (order-reflecting), rank bound `ρ(σ)=ω·#x[σ]+|x[σ]| < ω²`.
  - A second order-reflecting map from the **ordinal notation system for `Γ₀`** → dependent sequences (§4.2), and from the **small Veblen ordinal `ϑ(Ω^ω)`** notation system → dependent sequences (§5).
- **Chain:** wqo(`ST_{ω²}`) ⟹ well-ordering of `Γ₀` notation system (Theorem 1) — and `ATR₀` does not prove `Γ₀` is well-ordered. Hence `ATR₀ ⊬ FRA`. Extended: wqo(`ST_{ω²}`) ⟹ well-ordering of `ϑ(Ω^ω)` (Theorem 4.1); `FRA ⟹ KT(ω)` (Kruskal, unlabelled trees) (Theorem 4.2); `(Π¹₂-BI)₀ ⊬ FRA` (Theorem 4.3).

**Proof-theoretic ordinal / separation:** `FRA` sits strictly above `ATR₀` (proof-theoretic ordinal `Γ₀`) and below `Π¹₁-CA₀` (Montalbán upper bound; improved by Freund to partial impredicativity). Shore: `FRA ⟹ ATR₀` over `RCA₀`. This paper closes the clote conjecture negatively: **`ATR₀` and `FRA` are NOT equivalent** — `FRA` is strictly stronger. Consequence: `ATR₀ ⊬` "3̄ is `Δ²₀`-bqo".

**Convergence with Foundation-0/math0 & [REDACTED_SECRET:private_org_ref] (root-isolation, Laver-table, ordinal hierarchy):**
- **Thematic resonance (strong):** ordinal notation systems (`Γ₀`, `ϑ(Ω^ω)`), well-foundedness operators, tree unfoldings, and wqo/bqo hierarchies are the exact subject-matter of the `[REDACTED_SECRET:private_org_ref]` ultrametric / thin-tail-cone and `math0` root-isolation / Laver-table threads. The *concept* of an order-reflecting map into a well-founded tree rank hierarchy is the same species as root-isolation certificates.
- **Exact operator transfer: `NO_FORCED_LINK` (Stage A).** The specific bare operators — dependent sequences `⊑`, the `S` map into `ST_{ω²}`, rank function `ρ(σ)=ω·#x[σ]+|x[σ]|` — have **no existing counterpart** in `math0`/`definition`. The interposition tool confirms: C1 matched `pure_math_formal` only on the generic primitive `asymptotic_complexity_constructivity` (keyword "lower bound"), score 2, against Farkas-peeling / point-charge Lean-certificate nodes that share **no operator** with signed-tree wqo. This is a genuine *new* mathematical object, not a transfer of an existing one. **Stage A→B verdict: candidate for a *new* [REDACTED_SECRET:private_org_ref] thread on wqo/ordinal-notation order-reflecting maps; not a convergence with existing operators.**

---

## Portal 2 — `github:poteto/brainmaxxing`: persistent memory & skill improvement

**Repo:** `poteto/brainmaxxing` (MIT, Python, ~2015 stars, 154 forks). **Tree:** `brain/` vault (index.md, principles.md, principles/*.md [16 principles], plans/, codebase/), `.agents/skills/{brain,reflect,ruminate,meditate,plan,review}/SKILL.md`, `.claude/hooks/{inject-brain.sh,auto-index-brain.sh}`.

**Concrete persistent-memory / skill-improvement mechanisms:**
- **Markdown vault as memory.** `brain/` is an Obsidian vault read at session start (hook `inject-brain.sh` injects `brain/index.md`), written at session end. Wikilink `[[section/file]]` resolution; index files are link-only; one-topic-per-file; <50 lines/note.
- **Learning loop (4 skills):**
  - `/reflect` — post-session; scans conversation for mistakes/corrections/preferences/gotchas; **routes** each learning to `brain/` (durable), to `.agents/skills/<skill>/` (skill issue), or to **structural enforcement** (lint rule/script/metadata flag — "encode-lessons-in-structure"). Durability test: "would this improve a *different* task?"
  - `/ruminate` — weekly; mines past conversation history (`extract-conversations.py`) for patterns `/reflect` missed; bootstraps a brain from existing history.
  - `/meditate` — audits & prunes; spawns auditor + reviewer subagents; distills **new principles** only if (1) independent, (2) evidenced by 2+ notes, (3) actionable; cross-references skills against brain for contradictions.
  - `/plan` / `/review` — principle-grounded phased planning and severity-numbered code/plan review.
- **Hooks:** `inject-brain.sh` (startup index injection), `auto-index-brain.sh` (rebuild index on `Edit|Write|Bash`).

**Open PRs (4, read-only):** #4 "Add OpenAI Codex support for shared brain vault" (vivekparekh8, cross-client vault + safety fixes for symlink/hardlink index attacks); #3 "Fix brain index hook dispatch and paths containing spaces" (S-hil — `PostToolUse` matcher must be tool names `Edit|Write|Bash` not path `brain/`); #2 snapshot fail-before-truncate; #1 harden extract-conversations/auto-index edge cases.

**Author's other public repos (SOP-10):** `poteto/noodle` (Go, 4238★, orchestrate agents using skills), `poteto/how` (1607★, architecture-explaining skill), `poteto/verification-skill-example` (478★), `poteto/hiring-without-whiteboards` (55k★). Pattern: **skills-as-code + agent orchestration** is this author's central theme.

**Honest comparison vs Mind Crystals (SOP-17) / KAIZEN / Foundation-0/n0sys#1:**
- **Convergence (real):** the reflect→brain→meditate→skill loop is structurally isomorphic to a Mind-Crystal write/consolidate/prune cycle and to KAIZEN's continuous-improvement ratchet. The **routing discipline** (brain vs skill-file vs structural-enforcement) and the **durability test** are the sharpest transferable operators — they prevent memory bloat, a known failure mode.
- **Divergence:** brainmaxxing is **plain markdown + shell hooks + subagent prompts** — no typed/verified memory substrate, no cryptographic receipt, no contradiction-detection beyond LLM-review. Mind Crystals (SOP-17) carry structured, receipt-backed state; n0sys adds a systems layer. brainmaxxing's advantage is **radical simplicity and cross-client portability** (PR #4 brings Codex onto the same vault).
- **Interposition (C2):** tool matched `architecture_silicon`/`optimization_quantization`/`physical_engineering` only on weak keywords ("loop"→recurrent_loop_state_transport, etc.), score 1 each. **Verdict: `NO_FORCED_LINK` at the silicon/operator pillar level** — the genuine comparison is cross-project (Mind Crystals/KAIZEN), not a hardware-operator transfer. The transferable operator is the **routing + durability-test discipline**, adoptable into SOP-17 as a pruning heuristic.

---

## Portals 3–5 — TRELLIS.3: VAE-free unified 3D generation by flow matching on explicit surface-displacement fields

**Sources:** site (`trellis3_site.html`), repo (`microsoft/TRELLIS.3`, MIT, branches `main`+`website`, inference-only release, weights gated), paper (`arxiv:2612.49085v1`, Xiang/Xu/Wang/Lv/Dong/Yang, Microsoft Research + Tsinghua + USTC).

**Exact technical architecture:**
- **Representation — Surface Displacement Field (no 3D VAE).** Each voxel center `p` stores displacement `d(p) = π_S(p) − p` to nearest surface point `π_S(p) ∈ argmin_{q∈S} ‖q−p‖₂`. Chosen over SDF (ill-defined for open/non-manifold), unsigned distance (averaging kills the zero level set between parallel planes), and surface-cell/O-Voxel (attributes undefined in empty cells). **Spherical parameterization** onto `𝕊³`: `φ(p) = (u·sin α(r), cos α(r))`, `α(r)=π·tanh(z+2z³)`, `z=r/τ`, `τ=8` voxels; field `G_Ω(p)=φ(p)/3`. Near surface the first 3 channels vary ~linearly and cross zero; 4th channel = 1 on surface → −1 far away. **Mesh extraction:** invert spherical map → sparse Marching Cubes at small positive isovalue → project vertices via predicted displacements.
- **Backbone — local–global 3D DiT.** Each `4×4×4` voxel block → space-to-depth + linear + 2× timestep-modulated SwiGLU → retains `4³` grid of 384-d local features (skip) **and** projects whole block to one 2048-d token for global attention. Trunk: 32 layers of 3D-RoPE self-attention + parallel cross-attention + SwiGLU FFN. Decoder modulates local skip features from the updated global token → full-resolution 4-channel field. 3.88B trainable + 2.43B frozen.
- **Decoupled conditioning (3 signals):** semantic `C_sem` (frozen Qwen3-VL-2B + DINOv3-ViT-L/16, global cross-attention); spatial `C_spat` (DINOv3 patches anchored at mean 3D surface position, sign-invariant voxelized PointNet for point clouds, windowed `8³`-block + 4-block-halo cross-attention with 3D RoPE); geometric context `C_geom` (clean context blocks encoded at `t=0` alongside noisy target at `t`, concatenated into one token stream, decode only target).
- **Flow-matching loss + Internal Guidance.** Linear interpolation `G_t=(1−t)G_Ω+tε`; velocity parameterized by direct clean-field prediction (JiT-style): `v*=ε−G_Ω`, `v̂_θ=(G_t−Ĝ_Ω)/t`. Loss `L_flow = E[‖v̂_θ−v*‖² + λ_ig‖v̂_θ^inter−v*‖²]`, `λ_ig=0.5`, where the intermediate estimate comes from a layer-4 head reusing the local decoder. Inference: Euler integration `t=1→0` with CFG + Internal Guidance (extrapolates final clean prediction away from intermediate to sharpen detail without extra trunk evals).
- **Agentic tool loop (the point of the paper).** All operations reduce to **conditional geometry generation within a target domain `Ω`** (full volume / local box / cavity / thin shell) under the 3 decoupled conditions. Same model composes at inference: coarse-to-fine high-res (4 stages: global gen → camera recovery → image-aligned refinement, windowed sampling), large-scale scene (refine shared layout / expand seed tile), reference-guided part decomposition, multi-turn local editing, generative reconstruction. **Vertical unification across resolutions** (up to 2048³) + **horizontal unification across tasks** + **composing operations**; cross-scale context transfer (App D.4).

**Latent-VAE failure modes avoided (explicit):** decode-then-re-encode between chained specialized models introduces **seams at edit boundaries** and **accumulated reconstruction error in regions meant to stay unchanged**. VAE-free explicit field + clean-context conditioning at `t=0` **preserves untouched regions without re-encoding drift** and supports **open/non-manifold** topology.

**Comparison vs HoloEmit / OptiFab / SiliSense / SpinorFlow (Stage A→B, strict):**
- **Genuine operator resonance (Stage A candidates):** (a) **explicit-geometry field as the diffusion state** (vs latent) — direct analogue of SiliSense/OptiFab explicit-surface representations; (b) **local–global packing** (block→token + skip) — analogue of multi-scale reuse in SpinorFlow/HoloEmit hierarchies; (c) **clean-context-at-t=0 conditioning** for region preservation — analogue of non-destructive edit operators; (d) **Internal Guidance** (intermediate-head velocity extrapolation) — a concrete, cheap detail-sharpening operator.
- **Interposition (C3):** tool matched `architecture_silicon` (recurrent_loop_state_transport, "loop"), `optimization_quantization` (convex_covering_packing), `physical_engineering` (kinematic_morphology_control) — all score 1, keyword-level. **Verdict: partial genuine resonance at the architecture pillar (explicit-geometry flow + local/global packing + region-preserving conditioning) but the auto-matched primitives are superficial. Stage A→B: the transferable bare operators are the surface-displacement field `d(p)=π_S(p)−p` with `𝕊³` spherical encoding, and the local–global block-packing with skip — both are concrete, auditable, and not yet present in HoloEmit/OptiFab/SiliSense/SpinorFlow. Recommend a focused operator-transfer audit; do not force a link on the agentic-loop framing alone.**

---

## Portal 6 — `github:CassOnMars/dsarho`: NFS-DL solver with custom Metal GPU kernels

**Repo:** `CassOnMars/dsarho` (MIT, Rust, 30★, created 2026-12-31). README: *"Highly-optimized NFS-DL solver with custom metal kernels… For security research purposes only."* Cargo.toml description: *"Ultra-optimized parallel Pollard's rho discrete logarithm solver for DSA (up to 1024-bit+)"* — i.e. **both** NFS-DL **and** Pollard-ρ.

**Concrete operators (from `src/nfs/mod.rs` doc + tree):**
- **Full NFS-DL pipeline over `F_p`:** `math` (signed BigInt, 64-bit modular arith, deterministic 64-bit Miller-Rabin, Brent Pollard-ρ cofactor splitting, 2D Gauss lattice reduction, rational reconstruction); `poly` (Cantor-Zassenhaus root finding mod p, distinct-degree factorization mod q); `polyselect` (monic balanced base-m, skewness + **Murphy-α** scoring); `schirokauer` (**exact Schirokauer maps** in `(Z/q²Z)[x]/(f(x))`, dropping `λ₀` to kill the spurious algebraic-norm kernel vector); `sieve` (**cache-tiled, NEON-accelerated** multi-threaded line sieve + special-q lattice sieve, 1-LP/2-LP cofactorization); `filter` (right-kernel duplicate removal, singleton pruning, **structured Gaussian elimination** weight-2/3 merge, exact back-substitution); `linalg` (**parallel block Wiedemann over `F_q`** + direct solver for merged matrices); `descent` (individual log via rational reconstruction + recursive special-q descent); `ntt`, `jl`, `mnfs`, `bernstein`, `driver`.
- **Custom Apple Metal GPU kernels (`src/metal/`):** `sieve.metal` (**Apple M1-Max on-chip threadgroup-SRAM special-q lattice siever**, **Franke-Kleinjung 2D lattice bucket siever**, **multi-width 192/384/512-bit**, **dual-side Granlund-Montgomery pre-filter**, stage-5 GPU cofactorizer; compile-time `NORM_W`∈{3,6,8}, `SIEVE_USE_BUCKETS` SRAM/hybrid); `cofactor_gpu.metal`, `dense_head.metal`, `linalg.metal`, `ntt_gpu.metal` (NTT), `polyselect.metal`, `rho.metal` (Pollard-ρ), `schirokauer.metal`.
- **Exact modular arithmetic:** `mont.rs`, `mont1024.rs`, `mont1024_asm.rs` (aarch64 asm Montgomery); ECM cofactorization `ecm_u126_scalar`, `ecm_u128_neon`, `ecm_u190_scalar`, `ecm_u192_neon`.

**Author's other public repos (SOP-10):** `rhoboat` (15★), `TripleRatchet`/`Wolfpack-Double-Ratchet` (C# double/triple-ratchet crypto), `Wesolowski-VDF` (C#), `eth-signature-verifier` (Rust), `snapchain` (Rust). Pattern: **applied cryptographic engineering + hardware acceleration**.

**Comparison vs Cyphrme/factoring-trust & SiliKernels / exact modular arithmetic (Stage A→B):**
- **Interposition (C4) — strongest hit of the drop.** Tool matched `architecture_silicon` **score 3** on primitives `hardware_memory_sparsity`, `gpu_tree_mcmc_swar_kernel`, `matrix_sort_hardware_crossover`; `optimization_quantization` **score 3** (`convex_covering_packing`, `discrete_sign_pruning_mask`); plus `pure_math_formal` (`spectral_inertia_duality` — Wiedemann), `historical_heritage` (`classical_exact_operators`), `verification_swarm`. These are **genuine operator-level matches**, not keywords.
- **Verdict: real Stage A→B candidate.** The transferable bare operators: (a) **Franke-Kleinjung 2D lattice-bucket sieve on threadgroup SRAM** with compile-time width specialization; (b) **Granlund-Montgomery dual-side pre-filter**; (c) **exact Schirokauer maps mod q²** (the `λ₀`-drop trick); (d) **parallel block Wiedemann over `F_q`**; (e) **aarch64-asm Montgomery `mont1024`**. These intersect SiliKernels bare-metal kernel work and the exact-modular-arithmetic thread directly. **Highest-EV systems transfer in this drop.**

---

## Portal 7 — `zenodo:25848114` PolySatElim: Law-2 Steelman + Law-3 Adversarial Audit

**Sources read in full:** `02_PolySatElim.md`, `03_PolySatElim.lean` (1657 lines), `04_PolySatElim.receipt.json`, `05_PolySatElim.sources.json`, `zenodo_25848114.json`.

### Law-2 Steelman — what IS genuinely proved, zero-axiom

- **Main theorem `decide_iff`:** `polyDecide cs = true ↔ (∃ b, satAll b cs)`. A constructive Davis–Putnam variable-elimination **decision procedure** for arbitrary CNF, taking only the clause list. Correctness via one-round soundness (`elimSound`) + completeness (`elimComplete`, using the `branchSplit` lemma) giving `elimSat_iff`, folded to `elimAll_sat_iff`; residue after full sweep is all-empty-clauses (`finalAllEmpty` via `sweep_complete`/`mem_catLits`); verdict reads empty-clause test (`sat_final_iff`).
- **Axiom status (verified):** `grep` for `sorry|admit|axiom|propext|Classical.choice|Quot.sound|unsafe|native_decide` → **only comments**, no occurrences in code. Receipt: `axiom_dependencies: []`, `zero_axioms_verified: true`, `paranoid_zero_axiom_verified: true` (6-checker suite: Lake, lean4lean, nanoda_bin, leanchecker-paranoid, con-leche, con-ron; `scoped_axioms_declared: 0`). Four concrete verdicts (`decide_emptyClause`, `decide_unitSat`, `decide_allFourExcluded`, `decide_oneFree`) proved `by decide` (kernel computation). **Caveat:** the zero-axiom claim is *declaration-scoped* and rests on imported custom modules `SFT.EchoContributions.{ResidualClauseMerging,Prelude,NatPrelude}` + sealed `SFT.{InformationScience.EncodingMaps, Mathematics.DiscreteObjects}` — the audit does not independently re-verify those imports here.
- **Genuine content:** a correct, fully constructive, kernel-checked DP-elimination SAT decider with explicit per-round size bounds (`elimVar_fsize_le` cubic, `elimVar_len_le` quadratic in the *current* working formula) and an explicit iterated envelope (`elimAll_env_bound`, `sweepFuel_bound`). This is a legitimate formal-verification artifact.

### Law-3 Adversarial Complexity Audit — does "linear round count" mask exponential blowup?

**Yes. Decisively.**

- **The shell game.** Title/abstract advertise "**linear round count** and run-side **polynomial** round envelopes." Both are *technically true per round* but compose to a **non-polynomial total**:
  - Rounds `=` literal-pool size (linear) — `varList_len`. True but irrelevant to total cost.
  - Per-round output cubic in current size `S`, quadratic in current clause count `m`: `envS(S,m)=S+1+(S·m+S)·m`, `envM(m)=m+m·m`.
  - **Total envelope `envFold` iterates these `n` times.** Since `envM(m)≈m²` and `envS≈S·m²`, iterating gives `m_k ≈ m^(2^k)`, `S_k ≈ S·m^(2^{k+1})` — **double-exponential** in the round count `k`. The paper's own "Honest Scope" concedes: *"the general closed-form bound is the iterated envelope rather than a fixed-degree polynomial of the input alone, and no theorem here claims otherwise."* The title nonetheless frames it as a step toward the P-vs-NP transport obligation.
- **`sweepFuel` undercounts real work.** `roundFuel cs = listLength cs + fsize cs + 1` counts only *scanning* the current formula. The dominant cost — computing `resolvents v cs`, a nested loop over positive×negative clause pairs each emitting a clause of size `O(|c|+|d|)` — is **not** what `roundFuel` measures. `sweepFuel_bound` bounds this undercounted metric by `n × envelope`; it is not a bound on actual computation time.
- **Empirical witness (exact replica of the Lean `elimVar`/`resolvents` semantics), chain formula** (each var in both polarities paired with all others):

  | n | init clauses | after r0 | after r1 | after r2 |
  |---|----|----|----|----|
  | 3 | 24 | 72 | 592 | 33,872 |
  | 4 | 48 | 168 | 2,008 | 365,408 |
  | 5 | 80 | 304 | 4,264 | 1,050,584 |
  | 6 | 120 | 480 | 7,360 | 2,089,400 |

  Clause count grows **exponentially** within 2–3 rounds on a 6-variable formula. (An earlier unbounded run **timed out at 120s** — the blowup is real and fast.)

- **Verdict:** The **correctness theorem is genuine and zero-axiom** (Law-2 passes, modulo the un-audited SFT.* imports). The **complexity framing is misleading** (Law-3 fails): Davis–Putnam elimination is a well-known **exponential-worst-case** procedure; "linear round count + polynomial per-round envelope" is a true-but-vacuous framing that masks double-exponential total growth, and `sweepFuel` does not measure the true resolvent-computation cost. The work is a valid *formalization* artifact, **not** evidence toward P=NP. **Do not cite it as a complexity advance; at most cite it as a zero-axiom DP-correctness formalization.**

---

## Portals 8–9 — Dyson/1D long-range spin-glass RSB + Quanta (spin-glass→AI)

**Paper:** `arxiv:2612.47081v1` — Franz, **Parisi**, Ricci-Tersenghi. *"Replica symmetry breaking in long-range spin glasses: the Dyson hierarchical model and the one-dimensional ring, with and without a random field."*

**Models & parameter regimes:** Ising spin glasses, Gaussian couplings with variance `r^(−ρ)` at distance `r`; Dyson hierarchical model + 1D Kotliar-Anderson-Stein ring; Gaussian random field `H` (possibly 0). Full range **`1<ρ<2`**, split at **`ρ=4/3`** (equivalently `σ=ρ/2=2/3`): `ρ<4/3` mean-field-like critical behavior; `ρ>4/3` non-mean-field (effective dimension `D_eff=2/(ρ−1)` from 6 down to 2).

**Exact main theorems:**
- **Theorem 1 (fluctuations at low T — the main, "unexpected" result).** For each `1<ρ<2`, any `H_max`, at low enough `T` and all `0≤H≤H_max`:  `(a/8)·T ≤ 𝔼[⟨q₁₂²⟩ − ⟨|q₁₂|⟩²] ≤ C·T`, uniformly in volume (volume threshold independent of `T`). I.e. the two-replica overlap **does not concentrate** — `P(q)` nontrivial, **RSB holds** — in zero field **and** in a field, for the full `ρ<2`. Linear-in-`T` vanishing matches PaT (Parisi-Talagrand) scaling.
- **Theorem 2 (concentration / edge of phase).** At high `T` or strong field, overlap variance is `O(1/N)` (trivial phase). Fluctuations persist up to fields growing as a **positive power of `1/T`**; destroyed for `H > const·1/T`.
- **Theorem 3 (explicit exponent, `ρ<4/3`).** An explicit exponent for the field scale in the mean-field region.
- **Honest non-results (stated):** does **NOT** compute `P(q)`; does **NOT** prove **ultrametricity**; cannot distinguish 1-step vs continuous RSB; constants far from optimal; Gaussian field only; 1D long-range only (not 3D Edwards-Anderson).
- **Proof operators:** **windows** and **marks**; **concavity in the variances**; a **window follows the system** (free-energy interpolation on a finite grid); **marks come in large groups** (induction over scales `ℓ→k`, tuning two couplings to tie three sectors); thermal-vs-total variance. These are **block-spin RG / real-space renormalization** operators.

**Quanta (portal 9):** Elise Cutts, "The Strange Physics That Gave Birth to AI" (2025-04-30). Historical/conceptual link: **Hopfield (1982)** borrowed spin-glass statistical mechanics to build associative-memory networks (memories as energy minima; "roll downhill"); **Hinton** → Boltzmann machines → deep learning; **Hopfield+Hinton 2024 Nobel (Physics)**. **Parisi's** RSB theory underlies the physics; modern thread: transformer attention is a member of the **modern Hopfield network** family (Krotov 2020+), **diffusion models as modern Hopfield networks**, "energy transformer" architecture. Spin-glass physics → memory → generative AI lineage.

**Bare-operator comparison (Stage A→B, strict `NO_FORCED_LINK`):**
- **vs `Foundation-0/continuum` (PR #110/#111 Equilibrium-as-Bedrock × Resolution-Horizon `R*`):** genuine thematic resonance — both concern whether an equilibrium/order parameter **concentrates** or **fluctuates** in a limit, and a horizon/scale (`R*` ↔ the `T`-dependent field scale `~1/T^α` beyond which fluctuations die). The Dyson result "fluctuations persist up to `H ~ (1/T)^α`, die for `H > const/T`" is a concrete **resolution-horizon** statement. **Stage A candidate:** map the `H`-vs-`T` phase boundary onto the `R*` horizon operator. Not yet an exact operator identity.
- **vs `[REDACTED_SECRET:private_org_ref]` (HEADLINER F ultrametric / multi-place thin-tail cone, `CatZeroCone + GaussianModel`):** the paper **explicitly does NOT prove ultrametricity** — so any link to an ultrametric cone is **`NO_FORCED_LINK`** on the ultrametric operator specifically. The honest resonance is at the **GaussianModel / overlap-distribution** level (`P(q)` nontrivial ↔ a non-delta overlap law), not the ultrametric tree. **Stage A→B: `NO_FORCED_LINK` on ultrametricity; candidate only on the overlap-fluctuation/Gaussian-field operator.**
- **vs SpinorFlow / Kadanoff RG / Moissanite-Labs deterministic inference & non-normal ratchet:** the **windows/marks + block-spin scale-induction** are genuine **Kadanoff-style RG** operators; resonance with SpinorFlow's RG thread and with non-normal ratchet (marks "come in groups" = a cooperative/non-normal locking phenomenon). **Stage A candidate** on the RG/block-spin operator; the determinism of Moissanite inference is a different axis (this is a *probabilistic* fluctuation result).
- **Interposition (C6):** tool matched `physical_engineering` score 2 on `physical_mechanics_field` — broad but thematically correct. **Verdict: genuine field-theory/RG resonance; exact operator transfer limited to (a) overlap-fluctuation scale `~T` and (b) block-spin RG windows/marks. `NO_FORCED_LINK` on ultrametricity (paper disclaims it) and on any deterministic-inference reading.**

---

## SOP-19 Turn-0 Interposition — summary of `interpose_hits.json`

Law-5 guard on every call: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`. Hits are **Turn-0 candidates**, not confirmed transfers.

| Cluster | Pillar hits (score) | Real operator hit? | Verdict |
|---------|--------------------|--------------------|---------|
| C1 proof-theory/ordinals | pure_math_formal (2) | No — keyword "lower bound" | **NO_FORCED_LINK** (new object, not a transfer) |
| C2 persistent-memory | arch_silicon(1), opt_quant(1), phys_eng(1) | No — keyword "loop" etc. | **NO_FORCED_LINK** at pillar level; real comparison is cross-project (Mind Crystals/KAIZEN) |
| C3 VAE-free 3D flow | arch_silicon(1), opt_quant(1), phys_eng(1) | Partial | **Stage A candidate** on explicit-geometry field + local/global packing; primitives auto-matched are superficial |
| C4 NFS-DL sieve/GPU | arch_silicon(**3**), opt_quant(**3**), pure_math(1), heritage(1), verif(1) | **Yes** | **Genuine operator hit** — strongest of drop |
| C5 SAT elimination | pure_math_formal(**3**), arch_silicon(1) | Yes (formal-cert), No (complexity) | **Genuine** on zero-axiom Lean-certificate operator; complexity claim **falsified** (Law-3) |
| C6 spin-glass RSB | phys_eng(2) | Partial | **Stage A candidate** on overlap-fluctuation + block-spin RG; **NO_FORCED_LINK** on ultrametricity |

---

## Ranked Codex-Ultra follow-up strike menu (Top 3 highest-EV unlocks)

### 1. dsarho → SiliKernels / exact-modular-arithmetic operator transfer (Portal 6) — **highest EV**
- **Unlock:** port the **Franke-Kleinjung 2D lattice-bucket sieve on threadgroup SRAM**, **Granlund-Montgomery dual-side pre-filter**, **exact Schirokauer maps mod q² (λ₀-drop)**, and **aarch64-asm Montgomery `mont1024`** into SiliKernels; use **parallel block Wiedemann over `F_q`** as the linalg backend for `Cyphrme/factoring-trust`.
- **Kill gate:** a standalone Metal/NEON kernel that sieves a fixed special-q lattice at 384-bit width and matches a scalar reference count **exactly** (bit-for-bit relation yield) within 2× of dsarho's reported throughput; Montgomery `mont1024` must pass a 1024-bit modexp differential test vs GMP.
- **Falsifier:** if the FK-bucket/SRAM sieve cannot reproduce relation yields on a small test modulus, or the Schirokauer `λ₀`-drop introduces a kernel vector, the transfer is void.

### 2. TRELLIS.3 explicit-geometry flow operators → HoloEmit/OptiFab/SiliSense (Portals 3–5)
- **Unlock:** adopt the **surface-displacement field `d(p)=π_S(p)−p` with `𝕊³` spherical encoding `α(r)=π·tanh(z+2z³)`** as an explicit-geometry diffusion state, and the **local–global block-packing (block→token + skip)** with **clean-context-at-t=0** region preservation, into the explicit-geometry thread.
- **Kill gate:** a minimal flow-matching run on the displacement field that (a) preserves a held-out region **bit-exactly** under a local edit (no re-encoding drift) and (b) extracts a manifold mesh via sparse Marching Cubes + displacement projection at 128³ within a fixed step budget.
- **Falsifier:** if the spherical encoding's zero-crossing does not yield a clean level set under interpolation between two parallel surfaces (the paper's own Fig 2 test), or region preservation leaks beyond the target domain `Ω`, the operator does not transfer.

### 3. PolySatElim zero-axiom DP-correctness as a *formalization* pattern (Portal 7) — **with the complexity claim struck**
- **Unlock:** reuse the **constructive, zero-axiom, declaration-scoped DP-elimination correctness proof** (`elimSat_iff` via `elimSound`/`elimComplete`/`branchSplit`) as a *template* for a `Foundation-0/math0` verified decision-procedure certificate — **explicitly disclaiming any polynomial-time/P-vs-NP reading**.
- **Kill gate:** independently re-verify the module **including** the imported `SFT.EchoContributions.*` and sealed `SFT.*` modules under `leanchecker-paranoid`, confirming `collectAxioms = []` closure-wide (not just declaration-scoped); reproduce the four kernel-computed verdicts.
- **Falsifier:** any `sorry`/axiom in the transitive import closure, or a demonstrated input on which `polyDecide` disagrees with brute-force SAT, voids the artifact. (The exponential blowup witness already falsifies the *complexity* framing — that part is settled negatively.)

**Explicitly de-prioritized / NO_FORCED_LINK:** Portal 1 (ATR₀) is a genuine new reverse-math result but shares **no existing operator** with math0/definition (new-thread candidate only); Portal 2 (brainmaxxing) transfers a *discipline* (routing + durability test) into SOP-17, not a pillar operator; Portal 8/9 ultrametric link is **NO_FORCED_LINK** (paper disclaims ultrametricity).

---

## Provenance & constraints
- All 9 portals audited from T0 evidence in `./raw/` + read-only `gh api` (trees, open PRs, user repos, file contents). **No 3rd-party PRs/issues opened. No `lake build`. No GPU jobs.**
- PolySatElim Python witness replicates the exact Lean `elimVar`/`resolvents` semantics; blowup table above is empirical.
- Interposition via `python3 -I -B tools/portal_ingest_interpose.py --json` × 6 clusters → `./interpose_hits.json`.
