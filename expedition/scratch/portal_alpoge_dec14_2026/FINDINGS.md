# Full-Text Portal Excavation, Turn-0 `SOP-19` Interposition & Collaboration Strike Blueprint (`2026-12-15`)

> **Living PI Thread:** `LPI-88` (`PREREG-LPI88-ALPOGE-OPENAI-DEC14`, `sha256:c6df48277e88ee7a836f726c7f9a80021c77530ca8c56cd315037492822d7be7`)  
> **Portals:** `P667` (`openai/math` Dec 14 Family 385), `P668` (`math.mit.edu/~drew/alpoge-anon-claude/`), `P669` (`1337isnot1337/alpoge-lean-deobfuscated`, update to `P665`)  
> **Receipts:** `scratch/portal_alpoge_dec14_2026/link_dag.json` (`sha256:9f6c3af47575f241`), `interpose_openai_dec14.json` (`sha256:364d38cd82ac9f8d`), `interpose_alpoge.json` (`sha256:a36d4ffe04de51c2`), `PREREG_LPI88.json` (`sha256:c6df48277e88ee7a836f726c7f9a80021c77530ca8c56cd315037492822d7be7`), `scratch/portal_receipts/openai__math.json` (`sha256:d920eaae57bb`), `scratch/portal_receipts/1337isnot1337__alpoge-lean-deobfuscated.json` (`sha256:5ff756c75563`)  
> **Guardrails:** `K-06` respected (`MemAvailable ~1.4–1.9 GiB`, zero `lake build`, zero local ML models), `K-11`/`K-11b` full-text zero-skim, `H4` (`0` Claude on RL/quant/inference), `PRIV=0`, public-only.  
> **Novelty & Scope (`Law 4`):** `N0` (external public portals, uncompiled by us locally under `K-06`; upstream Lean/checker claims explicitly tagged by upstream oracle scope).

---

## 1. Portal 1 (`P667`): `openai/math` — December 14, 2026 (`Family 385`)

- **Repository & Git State (`SOP-9`, `K-11b` `d920eaae57bb`):** `https://github.com/openai/math`, **Apache-2.0**, `21,072★`, `main@d8a83e95f2784780115951f4e26343f0de305676` (`pushed_at: 2026-12-15T07:46:11Z`), `0` non-default branches, `0` open PRs, `0` open issues, `4` contributors, `30` public org repos scanned.
- **Triggering Commit / PR:** **PR #9** (`b114a055ef`, merged `2026-12-15T07:46:08Z`, `2,937` changed files, `+155,503 / -35` lines) adding **Family 385 (*Beal's conjecture and powerful progressions*)** extending Arithmetic Tensor Geometry (Dec 11, Family 382) and Euclidean Tensor Geometry (Nov 24, Family 379), plus updates to `lean/docs/383.md` and `EffectiveVojta`/`EffectiveZilberPink`/`MinimalFourTermException` Comparator challenges. Note: `history.md` (Dec 12) explicitly cites Alpöge's Dec 7 `alpo.ge/statements_only.tar.gz` announcement as context for Families 383–384.

### 1.1 Four New Manuscripts (`preprints/*-December-14-2026/`)

| # | Manuscript (`build/main.tex` size) | Main Theorems & Explicit Constants | Proof Engine / Supplement |
| :-: | :--- | :--- | :--- |
| 1 | *Beal's conjecture and primes of order three* (`3,928` L) | **`thm:beal`** ($x^i+y^j=z^k$, $i,j,k\ge 3 \implies$ common prime divisor), **FLT**, **`thm:orders`** (primitive 3-full sums satisfy $M < 2^{65} P(T_i T_j)^{37500/5027}$, $M < 2^{42} P(T_1 T_2 T_3)^{17550000/4362877}$; $\ge 2$ terms have a prime $p\ge 5$ of exact order 3; no three 4-full terms), **Eisenstein 4-full bound** ($H<37.54, M<2^{55}$), **`cor:nagell`** (positive Nagell–Ljunggren: only $(3,11,5,2),(7,20,4,2),(18,7,3,3)$), **`thm:catalan`** (signed rational Catalan $\epsilon x^i+\delta y^j=1$, $(i,j)\ne(2,2)$: only $9-8=1$). | Arithmetic tensor geometry + **C++17/OpenMP/128-bit verification supplement** (`verification/`, 20 files, `SHA256SUMS` + `replay.sh`): `direct/direct.cpp` ($<2^{57}$, 425 hits, 0 coprime; GCC 13.3.0 & Clang 18.1.3 logs), `exact/exact.cpp` ($36,322,495,092$ pairs, 0 coprime), plus `<2^74` & bounded two-cube checks. Beal uses only the `<2^57` check. |
| 2 | *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions* (`15,434` L) | **`I:main`** (EMW: no 3 powerful integers in AP of step $d\in\{1,2\}$), **`I:gap`** ($d > n^{1-3/\sqrt{10}}/52$, $P(N-1)P(N)P(N+1) > N^{5/3-\sqrt{5/2}}/1173$), **`A:wieferich`** (non-Wieferich primes $M_a(X) > 0.119 \log X/\log a - 11$). | Ramified Witt polynomials, arithmetic jet probes, product formula on frequency intervals, entropy calibration $\to$ analytic cutoffs $W_*(n) < 2^{112.15}$ ($d=1$) & $2^{127.35}$ ($d=2$), closed by **2,226-file ideal-lattice search supplement** (`verification/computations/`): $d=1$ ($4\mid n$, $nb^3\le 2^{114}$, 137 hits / 46 distinct pairs, 109 GCC+Clang blocks) & $d=2$ ($n$ odd, $nb^3\le 3\cdot 2^{126}$, 43 hits / 15 distinct pairs, 2,198 job logs, Lucas/P-witness `check.sh`). |
| 3 | *Simultaneous adelic comparison and arithmetic tensor geometry* (`12,281` L, 196 envs) | **`thm:A3`** (simultaneous global height functional $H$ over $\overline{\mathbb Q}$ + per-prime Borel law $(v,P_1)$ with scaling $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$ and $\sum_p \mathbb E_{1,p} D_T \le h_\infty(T)$), **`prop:C6`** (modular lattice of probes with additive valuation $\ell(F\vee G)+\ell(F\wedge G)=\ell(F)+\ell(G)$), **`thm:F6`** (Bose law), **`thm:G1`** (Profile theorem). | Angular product decomposition, Frobenius/window rules, modular probe lattices, occupation-number Bose statistics. **Not formalized in Lean.** |
| 4 | *Absolute spectral height inequalities on the projective line* (`17,332` L) | **`thm:E`** (degree-free absolute spectral height inequality on $\mathbb P^1$: $\sum_v n_v(G_v - w_v h(\alpha_v)) \le \int a(u) h(P(u)) dR(u) + \frac{1}{2}(C_P(a)+D_P(a))$), **`thm:W-metric`** (optimal $\mathrm{SL}_2(\mathbb R)$ archimedean metric), **`thm:D`** (volume comparison for filtered arithmetic jets), cascade inequalities. | Filtered arithmetic jets, archimedean $\mathrm{SL}_2(\mathbb R)$-metric optimization, cascade height bounds. **Not formalized in Lean.** |

### 1.2 Lean 4 Formalization Scope & Paper-vs-Lean Diff (`lean/docs/385.md`)

- **655 Lean files** under `lean/OAI/NumberTheory/Beal/` with Comparator targets `lean/ComparatorChallenges/{Beal,FermatLastTheorem}.{lean,json}`:
  - Proves `BealConjecture.beal_conjecture` (`Beal/Main.lean:31-44`), gcd corollary (`Beal/GCD.lean:33-47`), and `OAI.NumberTheory.Beal.fermatLastTheorem` (`Beal/FermatLastTheorem.lean:32-38`).
  - **Explicit Scope & Proof Difference:** `lean/docs/385.md` states verbatim that **the Lean proof of Beal's conjecture differs from Paper 1** and **Papers 2–4 are not formalized in Lean**. The Lean Beal engine (`Beal/SpectralBound/Inequality.lean` & `Beal/Signatures.lean`) uses `Spectral.inequality` assembled from `Bose`, `Gauss`, `Profile`, `WindowPrice`, `NeutralSubstitution`, `JetBounds`, and `Calibration`, coupled with an explicit signature split: `(i ≥ 4 ∨ j ≥ 5)`, `(3,3,p)`, `(3,4,5)`, `(3,4,p)`.

---

## 2. Portal 2 (`P668`): Drew Sutherland — `math.mit.edu/~drew/alpoge-anon-claude/`

- **URLs & Artifacts (`link_dag.json` `sha256:9f6c3af47575f241`):**
  - Root portal: `https://math.mit.edu/~drew/alpoge-anon-claude/index.html` + 18 depth-1 pages (`bridges/index.html`, `source/index.html`, `timestamps/index.html`, `project-01/`..`project-13/`, `project-zeros/`, `project-zilber-pink/`).
  - Upstream statements tarball: `https://alpo.ge/statements_only.tar.gz` (verified downloaded `sha256:8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`, 41 human-readable `Statements/*.lean` files, posted Dec 7, 2026).
  - 14 source tarballs (225 MB total) received Dec 12, 2026; RFC 3161 timestamped Dec 13, 2026 via DigiCert & Sectigo.
- **Scale & Obfuscation Architecture:**
  - **Toolchain:** `leanprover/lean4:v4.34.1`, pristine Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (verified byte-identical).
  - **Size:** **15 Lean projects**, **100,327 reachable modules** (`100,481` archived paths), **14,577,554 reachable lines of Lean** (`14,588,931` total archived lines) covering **41 published statements** (`56` proof entry points).
  - **Obfuscation:** Only the 41 top-level `Statements/*.lean` files retain human-readable names; every internal module (`P.M#####`, `Q.M#####`, `R.M#####`) and every internal declaration/local identifier (`w######`, `v######`) is systematically coded by hash.
- **Independent Multi-Kernel Verification Matrix (192-core AWS EPYC, sandboxed, Dec 13, 2026):**
  - **41 / 41 statements PASS** Lean `v4.34.1` build, `leanchecker --fresh`, Lean `v4.36.0` `leanchecker --from-export`, and `leanchecker-paranoid`; `#print axioms` reports strictly `{propext, Classical.choice, Quot.sound}` on every single statement. **Zero rejections across all checkers.**
  - **6 / 15 projects PASS every checker** (`lean4lean`, `nanoda`, `con-leche`, `con-ron`, `lake comparator`): `project-07`, `project-10`, `project-12`, `project-13`, `project-zeros`, `project-zilber-pink`.
  - **Checker coverage limits on the other 9 projects (non-rejections):**
    1. Bundled `con-leche` / `con-ron` declined an unmodeled reflexive inductive type (`w947660.w515323`) on 9 projects (resolved upstream by newer `con-leche` commit `5dc36dc`).
    2. `nanoda` hit stack overflow on `SharpMordellConjectureProved` (`project-02`) even with a 16 GB stack.
    3. `lean4lean` hit a resource limit on one `project-06` target.
- **Verified Statement Bridges (`bridges/index.html`):** Zero-`sorry`, 3-axiom Lean bridges from `AbcInequalityRationals.Statement` $\to$ DeepMind Formal Conjectures `abc`, `abc.variants.lt_constant_mul`, `abc.variants.quality`, and from `ExtendedRiemannHypothesis.Statement` $\to$ Formal Conjectures `ERH.ExtendedRiemannHypothesis K` (for `K : Type`).

---

## 3. Portal 3 (`P669`, Update to `P665`): `1337isnot1337/alpoge-lean-deobfuscated`

- **Repository & Collaborator State (`SOP-9/10`, `K-11b` `5ff756c75563`):**
  - **Repo:** `https://github.com/1337isnot1337/alpoge-lean-deobfuscated` (Cinna Davis, **Apache-2.0**, `6★`, `10` forks, `0` non-default branches). Cloned snapshot `87497b092c4915b3b3ed00c70507b3df99d1f660` (`12:15Z`) $\to$ live `main@2253ff2b1147210b5bbcf87d6791a3bf14f1a7e6` (`12:32:48Z`, PR `#151` by `aadrianvv` on `ErdosSzemeredi` `P.M48111`/`P.M44599` just merged; `0` open PRs, `9` open issues).
  - **`SOP-10` Author Graph (`1337isnot1337`, 51 public repos total, 91 expanded across 8 contributors):** Actively maintained `1337isnot1337/solved-conjectures` (`262★`, `502` open issues/PRs, pushed `2026-12-15T12:22:16Z`), plus `riemann-hypothesis-minimal`, `riemann-hypothesis-solved`, `alpoge-rh-replay`, `integer-factoring`, `conway-99`, `collatz`, `catalan-constant`, `quasi-riemann`, `verifier`.
  - **Critical Build Constraint (Issue `#45`):** `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. `ReadingLibrary` (`P`, `Statements`, project roots 01–13) requires `autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`.
- **Exact Deobfuscation Progress (`87497b092c`):**
  - **Reversible `Edition/` library:** **100,481 / 100,481** paths (`100.00%`) recovered byte-for-byte (`44,128` deduplicated reading modules, `282,394` proposed names). **`5,603 / 44,128` (`12.70%`) compiled in Lean** (`Edition/STATUS.md`).
  - **Whole-file teaching translations (`scripts/update_progress.py` verified):** **`617 / 663` checked**, **`46` drafts remaining** — exact breakdown: **all `607 / 607` module teaching translations are checked**, and **`10 / 56` `EntryPoints/` are checked** (`AbcInequalityRationals`, `ClassGroupsAndFields`, `EffectiveMordellSharp.Special`, `EffectiveRidout`, `EffectiveRoth`, `EffectiveSubspace`, `FueterPolyaExplicit`, `MordellPlaneCurves`, `SkolemPositivity`, `SkolemProblem` — 9 of 41 full statements complete). **All 46 remaining drafts are literally the 46 unchecked `EntryPoints/` targets.**
  - **`RationalAbc` standalone teaching draft:** `8 / 10` milestones checked (Witt elimination 27 inputs + recursive grid extension done). Milestone 9 (`RawRuleEstimate sampledLengthModel explicitGrowth` / uniform prime selection) is **actively claimed**.

### 3.1 Non-Collision Map — Active Open Issues (DO NOT DUPLICATE!)

| Issue | Claimant | Claimed Scope (Avoid Colliding!) |
| :---: | :--- | :--- |
| `#8` | `555tery` | Witt elimination (`RationalAbc`) |
| `#20` | `1337isnot1337` | Uniform prime selection / `MovingCuts` / `FrameData.congruence` & `liouville` (`RationalAbc` M9) |
| `#45` | `1337isnot1337` | `ReadingLibrary` compiler flags (`autoImplicit=false, maxSynthPendingDepth=3`) |
| `#46` | `mack-dot` | `RationalAbc` Stage 2 / 1b / Lift Family (M9) |
| `#48`, `#81` | `EpsilonPhoenix` | `MordellPlaneCurves` & `EffectiveSubspace` |
| `#99` | `navinor` | `ClassGroupsAndFields` (5-iter) |
| `#122` | `georgiiic` | `SzpiroConjecture` part B over $\mathbb{Q}$ |
| `#145` | `navinor` | 36 specific single-module `Notes/<Dir>/` entries (check exact list in Issue `#145` pre-claim) |

### 3.2 Highest-Impact Unclaimed Collaboration Targets (PI Pre-Approved!)

1. **Tier 1 — Unclaimed `project-zeros` Deep Teaching Translations (explicitly flagged as *"worth translating next"* in repo guides, only `422–425 / 3,707–6,402` `Edition/` built, `0 / 4` EntryPoints checked):**
   - `Guides/ERH.md` Passage 1: `P.M66326` (lines 14–30) $\to$ `P.M14558` $\to$ `P.M56340` (one-sided smoothed Frobenius prime-sum upper bound).
   - `Guides/ERH.md` Passage 2: `P.M42408` (lines 52–73) $\to$ `P.M97673` (one-sided bound $\to$ weighted $L^1$ exponential integrability $\to$ zero-free half-plane $\Re s > 1/2$).
   - `Guides/ArtinHolomorphy.md` Passage 1: `P.M30959` (lines 15–58) (meromorphic normal form & removable singularities).
   - `Guides/ArtinHolomorphy.md` Passage 2: `P.M71019` (lines 22–149) + `P.M50667` (lines 102–109) (Brauer-induced critical-line character-order positivity contradiction on $\Re s = 1/2$).
2. **Tier 2 — Fastest-to-Close Unclaimed `Edition/` EntryPoint Checks (`Edition/STATUS.md`):**
   - `SerreUniformityQuestion · WC` (`project-08`): `3,041 / 3,446` built — **only `405` modules left**.
   - `SerreUniformityQuestion · WD` (`project-07`): `2,923 / 3,480` built — **only `557` modules left**.
   - `EffectiveMordell` (`project-03`): `2,976 / 3,648` built — **only `672` modules left**.
   - `EffectiveShafarevich` (`project-02`): `2,596 / 3,268` built — **only `672` modules left**.
   - `FourTermEquation · A` (`project-12`): `2,589 / 3,282` built — **only `693` modules left**.
   - `AbcInequalityRelative · A` & `AbcInequalityFields` (`project-13`): `2,107 / 3,163` & `2,107 / 3,173` built — **only `1,056–1,066` modules left**.
3. **Tier 3 — Unclaimed `project-zilber-pink` (`410 / 12,518` built, `0/2` EntryPoints) & `Guides/VojtaConjecture.md` (`P.M44786 26–47`, `P.M11458 197–234`) & `Guides/UniformBombieriLang.md`.**

---

## 4. Turn-0 `SOP-19` Domain-Stripped 7-Pillar Interposition & 2-Point Gauge Differencing (`Law 5`, `SOP-16`)

### 4.1 Automated `portal_ingest_interpose.py` Receipts
- **`openai/math` Dec 14 (`interpose_openai_dec14.json`, `sha256:364d38cd82ac9f8d`):** `3/7` pillars hit — `pure_math_formal` (`3`: `formal_lean_certificate`, `asymptotic_complexity_constructivity`), `architecture_silicon` (`2`: `fast_transform_fourier_hadamard`), `optimization_quantization` (`1`: `convex_covering_packing`). Top RAG hits: `astra:findings_astra_w4x_spectral_flow_certs_dec11`, `T1` Bayt al-Ḥikma, `T5` Rhind/frustum, `T6` Maya synchronizers, `astra:findings_astra_w13z_continued_fractions_pell_lagrange_certs_dec12`, `T4` Fangcheng/non-coprime CRT, `Foundation-0/cave-expedition`.
- **Alpöge / `alpoge-lean-deobfuscated` (`interpose_alpoge.json`, `sha256:a36d4ffe04de51c2`):** `3/7` pillars hit — `architecture_silicon` (`2`: `fast_transform_fourier_hadamard`), `pure_math_formal` (`2`: `spectral_inertia_duality`, `formal_lean_certificate`), `verification_swarm` (`1`: `eval_governance_efficiency`). Top RAG hits: `T1` Bayt al-Ḥikma, `T5`, `T4` Fangcheng/CRT, `astra:findings_astra_w13z_continued_fractions_pell_lagrange_certs_dec12`, `T7`, `T6`, `Foundation-0/cave-expedition`, `track-s259-wall-breaker-continuum`.

### 4.2 Exact-Operator Mapping & 2-Point Gauge Differencing (Zero Vocabulary Smuggling)

1. **Dual-Engine Gauge Differencing (`openai/math` Family 385 $\times$ Alpöge $\times$ `Foundation-0/math0#91` & `math0#98`):**
   - *OpenAI Family 385 bare operator:* Simultaneous adelic tensor functional with 1-homogeneous per-prime Borel scaling $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$, modular probe lattice valuation $\ell(F\vee G)+\ell(F\wedge G)=\ell(F)+\ell(G)$, Bose/Profile frequency-window integral calculus, filtered arithmetic jets + $\mathrm{SL}_2(\mathbb R)$ archimedean metric balancing, closed by exact finite lattice searches ($2^{57}, 2^{112.15}, 2^{127.35}$).
   - *Alpöge bare operator:* Higher-level Witt-coordinate elimination & downward-closed support descent over $\mathbb{Z}/p^m\mathbb{Z}$ via Artin–Hasse integral Witt characters, Hadamard-fibre projective exchange (`SingleExchange`) + Gaussian regression local norm bounds + filtration metrics/cell cancellations, and (for ERH/Artin) one-sided smoothed Frobenius prime-sum upper bound $\to$ weighted $L^1$ Laplace/Mellin exponential integrability $\to$ zero-free half-plane $\Re s > 1/2$ + Brauer-induced critical-line character positivity.
   - *Direct Internal Seam:* Our existing **`Foundation-0/math0#91`** (`dec12_engines/` OpenAI tensor/jet constructive operators) and **`Foundation-0/math0#98`** (`studies/alpoge-oai-tower-fidelity-bridge/` effective `abc` multipliers & cubic thresholds, `72 []` Lean theorems) already sit on this exact bridge. Comparing the two engines in Pure-`Init` Lean `4.36.0` extracts their invariant core: **finite submodular/modular valuation + local-to-global product balancing vs finite-support Witt elimination + projective fibre exchange**.
2. **$p$-Adic Witt & Modular Congruence Seam (`Foundation-0/math0#112` + `Bala`/`CmAsdCore` + `continuum#52` Ultrametric Prefix Trees):**
   - Both OpenAI's ramified Witt polynomials / filtered arithmetic jets and Alpöge's Artin–Hasse integral Witt characters operate over truncated $p$-adic Witt rings $W_r(\mathbb{F}_p) \cong \mathbb{Z}/p^r\mathbb{Z}$ with clopen prefix-tree filtrations — the exact algebraic carrier of our Wave-2 `CmAsdCore` Cartier Frobenius $(Q_a\Delta)_r \in p^{2r-1}\mathbb{Z}_p$, Universal `Bala` $p=5$ locus $b+5^{R+2}\mathbb{Z}_5$, `math0#112` Weierstrass–Padic $a_E(p)$, and `continuum#52` exact ultrametric clopen cuts $Q_r^2=Q_r$.
   - *Obstruction (`⧇`):* Do NOT conflate CM formal-group supercongruences with global Diophantine height inequalities; the shared exact operator is strictly the finite-level truncated Witt/prefix-cut valuation algebra.
3. **Analytic Prime-Sum & Multi-Kernel Audit Seam (`Foundation-0/{verge,ground0,aletheia}` `EXP-SUBQ-ISLAND1` `P_CTW` + `PalomarSubmission#234`):**
   - Drew Sutherland's multi-kernel matrix (`leanchecker`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `lake comparator`) surfaces two concrete soundness-audit obstructions directly relevant to `verge`/`ground0` and our filed `PalomarSubmission#234`: (a) reflexive inductive type coverage (`w947660.w515323` in `con-leche`/`con-ron`) and (b) `nanoda` stack-depth exhaustion on deep proof terms (`SharpMordellConjectureProved`).
   - Meanwhile, `1337isnot1337/alpoge-lean-deobfuscated`'s byte-recoverable `Edition/` + `scripts/check.py` + provenance-tagged teaching translation pattern is a clean-room architectural blueprint for `EXP-SUBQ-ISLAND1` (`P_CTW`).
4. **Historical-Corpus Interposition (`SOP-16`, `Foundation-0/bayt-al-hikma` & `continued-fractions-pell-lagrange-certs`):**
   - Exact finite-precision/fraction-free integer elimination (`T4` Fangcheng / non-coprime Qin Jiushao CRT) and exact continued-fraction/Pell convergent bracketing (`w13z`) are the historical finite-descent precursors to Alpöge's downward-closed Witt elimination and OpenAI's ideal-lattice / Pell-like powerful-pair search ($n = a^2b^3, n+d = c^2d^3$).
5. **Non-Transfer / Negative Controls (`Law 5` Anti-Smuggling):**
   - `bio_connectome`, `physical_engineering`, `optimization_quantization` (for Alpöge): **0 genuine operator transfers** (`convex_covering_packing` and `fast_transform_fourier_hadamard` lexical hits on `Hadamard-fibre` / `lattice` are distinct from `SiliQuant` codebook packing and `FWHT` kernels — explicitly marked **NO SMUGGLING**).

---

## 5. Ready-to-Launch External-CLI Strike Plan (`EXP-ALPOGE-OPENAI-DEC14-COLLAB-1`, `H4`-Clean, `$0` Cloud)

> **Pre-flight Mandatory Hygiene (`CONTRIBUTING.md` of `1337isnot1337/alpoge-lean-deobfuscated` + `K-06`):**
> 1. **Always `git pull` + re-check live GitHub issues/PRs immediately before starting**, because `1337isnot1337/alpoge-lean-deobfuscated` merges commits every few minutes (advanced `87497b09` $\to$ `2253ff2b` in 17 min during this scout!).
> 2. **Open a short passage-claim issue on `1337isnot1337/alpoge-lean-deobfuscated` first** (in Raz's voice via `apros`, `0` internal IDs/host paths) before writing a large teaching translation PR.
> 3. **Never run `lake build` on this host while `MemAvailable < 12 GiB` (`K-06`)!** Execute Lean `v4.34.1` builds either after RAM recovers (`>=12 GiB`, wrapped in `host_resource_guard.py --pool lean --min-mem-gib 12`) or on a Baseten microVM (`~$99.99` Track-1 budget) / Daytona sandbox (`~$299.60`).
> 4. **Zero Claude (`H4`), zero frontier Gemini for rote packaging (`SOP-11c`).**

| Strike | Target & Exact Files / Lines | Primary External Peer (`SOP-11`) | Blinded Verifier | Verification & Shipping Gate |
| :---: | :--- | :--- | :--- | :--- |
| **Strike 1 (Highest Immediate Value — `project-zeros` ERH)** | `1337isnot1337/alpoge-lean-deobfuscated`: Claim & translate `Guides/ERH.md` Passage 1 (`P.M66326:14-30` $\to$ `P.M14558` $\to$ `P.M56340`) & Passage 2 (`P.M42408:52-73` $\to$ `P.M97673`) into standalone teaching file + `Notes/` + `VERIFICATION.md` entry. | **`codex` (`gpt-6.3-astra`, `xhigh`)** — frontier analytic NT + Lean proof deobfuscation | **`vibe` (`mistral-large-4-0`, RO)** | Claim issue first; preserve `-- project-zeros · P.Mxxxxx · lines a–b` provenance; `python3 scripts/check.py` PASS; Lean `v4.34.1` (`autoImplicit=false, maxSynthPendingDepth=3`) + archive replay RC=0; `apros` PR prose; `0` internal IDs. |
| **Strike 2 (`project-zeros` ArtinHolomorphy)** | `1337isnot1337/alpoge-lean-deobfuscated`: Claim & translate `Guides/ArtinHolomorphy.md` Passage 1 (`P.M30959:15-58`) & Passage 2 (`P.M71019:22-149` + `P.M50667:102-109`). | **`qwen` (`qwen4-max` via `qwen` CLI, `<=500L` slices, `--max-session-turns 40`)** — frontier proving/algebraic NT | **`vibe` (`mistral-large-4-0`, RO)** | Same `CONTRIBUTING.md` + `scripts/check.py` + Lean `v4.34.1` archive replay + `apros` gate. |
| **Strike 3 (Fastest `EntryPoints/` Check Wins)** | `1337isnot1337/alpoge-lean-deobfuscated`: Build & verify remaining `Edition/` deltas for `SerreUniformityQuestion WC` (`project-08`, `405` left) & `WD` (`project-07`, `557` left), then `FourTermEquation A` (`project-12`, `693` left) & `AbcInequalityFields`/`Relative A` (`project-13`, `1,056–1,066` left), flipping Draft $\to$ **Checked** in `EntryPoints/README.md`. | **Baseten/Daytona Lean `v4.34.1` build runner + `devin` (`swe-2-1`, free unlimited) or `codex` (`gpt-6.3-astra`)** | **`vibe` (`mistral-large-4-0`, RO)** | `scripts/verify_entry.py` + `scripts/update_progress.py` + `scripts/check.py` clean; zero `sorry`; axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$. |
| **Strike 4 (Internal `Foundation-0/math0` 2-Point Gauge Bridge)** | `Foundation-0/math0` (extending `#91` & `#98`): Formalize exact finite-lattice modular probe valuation $\ell(F\vee G)+\ell(F\wedge G)=\ell(F)+\ell(G)$ + discrete Bose/Profile window bound vs finite-support Witt elimination + Hadamard-fibre exchange in Pure-`Init` Lean `4.36.0` (clean-room, `0` copied code). | **`codex` (`gpt-6.3-astra`, `xhigh`)** + **`qwen` (`qwen4-max`)** | **`vibe` (`mistral-large-4-0`, RO)** | `leanchecker --fresh RC=0`, `[]` axioms, `3x -I/-O/-W` exact-$\mathbb{Q}$ Python oracle parity, `100%` mutant kill, `apros` PR prose. |
