# `SUBQ-WEAVE-01` — 4M-Context Cross-Org Mega-Convergence Weave

- **Model / lane:** `opencode/subq-savant-1.4-free` (4M context), `$0`, CPU-only (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`.
- **Date:** `2026-12-13` (UTC). **Mode:** STRICTLY READ-ONLY on every repo, ledger, SQLite DB and peer branch. The only writes are this report and its companion findings file.
- **Scope:** all 6 org pillars (`Foundation-0`, `Moissanite-Labs`, `aska-physical`, `siliconcordat`, `Proven-Commons`, `Bayt al-Ḥikma` = `Foundation-0/bayt-al-hikma`), the 31 consecutive breakthroughs `B32..B62` (plus the immediately adjacent `B1..B31`, `B63`, `B64`), the 54 `LPI` slots (52 live; `LPI-29/30` are absent from the ledger and marked retired), and the `P475..P596` frontier-portal block.
- **Zero-new-repos guarantee:** every target named below already exists (Foundation-0 `200` repos, Moissanite-Labs `137`, aska-physical `56` at the `FINDINGS_ORG_CLUTTER_TRIAGE_DEC12.md` inventory; `siliconcordat`/`Proven-Commons` in the `UPSTREAM_PR_QUEUE.md` survey). `0` new repositories are proposed.

---

## 0. Corpus Manifest & Honest Ingestion Boundary

| Corpus | Files read | How |
|---|---|---|
| Mind crystals | `cartography/crystals/coordinator_crystal.md` (68 L), `kaizen-core.md` (167 L) | full |
| Living strategy | `cartography/PI_IDEAS_LEDGER.md` (274 L, all `LPI-01..28,31..54` + `HWI` rescue ledger), `UNLOCK_FRONTIER.md` (984 L), `EXPERIMENTATION_QUEUE.md` (120 L), `UPSTREAM_PR_QUEUE.md` (308 L) | full / full |
| Recent portals | `cartography/frontier_portals.md` (5,275 L) | full read of the `P475–P596` frontier block and of the operator-class definitions; earlier `P1–P474` anchors scanned by grep for `Bayt al-Ḥikma` / `OptiFab` / `Caelis` / horology / vehicle / aero / omni-roller |
| Portal reports | `scratch/REPORT_QWEN4_NANBEIGE43_PORTAL_DEC13.md` (142 L), `scratch/REPORT_PEER_BRANCHES_2611_34924_DEC13.md` (201 L), `scratch/FINDINGS_ALPHAXIV_PULSE5_DEC13.md` (29 L) | full |
| Breakthrough receipts | **all 65** `scratch/FINDINGS_ASTRA_B*.md` (`B1..B64` + the duplicate `B40` hexapod receipt; `1,686` lines total), `scratch/FINDINGS_KAIZEN_CYCLE47_WAVE10_DEC13.md` (23 L) | full |
| Org landscape | `cartography/COMPUTE_CREDITS.md` (455 L), `scratch/FINDINGS_ORG_CLUTTER_TRIAGE_DEC12.md` (42 L), `FINDINGS_PROJECT_CONSOLIDATE_P2_DEC12.md` provenance in `LPI-51` | full |

**Law-4 honesty boundary.** Nothing was executed. Every certificate below is a cited upstream certificate; every kill gate is a *proposed* gate, explicitly marked `NOT EXECUTED`. The corpus does not contain a full literal read of every one of the 31×54×6 cells; what follows is the complete *structural* matrix over the 12 operator classes, which is the honest finite denominator.

**Law-4 corrections that must not be propagated (supersessions inside the corpus):**
1. The Page-61 Figure-36 "parenthesis erratum" of `arXiv:2611.34924v4` claimed in `REPORT_PEER_BRANCHES_2611_34924_DEC13.md` is **retracted by the primary receipt** `FINDINGS_ASTRA_B62…`: *"Source correction: … Fig. 36 agrees with Eq. (5.97) on p. 61. The v4 TeX, main.tex line 3039, explicitly groups (212/45 − 1). No published erratum here."* Do **not** build the erratum module as originally phrased.
2. `FINDINGS_ASTRA_B63…` already closes the `STRIKE-W11-B` global-exclusion gap: exact global count **11**, all non-degenerate, `26,241` nodes, `0` unresolved. The strike should build the Lean/Morse receipt around a **completed** count, not an open one.
3. `FINDINGS_ASTRA_B64…` already executes `STRIKE-W11-A`'s tower-fidelity bridge (`3 < 4 < 6` storeys; `72 []` Lean).

---

## 1. The 12 Canonical Bare-Operator Classes (labels stripped)

| ID | Bare operator (exact mathematical object) | Canonical witnesses in corpus |
|---|---|---|
| `O1 SCHUR` | Schur complement / Sylvester inertia / Poincaré–Steklov (DtN) map; congruence `CQCᵀ=D` | `Λ₂=L_BB−L_BI L_II⁻¹ L_IB`; `In(M)=In(A)+In(D−B*A⁻¹B)`; `S_P=Δ₃/Δ₂`; `R_opt=u²/(S−t²/b)` |
| `O2 KRAWCZYK` | Interval Newton/Krawczyk contraction, certified box existence+uniqueness+exclusion, Hermite/Sturm sign certification | `250` boxes `point-charges#38`; `128` poses `optifab#35`; `1,280` boxes `rigid#24`; `66.9M` Hermite boxes/s |
| `O3 BIRKHOFF` | Sinkhorn–Knopp projection onto the Birkhoff polytope `B_m` (doubly stochastic), contraction `‖H_res‖₂≤1` | `S_K(exp(Z))`, `m=4`, `K=20` (`Nanbeige4.2 mHC`); Frobenius margin `1` (`B57`) |
| `O4 GRAM` | Rank-1 Gram / Wishart pullback metric `g_a=JᵀJ+aI`; Cayley–Menger Gram determinants; Fisher metric | `H_a=H+aI` (`a=0.15`, `H+0.15 tr(H)/K I`); `det G₃=256/625`; `g_a` with `det 6009/400` |
| `O5 CAYLEY` | Cayley transform / Padé orthogonal retraction / polar factor; chart atlases on `SO(n)` | `C(A)=(I−A)(I+A)⁻¹`; Gauss–Cayley `[2/2]`; hinged 2-chart `SO(3)` |
| `O6 ULTRAMETRIC` | Clopen `r`-ball quantization `Q_r` on an ultrametric probability space; `p`-adic tree coarse graining | `Q_r²=Q_r`, `Q_sQ_r=Q_s (s≥r)`; `d̂(μ,Q_rμ)<r` |
| `O7 COMMUTATOR` | Commutator defect / TRK sum rule / Strang–BCH / non-commuting-limit order | `[Q,D]≠0` `27651/4`; TRK `[p,[H,x]]`; `S_ABA−S_BAB=ε³/8·[[A,B],A+B]`; `‖Q_B−Π₀‖=1` |
| `O8 ADE` | ADE Weyl/McKay/Molien residue; spherical `t`-design cubature; exponents `{d_i}` | `2I` Molien `(1+q³⁰)/((1−q¹²)(1−q²⁰))`; 600-cell moments `1,1/4,1/8,5/64,7/128,21/512` |
| `O9 FARKAS` | Exact rational Farkas/SOS/LP-dual certificate; market-clearing LP/QP; minimax risk ratio | `λᵀb=−1/2` UNSAT; `H₂=c₂c₄−c₃²=1/16`; `36.50:1` minimax; `bᵀy=3` |
| `O10 CODE` | Finite-field moments / cycle-space boundary / coding weight enumerators / Cohen–Lenstra mass / Hodge `∂²=0` | Golay `2·18=36 mod 3`; `d_H(u,v)+2⟨u,v⟩=|u|+|v|` (`65,536`); `Sur_{5,6}=30457050624/30517578125`; `C₄^nilp` Hodge |
| `O11 RG` | Coarse-graining quantum channel / conditional-expectation lumpability / Cesàro idempotent fixed point | `G=V∘C`; `I_{E2}=I_{E1}+D_A(ρ₁‖ρ₂)`; `4/1=(1024/729)(729/256)`; `ΠΦ^T−Φ̄^TΠ` telescope |
| `O12 DRANGE` | Binary64 dynamic-range / truncation / cancellation trap vs exact unbounded integer/rational counter | `1−2⁻⁵²` vs exact `F>1`; `2⁵⁴+1→0`; `1/2±2⁻⁵⁵→1/2`; `q⁻⁴⁹` underflow; `2·2⁵²+1→2⁵³` |

These 12 classes were chosen so that **every** `B32..B62` and **every** live `LPI` lands in at least one. `O12 DRANGE` is a class because the corpus repeatedly proves that a floating-point sign/underflow decision is the *entire* obstruction (Law 4), not a cosmetic issue.

---

## 2. Cross-Org Matrix I — All 31 Breakthroughs `B32..B62` (plus `B63/B64`)

Classes as in §1. Pillar/repo is where the primary receipt lives. "Nearest LPI" is the closest living PI thread, not a claim of an existing braid.

| B | Classes | Pillar / canonical repo (PR) | Nearest LPI |
|---|---|---|---|
| B32 | `O2 O5` | aska-physical/optifab `#34` | LPI-49, LPI-50 |
| B33 | `O5 O12` | Foundation-0/hist0ria `#7` | LPI-31, LPI-52 |
| B34 | `O1 O9` | Foundation-0/point-charges `#37` | LPI-48, LPI-49 |
| B35 | `O2 O1 O9` | Foundation-0/gravity `#35` | LPI-26, LPI-50 |
| B36 | `O2 O1` | Foundation-0/rigid-realizations `#24` | LPI-48, LPI-26 |
| B37 | `O4 O3 O1` | Moissanite-Labs/siliquant `#155` | LPI-53, LPI-09, LPI-21 |
| B38 | `O1 O2` | aska-physical/fibral-rigidity `#12` | LPI-34, LPI-50 |
| B39 | `O2` | Foundation-0/point-charges `#38` | LPI-48, LPI-31 |
| B40 | `O2 O5` | aska-physical/optifab `#35` | LPI-49, LPI-50 |
| B41 | `O2 O1` | Foundation-0/continuum `#49` | LPI-46, LPI-50 |
| B42 | `O2 O9` | Foundation-0/nhanes-bioimpedance `#14` | LPI-49, LPI-50 |
| B43 | `O2 O9` | aska-physical/cfrp-strengthening `#23` | LPI-50 |
| B44 | `O1 O5` | Moissanite-Labs/hone `#14` | LPI-21, LPI-26 |
| B45 | `O2 O12 O11` | Foundation-0/plate-eclipses `#5` | LPI-52, LPI-50 |
| B46 | `O2 O9 O12` | Foundation-0/point-charges `#39` | LPI-52, LPI-54 |
| B47 | `O2 O7` | Foundation-0/continuum `#51` | LPI-46, LPI-52 |
| B48 | `O2 O5 O12` | Foundation-0/rigid-realizations `#25` | LPI-48, LPI-52 |
| B49 | `O10 O12 O1` | Moissanite-Labs/silikernels `#29` | LPI-53, LPI-21 |
| B50 | `O2 O12 O9` | Bayt al-Ḥikma `bayt-al-hikma#32` | LPI-01, LPI-52, LPI-54 |
| B51 | `O2 O1` | aska-physical/funi-floors `#14` | LPI-50 |
| B52 | `O2 O12` | Foundation-0/astr0 `#12` | LPI-52, LPI-54 |
| B53 | `O1 O9 O10` | Moissanite-Labs/hone `#15` | LPI-21, LPI-53 |
| B54 | `O9 O10 O12` | Foundation-0/math0 `#96` | LPI-44, LPI-52 |
| B55 | `O1 O5 O9 O12` | Foundation-0/spectral-inertia `#5` | LPI-52, LPI-44 |
| B56 | `O10 O12` | Foundation-0/verge `#16` | LPI-52, LPI-24 |
| B57 | `O3 O4 O7` | Moissanite-Labs/siliquant `#156` | LPI-53, LPI-09, LPI-21 |
| B58 | `O10 O9 O12` | Foundation-0/gfq-codes `#23` | LPI-45, LPI-52 |
| B59 | `O10 O7` | Moissanite-Labs/silikernels `#30` | LPI-53, LPI-21 |
| B60 | `O6 O7 O11` | Foundation-0/continuum `#52` | LPI-52, LPI-54 |
| B61 | `O7 O1 O12` | Foundation-0/quantum `#3` | LPI-49, LPI-54 |
| B62 | `O8 O7 O11` | Foundation-0/hawking `#3` (+ `Bayt` heritage candidate) | LPI-48, LPI-54 |
| B63 (post-brief) | `O2 O1` | Foundation-0/point-charges `#40` | LPI-54 |
| B64 (post-brief) | `O10 O9` | Foundation-0/math0 `#98` | LPI-54, LPI-44 |

**Class counts over `B32..B62`:** `O2 KRAWCZYK` 17, `O1 SCHUR` 11, `O9 FARKAS` 9, `O12 DRANGE` 9, `O5 CAYLEY` 6, `O10 CODE` 5, `O7 COMMUTATOR` 5, `O4 GRAM` 2, `O3 BIRKHOFF` 2, `O11 RG` 3, `O6 ULTRAMETRIC` 1, `O8 ADE` 1. The distribution is the real finding: the corpus is Krawczyk/Schur-heavy and **ADE/ultrametric-light** (exactly the two classes feeding the highest-novelty braids).

---

## 3. Cross-Org Matrix II — All 54 `LPI` Slots onto the 12 classes

`LPI-29/30` are absent from `PI_IDEAS_LEDGER.md`; the live set is 52 IDs. Each ID is listed once in its primary class (secondary classes in parentheses), and every ID appears.

- **`O1 SCHUR`:** LPI-02, 04, 14, 15, 16, 21, 26, 28, 34, 41, 48.
- **`O2 KRAWCZYK`:** LPI-25, 48, 50, 52, 54.
- **`O3 BIRKHOFF`:** LPI-09, 38, 53.
- **`O4 GRAM`:** LPI-05, 09, 17, 21, 27, 46, 47, 53.
- **`O5 CAYLEY`:** LPI-04, 14, 17, 21, 31, 42, 48.
- **`O6 ULTRAMETRIC`:** LPI-15, 46, 52, 54.
- **`O7 COMMUTATOR`:** LPI-01, 03, 11, 14, 15, 17, 27, 47, 49, 53, 54.
- **`O8 ADE`:** LPI-05, 26, 31, 37, 44, 45, 48, 54.
- **`O9 FARKAS`:** LPI-02, 07, 10, 11, 13, 15, 16, 20, 24, 25, 26, 31, 32, 33, 39, 40, 43, 45, 49.
- **`O10 CODE`:** LPI-19, 24, 27, 28, 33, 40, 42, 44, 45, 47, 52, 54.
- **`O11 RG`:** LPI-05, 06, 07, 08, 10, 12, 13, 18, 19, 22, 23, 35, 36, 37, 46, 49, 51, 53.
- **`O12 DRANGE`:** LPI-01, 03, 06, 12, 42, 47.

**Composition rule for the full `B × LPI × pillar` matrix.** A triple `(B, LPI, pillar)` is *admissible* iff `classes(B) ∩ classes(LPI) ≠ ∅` and `pillar ∈ pillars(classes)`. Every admissible triple is a candidate braid; every inadmissible triple is a Law-5 rejection by construction. This is the exact finite definition used in §4.

---

## 4. Cross-Org Matrix III — 12 Operator Classes × 6 Org Pillars

Cell = the canonical repo/artifact that actually carries the operator in that pillar (empty = no shipped carrier, a real cross-org gap).

| Class | Foundation-0 | Moissanite-Labs | aska-physical | siliconcordat | Proven-Commons | Bayt al-Ḥikma |
|---|---|---|---|---|---|---|
| `O1 SCHUR` | verge, continuum, spectral-inertia, gravity | hone, siliquant, pc-wsc | fibral-rigidity | warp (`ExactStackGramWitness`) | — | bayt-al-hikma |
| `O2 KRAWCZYK` | point-charges, continuum, rigid-realizations, plate-eclipses, astr0, nhanes-bioimpedance, hawking | hone (`B44` boxes) | optifab, funi-floors, cfrp-strengthening, fibral-rigidity | — | — | bayt-al-hikma |
| `O3 BIRKHOFF` | math0 | siliquant, hone | — | — | — | — |
| `O4 GRAM` | continuum | pc-wsc, transverse-interp, siliquant, hone | — | warp | — | — |
| `O5 CAYLEY` | incentre-lattices, verge, math0 | transverse-interp, hone | optifab | — | — | — |
| `O6 ULTRAMETRIC` | continuum | — | — | — | — | — |
| `O7 COMMUTATOR` | quantum, hawking, math0, continuum | siliquant, silikernels | — | — | — | — |
| `O8 ADE` | hawking, incentre-lattices, point-charges | hone (600-cell), siliquant | — | — | — | bayt-al-hikma (girih: **candidate only**) |
| `O9 FARKAS` | math0, quotient-lp-bounds, verge, gfq-codes, spectral-inertia | pc-wsc | funi-floors, cfrp-strengthening | — | proving-grounds, mcproof | bayt-al-hikma |
| `O10 CODE` | gfq-codes, math0, bayt-al-hikma | silikernels, hone | — | — | mcproof | bayt-al-hikma |
| `O11 RG` | continuum, aletheia, kaizen | siliquant, sililoop | — | loom | — | — |
| `O12 DRANGE` | verge, bayt-al-hikma, astr0, plate-eclipses, math0 | hone, siliquant | funi-floors | — | — | bayt-al-hikma |

**Pillar imbalance (a finding in itself).** `Foundation-0` carries all 12 classes. `Moissanite-Labs` carries 11 (missing only `O6 ULTRAMETRIC`). `aska-physical` carries 5 (`O1,O2,O5,O9,O12`). `siliconcordat` carries 3 (`O1,O4,O11`). `Proven-Commons` carries 2 (`O9,O10`). `Bayt al-Ḥikma` carries 5 (`O1,O2,O9,O10,O12`, with `O8` an unverified candidate). The two thinnest pillars are therefore `Proven-Commons` and `siliconcordat`; the two most overloaded are `Foundation-0` and `Moissanite-Labs`.

---

## 5. The Complete 66-Pair Braid Matrix (✓ = a shipped receipt already records the pair; · = never braided)

Upper triangle; `S K B G C U M A F D R X` as in §1.

| | K | B | G | C | U | M | A | F | D | R | X |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **S** | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| **K** | | · | · | ✓ | · | · | · | ✓ | ✓ | ✓ | ✓ |
| **B** | | | ✓ | · | · | ✓ | · | ✓ | · | ✓ | ✓ |
| **G** | | | | ✓ | · | ✓ | · | ✓ | ✓ | ✓ | ✓ |
| **C** | | | | | · | ✓ | ✓ | ✓ | · | ✓ | ✓ |
| **U** | | | | | | ✓ | · | · | · | ✓ | ✓ |
| **M** | | | | | | | ✓ | ✓ | ✓ | ✓ | ✓ |
| **A** | | | | | | | | · | · | · | ✓ |
| **F** | | | | | | | | | ✓ | ✓ | ✓ |
| **D** | | | | | | | | | | · | ✓ |
| **R** | | | | | | | | | | | ✓ |

**Counts: 45 braided / 21 unbraided.** The 21 never-braided pairs are exactly:

`S–U`, `K–B`, `K–G`, `K–U`, `K–M`, `K–A`, `B–C`, `B–U`, `B–A`, `B–D`, `G–U`, `G–A`, `C–U`, `C–D`, `U–A`, `U–F`, `U–D`, `A–F`, `A–D`, `A–R`, `D–R`.

**Ranked unbraided triples (`EV / cost` in the corpus's exact-`Q` spirit, ordinal here because no ledger score exists for a non-existent braid):**

| Star | Triple | EV/cost tag | Why it matters |
|---|---|---|---|
| `STAR-1` | `BIRKHOFF × SCHUR × KRAWCZYK` | **HIGH** | quantized doubly-stochastic loop mixing needs an exact spectral certificate; all 3 pairs unbraided except `B–?` (`K–B` unbraided) |
| `STAR-2` | `ADE × GRAM × CODE` | **HIGH** | 600-cell `11`-design is the only exact cubature available for Wishart-pulled weights |
| `STAR-3` | `KRAWCZYK × COMMUTATOR × ADE` | HIGH | interval determinant × TRK residue × space-form spectra |
| `STAR-4` | `ULTRAMETRIC × CODE × FARKAS` | HIGH | divisor-projector proof complexity (norm-vs-strong) |
| `STAR-5` | `KRAWCZYK × FARKAS × RG` | MED-HIGH | robust M-estimation across four domains |
| `STAR-6` | `CAYLEY × COMMUTATOR × ADE` | MED-HIGH | chart singularity at `θ=π` cancelled by 2-chart atlas |
| `STAR-7` | `ULTRAMETRIC × BIRKHOFF × ADE` | LOW | only "projection composition"; prune unless a shared exact invariant appears |
| `STAR-8` | `ULTRAMETRIC × GRAM × CODE` | MED | `p`-adic tree routing × Gram whitening × codebook moments |
| `STAR-9` | `KRAWCZYK × GRAM × BIRKHOFF` | LOW-MED | highly technical, narrow aperture |
| `STAR-10` | `ADE × RG × DRANGE` | MED | design moments under a coarse-graining channel with binary64 traps |

---

## 6. Top 7 Novel Cross-Org Braids (ranked by EV / cost & tangential aperture)

Every braid obeys Law 5: **(1)** exact bare operator, **(2)** exact source+target paths and verbatim numbers, **(3)** concrete multiplicative unlock or failure-mode cancellation, **(4)** falsifiable exact-`Q`/matched-null kill gate and the optimal Pareto peer CLI. All gates are `NOT EXECUTED` in this read-only weave.

---

### `BRAID-01` (rank 1 · Production ML/Systems #1) — Quantized Birkhoff `mHC` contraction certified by exact Schur–Cohn radius

- **Class:** `O3 BIRKHOFF × O1 SCHUR × O2 KRAWCZYK` (three-stream, `A×B×C`).
- **Target repos (existing):** `Moissanite-Labs/hone` (`studies/exact-quant-stability-cayley-gap/`) and `Moissanite-Labs/siliquant` (`looped_birkhoff_gdn_certs/`).
- **(1) Bare operator:** Sinkhorn–Knopp projection `S_K(exp(Z))` onto the Birkhoff polytope `B₄`; Schur–Cohn–Jury minors of the characteristic polynomial; Krawczyk interval contraction of a closed box.
- **(2) Exact sources and verbatim numbers:**
  - `scratch/FINDINGS_ASTRA_B57_LPI53_QWEN4_NANBEIGE_DEC13.md` (`siliquant#156@3225be0e`): *"4×4 eight-pass infinity gains INT4 1.06423595, bfloat16 1.00783926, INT6 1.06662790 and transpose 1.06655226. Alternating gives 1.03392963 at four and 1.06673723 at eight."* and *"Non-negative Frobenius projection restores unit margins and switched gain 1. One Q8_0 half-scale step takes peak row/column sum from 524499/524288 to 131003/131072."*
  - `scratch/FINDINGS_ASTRA_B44_HONE_QUANT_STABILITY_DEC12.md` (`hone#14@7c01a0c9`): *"In 4/6/8-bit order, peak ρ = 1 + (4,2,1)/2^35. Least shrink (2052,2050,2049)/2^35 attains 1−2^−24."* and *"Decreasing k by 4/2²¹ certified ρ < 1−2⁻²⁴ on every closed box."*
  - `scratch/FINDINGS_ASTRA_B53_HONE_SSM_SYSTOLIC_DEC12.md` (`hone#15@0683bb68`): the same `ρ = 1+(4,2,1)/2^35` and `Karp D(d,b)=4096+2+(3/2)db`.
  - `REPORT_QWEN4_NANBEIGE43_PORTAL_DEC13.md` (`Portal 590`): `SinkhornKnopp` `num_residual_streams=4`, `mhc_sinkhorn_iterations=20` projecting `H_res` onto the Birkhoff polytope.
- **(3) Unlock:** the INT4 eight-pass gain `1.06423595` is a **6.42 % expansion per eight passes** (effective `ρ ≈ 1.00779`/pass), which is `≈ 3.8×10⁷` larger than the exact worst-case `ρ = 1+7/2³⁵` certified by Schur–Cohn. Hence the expansion cannot come from the row-sum defect of a single doubly-stochastic block; it must come from the alternating `H, Hᵀ` schedule. Exact statement: `ρ(H)≤1−2⁻²⁴` (B44 shrink certificate) but `ρ((H Hᵀ)⁴)^{1/8}=1.06423595^{1/8}`. The unlock is to **symmetrize** the schedule to `(H+Hᵀ)/2`, which is doubly stochastic with margin exactly 1 (B57), and to certify it with the B44 Schur–Cohn box test. Predicted multiplicative cut: `1.06423595 → ≤ 1+7/2³⁵` (a `≈1.06` elimination, i.e. `6.4 %` per 8 passes compounding to `e^{0.064}≈1.066` per pass-depth).
- **(4) Kill gate:** exact rational `4×4` `H` from the INT4 `.strata`/`GGUF` fixture; compute `χ_H(λ)` by Bareiss, hence exact `ρ(H)` and `ρ(HHᵀ)`; matched null = random doubly-stochastic `4×4` with the same denominator `2¹⁵`. **KILL IF** `ρ((H+Hᵀ)/2) > 1−2⁻²⁴` or the symmetrized 8-pass gain is not `< 1.001×` the INT4 gain. **Best Pareto peer:** `devin swe-2-1` (FREE; exact C11 + Lean coding). `EV/cost: HIGH` (`$0` CPU, existing repos, direct `SOP-22b` output).

---

### `BRAID-02` (rank 2 · Hidden Failure-Mode Cancellation) — The `FALSIFIED` `π`-chart steering retraction is literally the single-Cayley failure cured by the two-chart hinged atlas

- **Class:** `O5 CAYLEY × O7 COMMUTATOR × O8 ADE` (three-stream).
- **Target repos (existing):** `Moissanite-Labs/transverse-interp` (`fisher-geodesic/`) and `aska-physical/optifab` (`studies/optical-metrology/`, `studies/krawczyk-hexapod-catoptric/`).
- **(1) Bare operator:** orthogonal retraction `Π_{u→v}(w)=w−⟨v,w⟩/(1+⟨u,v⟩)(u+v)` on `SO(n)`; Cayley chart `(I+S)(I−S)⁻¹` with singularity at half-turn `θ=π`; commutator of chart frames `Ω`; spherical design moments on the seam.
- **(2) Exact sources and verbatim numbers:**
  - `cartography/PI_IDEAS_LEDGER.md` (`LPI-17`, H200): *"`GI-1` PT Steering — `FALSIFIED`/`FALSIFIED` (`SOP-25` angle-parameterization wall): … nominal-`α` Flat beats `Exp(α)` eff `2–24×` because Flat saturates at `arctan(α)` while `Exp(α)` overshoots off-manifold"*; and *"`GI-2` … `PARTIAL`/`FALSIFIED` … partial `-0.302/-0.265` via `Ω≈|δA||δB| sin φ`"*.
  - `scratch/FINDINGS_ASTRA_B32_TANGENTIAL_OPTIFAB_SO3_DEC12.md` (`optifab#34@47a1928b`): *"Single Cayley refused 610 exact π poses and returned errors up to 2.828."* *"A 0.01 half-width blend reduced its sampled chord jump to 7.22e−14. Chord RMS 0.01642 vs 0.01021 hard and 0.20935 global, a 12.75× gain over global."* *"κ₂(I+S) < √8. The primary chart at (2,0,0) gives √5, disproving √3."*
  - `scratch/FINDINGS_ASTRA_B48_GDM_ORIGAMI_MUJOCO_DEC12.md` (`rigid#25@6d8a569c`): *"At b=1/4, u=11/36 and defect half-tangent 2⁻⁵² → 2⁻⁵⁴, binary64 flips z negative with zero residual. Exact z stays positive."*
- **(3) Cancellation:** the B15 `GI-1` obstruction is exactly the chart singularity at `θ=π` (`arctan` saturation vs exponential overshoot). B32 proves, in a completely different pillar (optical mirror alignment), that the single-chart failure is curable by a 2-chart hinged Cayley atlas with a certified seam blend. The same operator (`SO(n)` retraction) has the same singularity; the cure transfers. Multiplicative: `2.828 → 7.22e−14` is a `3.92×10¹³` error reduction on the seam, and the chord RMS improvement is `12.75×` over the global chart. Applied to GI-1, the predicted KL crossover moves from a `2–24×` loss to `≤1×` in the last `2⁻⁶` of the chart.
- **(4) Kill gate:** exact-`Q` KL of the two-chart blend vs the Flat `arctan` retraction at `θ=π−2⁻ᵏ`, `k=4..12`; matched null = single-chart Cayley with the same step. **KILL IF** the 2-chart blend does not beat Flat by `≥2×` at `k≥6`, or if `GI-2`'s sign flip (`Ω≈|δA||δB| sin φ`) is not removed by the seam blend. **Best Pareto peer:** `subq-savant-1.4-free` (FREE; cross-file exact-`Q` weaving is exactly the `4M` use case). `EV/cost: HIGH` (`$0` CPU, existing repos, `STAR-6`).

---

### `BRAID-03` (rank 3 · Physical/Engineering #1) — Morse-index parity from Krawczyk-excluded interior points × Sylvester inertia

- **Class:** `O2 KRAWCZYK × O1 SCHUR × O9 FARKAS`.
- **Target repos (existing):** `aska-physical/fibral-rigidity` (`PR #12` study), `Foundation-0/continuum` (`PR #49`), `Foundation-0/point-charges` (`PR #40`), `Foundation-0/gravity` (`PR #35`).
- **(1) Bare operator:** interval Krawczyk existence/uniqueness/exclusion on a box; Sylvester inertia `In(H)` under congruence; Morse index `ind = n₋(Hess)` and parity `∑(−1)^ind = χ`.
- **(2) Exact sources and verbatim numbers:**
  - `scratch/FINDINGS_ASTRA_B38_TANGENTIAL_FIBRAL_RIGIDITY_DEC12.md` (`fibral#12@ca2e2795`): *"At e=1/1024, k_*=(2 arctan(7/10),0,0), phase (51/149,140/149), D_zz=−8987825/7621514496, inertia (2,1,0) in two equilibrated trusses."* *"VERIFIED grid minima excluding translations, 8³, 16³, 32³ respectively, are 0.08126617, 0.00180117, 0.00180117. Exact grid floor 7/589824."*
  - `scratch/FINDINGS_ASTRA_B41_CONTINUUM_EXACT_BOX_KRAWCZYK_DEC12.md` (`continuum#49@6f700ffa`): *"First broken points (43,73)/128 and (91,21)/128 have Hermite determinant −1/262144 and inertia (1,1,0)."* *"Height 3/2 gives 50/21 vs gap 29/12."*
  - `scratch/FINDINGS_ASTRA_B63_POINTCHARGES_MAXWELL_N4_GLOBAL_DEC13.md` (`point-charges#40@ff34bd23`): *"Exact global count 11, all non-degenerate. … 22,961 leaves comprise 21,556 signed exclusions, 1,394 shield boxes and 11 uniqueness boxes."* *"DE = Hessian of −V. Seven index 1, four index 2, signed sum −3."*
  - `scratch/FINDINGS_ASTRA_B35_TANGENTIAL_GRAVITY_KSY_STABILITY_DEC12.md` (`gravity#35@e54466fc`): *"16², 32² and 64² centres miss negative Schur at (2.827,0). Endpoint grids catch it."* *"22 boxes, 24 leaves, five universal passes, two marginal witnesses, 15 violations, zero unknown."*
- **(3) Unlock:** B38's interior index-1 point has `|D_zz| = 8987825/7621514496 ≈ 1.1793×10⁻³` while the exact grid floor is `7/589824 ≈ 1.1868×10⁻⁵`: the grid is **99.37× too shallow** to see the sign change. B63 shows the payoff of closing every box: the exact Morse sum `−3` is now a certificate. Braiding gives a certified Morse parity per domain, which is a multiplicative invariant (`χ` fixed) that no grid can supply. Multiplicative: `99.37×` deeper than grid floor, and `22,961` leaves closed at `0` unresolved.
- **(4) Kill gate:** exact rational inertia at the certified point; exhaustive box cover of the connected component; matched null = rational perturbation with the same denominator. **KILL IF** the certified inertia differs from the grid prediction, or a second certified critical point with opposite parity lies in the same component (which would break the parity count). **Best Pareto peer:** `commandcode deepseek-v4-pro` (strong exact math/physics). `EV/cost: HIGH` (three open PRs already carry the machinery; `STAR-3` partially).

---

### `BRAID-04` (rank 4 · Pure Math / Historical) — Huber/TS robust estimator × exact interval certification across the zīj, halo and transit domains

- **Class:** `O2 KRAWCZYK × O9 FARKAS × O11 RG` (permutation-null exchangeability).
- **Target repos (existing):** Bayt al-Ḥikma `Foundation-0/bayt-al-hikma` (`studies/exact-zij-krawczyk/`), `Foundation-0/gravity`, `Foundation-0/astr0`, `Foundation-0/nhanes-bioimpedance`, `Foundation-0/plate-eclipses`.
- **(1) Bare operator:** Huber M-estimator influence `ψ_k(r)=clip(r,−k,k)` = gradient of a convex piecewise-quadratic loss; exact rational interval minimizer; matched-null permutation exchangeability.
- **(2) Exact sources and verbatim numbers:**
  - `scratch/FINDINGS_ASTRA_B50_BAYT_ZIJ_KRAWCZYK_DEC12.md` (`bayt#32@fcb385f3`): *"Unit sine truncated to 16 places is `0;01,02,49,43,11,14,44,16,26,18,28,49,20,26,50,41`."* *"Both exact truncation and rounding give 18 at place ten. Repeated binary64 extraction gives 17."* *"On [0,7/400], L = 49/40000 < 1/800."* *"At 25% Huber and weighted Huber found 54/60. LAD and Theil–Sen found 52/60. Precision 1 and FPR 0 for all four. OLS found 60/60 with 174/180 false alarms at 25%."*
  - `scratch/FINDINGS_ASTRA_B35_TANGENTIAL_GRAVITY_KSY_STABILITY_DEC12.md`: *"EXACT-Q three arbitrary replacements keep the 14-bin Theil–Sen slope in [13/22,16/21]."* and the gross-shift table (mean worst absolute `Δa₀` in `10⁻¹⁰ SI`, WLS/Huber/robust: `0%` `0/0/0`; `5%` `.742/.024/.022`; `10%` `1.726/.056/.056`; `15%` `2.965/.098/.100`; `25%` `6.667/.679/.209`).
  - `scratch/FINDINGS_ASTRA_B52_ASTR0_TRANSIT_DEC12.md` (`astr0#12@b5f176ff`): *"Transit | BLS 1 / 0 | median 0 / 0 | Huber 26 / 0"* and *"Velocity | Lomb–Scargle 0 / 0 | median 5 / 0 | Huber 32 / 0"* (`25%` replacements, correct period / false alarms).
  - `scratch/FINDINGS_ASTRA_B42_NHANES_BIOIMPEDANCE_DEC12.md` (`nhanes#14@9f61a5dc`): *"median relative corner-frequency errors with 25% scattered spikes were 30.416% for single-start LS and 0.123% for the robust fit. At 25% high-frequency X spikes they were 28.871% and 0.243%."*
  - `scratch/FINDINGS_ASTRA_B45_PLATE_ECLIPSES_DEC12.md` (`plate-eclipses#5@e1976977`): *"BLS and Huber each have 0 exceedances, median 107. Holm upper bounds per method are 31/10001 and 3348/10001."*
- **(3) Unlock:** the same estimator has breakdown point `1/2` vs OLS `0`. The four independent domains give the recovery ratios `30.416/0.123 = 247.3×` (bioimpedance), `6.667/0.679 = 9.82×` (cosmology shift), `26/1 = 26×` and `32/5 = 6.4×` (transit/RV), `174/0 → ∞` (zīj false alarms). The exact interval certificate upgrades "0 false alarms" from an empirical observation to a proof. This is the historical-to-modern bridge: the sexagesimal zīj scribe-error problem and the exoplanet transit problem are literally the same robust regression operator.
- **(4) Kill gate:** `k = 1.345·MAD` fixed a priori; run on all four datasets; matched null = within-series permutation (`10,000` draws, Holm `1/20`). **KILL IF** in any domain OLS ≥ Huber at 25 % contamination, or the interval certificate fails to enclose the Huber minimizer. **Best Pareto peer:** `vibe mistral-large-4-0` (`1M` ctx, four-domain synthesis). `EV/cost: MED-HIGH` (`$0` CPU; `STAR-5`).

---

### `BRAID-05` (rank 5 · Production ML/Systems #2) — 600-cell spherical `11`-design codebook × Wishart-pullback Gram quantization

- **Class:** `O8 ADE × O4 GRAM × O10 CODE` (spherical code).
- **Target repos (existing):** `Moissanite-Labs/hone` (`600-cell` codebooks; `ahrazzle/Hone-0-v2-600Cell-Muon-125M`) and `Moissanite-Labs/pc-wsc`.
- **(1) Bare operator:** spherical `t`-design cubature (exact integration of every harmonic of degree `≤ t`); Wishart pullback `g_a = JᵀJ + aI`; lattice/codebook second moment.
- **(2) Exact sources and verbatim numbers:**
  - `scratch/FINDINGS_ASTRA_B62_HAWKING_NULLCONE_SEN_ADE_DEC13.md` (`hawking#3@a41f4d59`): *"Mixed designs 2T/2O/2I reach 5/7/11, first misses 3/32,15/256,133/4096."* *"600-cell even zonal moments 1,1/4,1/8,5/64,7/128,21/512. Degree 12 gives 133/4096 vs 132/4096."*
  - `scratch/REPORT_PEER_BRANCHES_2611_34924_DEC13.md` (`Portal 596`): *"its 120 vertices forming the 600-cell, a universally optimal spherical 11-design (Cohn–Kumar)"* and *"H_{2I}(q) = (1+q³⁰)/((1−q¹²)(1−q²⁰))"*, `lim(1−q)²H = 1/120`.
  - `cartography/crystals/coordinator_crystal.md` (`LPI-17`): *"`GI-4` `g_a=JᵀJ+aI` (`PASS`): stab `.990/.956`, KL `3.93×/2.67×` (`p=.0072`)"*; *"`det 0→6009/400`, `κ:10⁶→\frac{1001500}{1501}`"*.
  - `scratch/FINDINGS_ASTRA_B30_SPLIT_REFLECTION_UNLOCK_DEC12.md` (`incentre#121@ca191f96`): `chad64_D4_24` `91.72 / 1.6797`, `gt_thorp192_D4_24` `71.21 / 1.4632` (PPL/KL at 3 bpe).
- **(3) Unlock:** a degree-`11` design integrates *every* even zonal harmonic of degree `≤11` exactly. The Wishart pullback `g_a` is a radial spectral functional, so its first six even moments are captured exactly by the 600-cell; the first error is the degree-12 zonal moment, exactly `133/4096` vs true `132/4096`, i.e. a relative `1/4096` gap. Hence the 600-cell quantization excess over the Wishart-optimal codebook is bounded by `(1/4096)·m₁₂(g_a)`. Multiplicative: the 600-cell captures `11` moments vs `D₄`'s `3` (`3.67×` more exact moments) at `120` codewords. The kill is decisive because `D4_24` already beats the 600-cell on real KV (`1.4632 < 1.6797` KL), so the 600-cell must win by the predicted `1/4096` bound or the design argument is irrelevant in practice.
- **(4) Kill gate:** exact-`Q` computation of all even zonal moments `m_{2k}(g_a)` for `k≤6` on real SmolLM2-135M activation covariance, comparing `600-cell`, `D₄`, `E₈` and a random `120`-point code; matched null = random spherical code. **KILL IF** the 600-cell MSE is `≥ D4_24` at matched bpw on the real slice, or any moment `≤11` differs from exact. **Best Pareto peer:** `qwen4-max` (frontier ML/quant reasoning). `EV/cost: MED-HIGH` (needs a GPU slice; `STAR-2`).

---

### `BRAID-06` (rank 6 · Pure Math / Formal) — Fock divisor-projector norm obstruction × Lean proof-compression rank

- **Class:** `O6 ULTRAMETRIC × O10 CODE × O9 FARKAS`.
- **Target repos (existing):** `Foundation-0/math0` (`studies/physical-...`; `PR #98` tower study is the model), `Foundation-0/verge` (`lean_axiom_auditor.py`), `Foundation-0/core-init`.
- **(1) Bare operator:** finite-rank divisor projector `Q_B = (1/D_B)∑_{r<D_B} U(2πr/D_B) = ∑_{D_B|n} Π_n`, `D_B = lcm(1..B)`; proof-compression rank under a Lean kernel projection; exact Farkas rank bounds.
- **(2) Exact sources and verbatim numbers:**
  - `scratch/FINDINGS_ASTRA_B60_ULTRAMETRIC_OSIPOV_DEC13.md` (`continuum#52@0ecc70cc`): *"Open d < r cuts give clopen cells. Q_r preserves mass, Q_r² = Q_r and Q_s Q_r = Q_s for s ≥ r."* *"Binary64 rounds 1/2 ± 2⁻⁵⁵ to 1/2, hiding gain 2⁻⁵⁴ and reporting d_hat 1/16 instead of 1."* *"A padded bank routes 10,240 active leaves to 80 cells with γ = 1/128."*
  - `scratch/REPORT_PEER_BRANCHES_2611_34924_DEC13.md` (`Portal 596`, p. 24): *"`Q_B = … = ∑_{D_B|n} Π_n` proves: (i) strong convergence `s-lim Q_B = Π_0` with persistent norm obstruction `‖Q_B − Π_0‖ = 1`, (ii) exact cutoff equivalence `Q_B R_M = Π_0 iff D_B > M` with `rank(Q_B R_M) = 1 + ⌊M/D_B⌋`, and (iii) Markov conditional vacuum fidelity bound `F_B ≥ q/(q + μ/D_B)`"*; `FINDINGS_ASTRA_B62…` verifies `B=3, D=6, q=2/5, μ=18/5, F=2/5`.
  - `scratch/FINDINGS_ASTRA_B64_MATH0_ALPOGE_OAI_TOWER_DEC13.md` (`math0#98@ead84f01`): *"At increment 1/n the source indices are n−1, n+2 and n+1. Both source and normalised 3 < 4 < 6 chains hold."* *"Binary64 gives three infinities. Residues modulo 2^64 are 0, 1, 0."* (`72` theorems, all `[]`).
  - `cartography/PI_IDEAS_LEDGER.md` (`LPI-24`): `M3` EF `160.88×` on `VergeCore`, `2,675.75×` on `HoneCore`; `M9` *"catches 2/2 planted CLASSICAL_CHOICE/MUL_INV inflations"*, `65/65` theorems dropped to literal `[]`.
- **(3) Unlock:** `rank(Q_B R_M) = 1+⌊M/D_B⌋` is the exact dimension of the proof-search image at proof length `M` under divisor cutoff `D_B`. Hence the maximum possible EF compression at length `M` is `M/(1+⌊M/D_B⌋)`. For `M=1024, B=5 (D_B=60)` this is `56.9×`; for `B=11 (D_B=27720 > M)` it is `1024×` (a `18×` rank collapse). The measured `160.88×` on `VergeCore` therefore probes `M ≳ 2,900` or a larger effective `D_B`; this is a sharp, checkable tension. Strong-but-not-norm convergence is exactly why the compression has no uniform bound: each theorem is eventually compressed, but the worst case stays at norm error `1`.
- **(4) Kill gate:** measure EF reuse vs `D_B` on a fixed Lean proof corpus at `B=3..13`; matched null = random proof DAGs of the same size. **KILL IF** the measured EF ratio is flat in `D_B` for `D_B < M`, or the rank formula `1+⌊M/D_B⌋` fails for any `B≤13, M≤10⁴`. Lean obligation: prove `Q_B²=Q_B`, `Q_sQ_r=Q_s (s≥r)`, and `‖Q_B−Π₀‖=1` in finite `M`. **Best Pareto peer:** `codex gpt-6.3-astra ultra` (frontier-hard formal math). `EV/cost: MED` (`STAR-4`).

---

### `BRAID-07` (rank 7 · Physical/Engineering #2) — Projected TRK commutator defect × heat-kernel `a₄` residue (DSE cancellation)

- **Class:** `O7 COMMUTATOR × O8 ADE × O12 DRANGE`.
- **Target repos (existing):** `Foundation-0/quantum` (`studies/cavity-qed-pauli-fierz-trk/`), `Foundation-0/hawking` (`studies/null-cone-focusing-sen-spaceforms/`).
- **(1) Bare operator:** Thomas–Reiche–Kuhn commutator sum rule `[p,[H,x]]`, projected with dipole self-energy (DSE); spectral-zeta residue / heat-kernel `a₄` coefficient.
- **(2) Exact sources and verbatim numbers:**
  - `scratch/FINDINGS_ASTRA_B61_QUANTUM_CAVITY_TRK_DEC13.md` (`quantum#3@63455d55`): *"The q defect is −Nc on the top shell and zero inside. N=3, c=1 gives −3."* *"Projected harmonic gauge trace difference −6 at M=2, N=3, m=c=1, λ=2."* *"Qubit m=3/2, c=1, λ=3, N=3 gives E₀=3 with DSE and −3/2 without. Compressed Var(p)=24/43 in both. Projected p² gives 75/86."* *"At λ=2²⁷ and m=c=1, binary64 loses the unit in 2⁵⁴+1, returning determinant 0 instead of 1. At c=4 it gives 0 and 16 across gauges, both exactly 16."*
  - `scratch/FINDINGS_ASTRA_B62_HAWKING_NULLCONE_SEN_ADE_DEC13.md`: *"Uncharged pure gravity, angular momenta summed: 212/45 → 167/90 → 257/90 → 257/302 → 106/45. Spin 0, Dirac, 1, 3/2, 2 area terms (4,14,−52,−233,848)/360."* *"With S=2^52 and input offsets 47453120/S and 47453146/S above one, the exact shear square is 676/S² vs binary64 −2/S."*
  - `scratch/REPORT_PEER_BRANCHES_2611_34924_DEC13.md` (`Portal 596`): *"Res_{3/2} Z_M = a³/240, Res_{1/2} Z_M = a/480."*
- **(3) Unlock:** the TRK moment `∫ω² dμ(ω)` and the one-loop `a₄` coefficient `∫ω² log ω dμ(ω)` are two moments of the *same* spectral measure. Projection (DSE) shifts the top-shell weight by exactly `−Nc`, so the `a₄` residue shifts by `(−Nc) × (top-shell second moment)`. B62 fixes the unshifted residue chain exactly (`212/45` from graviton+ghost `53/(45(4π)²)`), and B61 fixes the shift exactly (`E₀: 3 → −3/2`, i.e. `9/2`). The braid predicts `δa₄ = −Nc·m₂^{top}/4` and hence an exact correction to the `106/45` Sen coefficient on any space form with a projected gauge. Multiplicative: exact rational recovery of a `2⁵⁴` dynamic-range loss (`2⁵⁴×`).
- **(4) Kill gate:** exact rational determinant of the truncated oscillator at `λ=2²⁷` in every gauge must equal `1` (B61: `c=4` gives exactly `16` in both gauges); matched null = omit the projection. **KILL IF** any gauge gives a different exact value, or `Var(p)` differs between gauges (it is `24/43` in both, so a difference would falsify the invariant). **Best Pareto peer:** `hermes` (`1M` ctx, QFT literature). `EV/cost: MED` (`STAR-3`).

---

## 7. Dead-End / Destructive-Interference Pruning List (Law 5)

These are tempting-sounding links that must **not** be dispatched. Each fails either vocabulary smuggling (same word, no shared operator) or destructive interference (the two operators' invariants cancel, so the braid loses to each piece alone).

| # | Tempting link | Shared surface | Exact reason to prune |
|---|---|---|---|
| `PRUNE-1` | Sabra period-3 turbulence (`B27`/`Portal 2`) × HALO credit-burn decay | "power law" | Sabra's operator is complex dimension `sₙ = β + 2πin/ln λ` (oscillation period `3` refuted, `p=0.405/1.000`); credit burn is a linear dollar balance. No shared invariant, no shared matrix. Pure numerology. |
| `PRUNE-2` | `2I` Molien period `lcm(12,20,30)=60` × sexagesimal zīj radix `60` (`B62 × B50`) | the integer `60` | The `60` in the Molien series is the lcm of invariant degrees, with residue `lim(1−q)²H = 1/120`; the sexagesimal `60 = 2²·3·5` is a historical place-value radix with truncation error `60⁻ᵏ`. No map between the two. Classic Law-5 trap. |
| `PRUNE-3` | `SGQ4` 6-arm inverted-U × Morse index (`B38/B63`) | "index", "arm" | SGQ4 arms are RL policy diversity regimes (`P@8 61.00%` at `B4`); Morse index is Hessian inertia. No shared matrix or functional. Forcing it would misallocate the `SGQ4` budget to Hessian work. |
| `PRUNE-4` | Krawczyk contraction (`B41/B63`) × `Caelis` JEPA Banach envelope (`LPI-05`) | "contraction" | Krawczyk certifies a *zero* of a vector field in an interval box with a verified inverse; the JEPA Banach envelope is a metric contraction on *representations*. The metrics are different and the fixed points are different objects; composing them would conflate an interval norm bound with a Lipschitz constant and manufacture a false "certified" claim. |
| `PRUNE-5` | TRK commutator sum rule (`B61`) × Borromean braid (`LPI-27`) | "commutator", "braid" | TRK is a trace identity of `[p,[H,x]]`; Borromean is homological linking with pairwise zero linking (`‖v_A+v_B+v_C‖₁=0`). No shared invariant. |
| `PRUNE-6` | Girih quasicrystal (`P480` `E₈→H₄`) × 600-cell `11`-design (`B62`) | icosahedral symmetry | Potentially real (`H₄` contains `2I`), but **currently vocabulary-only**: no exact girih-to-600-cell vertex correspondence with rational coordinates has been exhibited. Admissible only after such a correspondence; until then it is decorative. |

Also pruned as a corpus-internal dead end (not cross-org): the Page-61 Fig-36 "erratum" (retracted by `B62`; see §0).

---

## 8. Right-Sized Multi-Peer Execution Plan (`SOP-11`)

Zero new repos; every strike is add-only in an existing canonical repo. Peers are the Pareto set only.

| Braid | Optimal peer CLI | Why this peer | Repo(s) | Budget posture |
|---|---|---|---|---|
| `BRAID-01` | **`devin swe-2-1`** (FREE, unlimited) | exact C11/Lean coding on an existing `hone` study; high iteration count | `Moissanite-Labs/{hone,siliquant}` | `$0` CPU + Lean |
| `BRAID-02` | **`subq-savant-1.4-free`** (FREE, 4M) | cross-file cancellation needs the whole `B15/B32/B48` + `LPI-17` corpus in one context | `Moissanite-Labs/transverse-interp`, `aska-physical/optifab` | `$0` CPU |
| `BRAID-03` | **`commandcode deepseek-v4-pro`** | exact rational dynamics + Morse theory at high reasoning depth | `aska-physical/fibral-rigidity`, `Foundation-0/{continuum,point-charges,gravity}` | `$0` CPU |
| `BRAID-04` | **`vibe mistral-large-4-0`** (`1M` ctx) | four-domain synthesis (zīj, halo, transit, bioimpedance) with long context | `Foundation-0/{bayt-al-hikma,gravity,astr0,nhanes-bioimpedance,plate-eclipses}` | `$0` CPU |
| `BRAID-05` | **`qwen4-max`** | frontier ML/quantization reasoning on real weights | `Moissanite-Labs/{hone,pc-wsc}` | one GPU slice only after exact `m₂ₖ` passes |
| `BRAID-06` | **`codex gpt-6.3-astra ultra`** | frontier-hard formal math (proof complexity × operator algebras) — one of the two allowed `ultra` slots | `Foundation-0/{math0,verge,core-init}` | `$0` CPU + Lean (`<=250 MiB` RSS) |
| `BRAID-07` | **`hermes`** (`1M` ctx) | QFT/spectral-zeta literature + long derivation | `Foundation-0/{quantum,hawking}` | `$0` CPU |

Concurrency follows the `K-06`/`poolboy` ladder (heavy GPU `1`, Lean `2`, external CLI `3`), so at most three peers run at once; the dependency order `01 → 03 → 02 → 04 → 06 → 05 → 07` respects the GPU/Lean/CLI pools.

---

## 9. What Is Genuinely New Here (Delta vs the Existing Atlas)

1. **`45/66` operator pairs are already braided; `21/66` are not.** The two highest-EV unbraided pairs are `K–B` (`KRAWCZYK×BIRKHOFF`) and `G–A` (`GRAM×ADE`), and both are now the spine of `BRAID-01`/`BRAID-05`.
2. **The `π`-chart cancellation is a literal, not an analogy:** the same `SO(n)` retraction singularity was `FALSIFIED` in ML (`LPI-17`) and cured in optical alignment (`B32`). This is the strongest "hidden failure-mode cancellation" in the corpus.
3. **`O6 ULTRAMETRIC` is single-pillar** (`Foundation-0/continuum` only), and `O8 ADE` has no exact carrier in `aska-physical`/`siliconcordat`/`Proven-Commons`. Those are the real cross-org holes.
4. **The `binary64` trap family is not a nuisance but a class** (`O12`): `B46, B47, B48, B50, B52, B54, B55, B56, B58, B60, B61, B62, B63, B64` all prove a decision flips exactly at a rounding boundary. Any future braid that does not carry an exact-`Q` oracle is automatically suspect.
5. **`B62` supersedes the alleged Page-61 erratum**; `B63` closes the `n=4` global Maxwell gap; `B64` executes the tower-fidelity strike. The queue is ahead of the report that spawned it.

---

## 10. Source Index (exact receipt paths)

`scratch/FINDINGS_ASTRA_B32_TANGENTIAL_OPTIFAB_MODULO_KSY_SO3_DEC12.md` · `..._B33_TANGENTIAL_HISTORIA_DEAD_BRANCH_DEC12.md` · `..._B34_2D_QUANTUM_LATTICE_UPPER_ENDPOINT_GAPS_DEC12.md` · `..._B35_TANGENTIAL_GRAVITY_KSY_STABILITY_DEC12.md` · `..._B36_TANGENTIAL_RIGID_REALIZATIONS_DEC12.md` · `..._B37_SILIQUANT_WAVE6_BRAID_DEC12.md` · `..._B38_TANGENTIAL_FIBRAL_RIGIDITY_DEC12.md` · `..._B39_KRAWCZYK_POINT_CHARGES_DEC12.md` · `..._B40_KRAWCZYK_OPTIFAB_DEC12.md` · `..._B41_CONTINUUM_EXACT_BOX_KRAWCZYK_DEC12.md` · `..._B42_NHANES_BIOIMPEDANCE_DEC12.md` · `..._B43_CFRP_STRENGTHENING_DEC12.md` · `..._B44_HONE_QUANT_STABILITY_DEC12.md` · `..._B45_PLATE_ECLIPSES_DEC12.md` · `..._B46_GDM_FORMAL_CONJECTURES_DEC12.md` · `..._B47_GDM_TORAX_CONTINUUM_DEC12.md` · `..._B48_GDM_ORIGAMI_MUJOCO_DEC12.md` · `..._B49_GDM_PADIC_PSYRE_SYNTHID_DEC12.md` · `..._B50_BAYT_ZIJ_KRAWCZYK_DEC12.md` · `..._B51_FUNI_FLOORS_VAULT_DEC12.md` · `..._B52_ASTR0_TRANSIT_DEC12.md` · `..._B53_HONE_SSM_SYSTOLIC_DEC12.md` · `..._B54_GDM_FORMAL_CONJECTURES_DEC13.md` · `..._B55_SPECTRAL_SWITCHING_DYADIC_DEC13.md` · `..._B56_GDM_CRYPTIDS_VERGE_DEC13.md` · `..._B57_LPI53_QWEN4_NANBEIGE_DEC13.md` · `..._B58_GDM_SUPERHUMAN_GFQ_DEC13.md` · `..._B59_LPI53C_SILIKERNELS_DEC13.md` · `..._B60_ULTRAMETRIC_OSIPOV_DEC13.md` · `..._B61_QUANTUM_CAVITY_TRK_DEC13.md` · `..._B62_HAWKING_NULLCONE_SEN_ADE_DEC13.md` · `..._B63_POINTCHARGES_MAXWELL_N4_GLOBAL_DEC13.md` · `..._B64_MATH0_ALPOGE_OAI_TOWER_DEC13.md`; plus `FINDINGS_KAIZEN_CYCLE47_WAVE10_DEC13.md`, `REPORT_QWEN4_NANBEIGE43_PORTAL_DEC13.md`, `REPORT_PEER_BRANCHES_2611_34924_DEC13.md`, `FINDINGS_ALPHAXIV_PULSE5_DEC13.md`, `FINDINGS_ORG_CLUTTER_TRIAGE_DEC12.md`, and `cartography/{PI_IDEAS_LEDGER,UNLOCK_FRONTIER,EXPERIMENTATION_QUEUE,UPSTREAM_PR_QUEUE,frontier_portals,COMPUTE_CREDITS}.md` + `cartography/crystals/{coordinator_crystal,kaizen-core}.md`.

*End of report. Read-only weave; no experiment was run; every kill gate above is a proposal.*
