# Prior-art ledger: exact-rational NC-SOS / NPA certificates (opus50)

Written **before** any novelty tag was assigned. The literature check was done on full texts (arXiv PDFs and
abstract pages fetched 2026-12-30). Anything that could not be read in primary text is marked
**UNCONFIRMED**. "Arithmetic type" means how the published bound was obtained:
- **analytic** – a closed-form proof;
- **float-SDP** – floating-point SDP output (SeDuMi, CSDP, MOSEK, …);
- **exact-rational** – a published rational certificate;
- **rigorous-interval** – interval-arithmetic enclosure.

Tagging policy, from the brief:
- `N0` is the default.
- `N1_provisional` is used only when the published NPA bound at that level is float-only **and** no
  exact certificate was found.
- `N2_provisional` is used only if we strictly beat the best published exact or verified bound. **No
  certificate in this study qualifies for N2.**

## 0. Headline prior art on *exact* NC-SOS certification (decisive for tagging)

| Work | What it certifies | Arithmetic |
|---|---|---|
| Naceur, Wang, Magron, Acín, *Certified bounds on optimization problems in quantum theory*, arXiv:2512.17713 (accepted in Quantum 2026-10-16). https://arxiv.org/abs/2512.17713 | General round/project/lift pipeline from NPA numerics to rational certificates (in NCTSSOS). Benchmarks: Pál–Vértesi A2–A89 at levels d=1,2,3, which include I3322 (=A3) and I4422 (=A7, per Pál–Vértesi 2009); tilted CHSH; CHSH (rational bound ≈ 2.828427125402) | exact-rational (+ Arblib interval eigenvalue enclosures). Per-inequality rational values are shown only in figures (**UNCONFIRMED** individual numbers). No CGLMP (multi-outcome) and no DI-randomness / guessing-probability examples found by text search. |
| Mghirbi, *Proof-carrying exact quantum bounds for the I3322 Bell inequality*, Zenodo 10.5281/zenodo.21477901 (21 Jul 2026, not peer reviewed). https://zenodo.org/doi/10.5281/zenodo.21477901 | Zero-residual rational SOS for I3322 at word length 4: **U = 0.2508753855**. Rational strategy in dimension 499 with L = 0.2508753845139766… | exact-rational (landing page read; PDF **UNCONFIRMED**) |
| Douglas, arXiv:2609.05555. https://arxiv.org/abs/2609.05555 | I3322 ≤ 0.250875388108398 (rational "Bellman witness"); lower bound with 160-digit intervals; parts in Lean | exact-rational + interval |
| Krohn-Grimberghe, arXiv:2609.29693 | Claims an I3322 value enclosure of width 1e-55 | interval (single author, not peer reviewed) |
| Pauwels arXiv:2608.29734 (Lean); Coladangelo arXiv:2609.06038 | I3322 maximum not attained in finite dimension | analytic / formal, not NC-SOS |
| Cafuta, Klep, Povh, *Rational sums of hermitian squares of free NC polynomials*, Ars Math. Contemp. 9 (2015) 243 (NCSOStools) | Rational SOHS in the *free* algebra (no Bell relations) | exact-rational (snippets only, **UNCONFIRMED** in full text) |
| Klep, Leijenhorst, Magron, arXiv:2604.03700 | Exact CHSH-mod-3 value via number-field rounding | exact (number field) |
| Peyrl–Parrilo, TCS 409 (2008) 269 | Commutative rational SOS by rounding plus projection; our "MARGIN" pipeline is the NC analogue | exact-rational (citation only) |
| Hrga, Klep, Povh, SIAM J. Optim. 34 (2024) 1341 | Numerical optimality certificates for A2–A89 (agreement to 1e-8) | float |
| arXiv:2608.01317; Liu–Zingarofalo–Barizien–Bancal arXiv:2611.06997; Barizien–Sekatski–Bancal Quantum 8, 1333 (2024) | Exact SOS over number fields (Q(√2), …) for specific settings | exact (number field) |

**Consequence.** Producing a rational NC-SOS certificate from NPA numerics is established practice
(Naceur et al. 2025/26). For I3322 and I4422 strictly better exact certificates already exist: Mghirbi's
word-length-4 bound 0.2508753855 lies below our level-3 bound. This study therefore claims **no novelty
for the method** and none for I3322 / I4422.

## 1. Inequalities in this study: published values and arithmetic type

| Our id | Inequality / convention check | Published value(s) | Arithmetic type of the published bound | Exact certificate already published? | Tag |
|---|---|---|---|---|---|
| A01 | CHSH | 2√2 (Tsirelson 1980) | analytic (SOS is textbook, e.g. NPA 2008) | analytic SOS; rational bound in Naceur et al. | **N0** |
| A02, A03 | tilted CHSH αA0 + CHSH | √(8+2α²): Acín–Massar–Pironio PRL 108, 100402 (2012), arXiv:1107.2754 | analytic | **Yes:** Bamps–Pironio PRA 91, 052111 (2015), arXiv:1504.06960, give closed-form SOS in S_{1+AB}, eq. (25). Its coefficients involve I_max = √(8+2α²), so they are rational when I_max is rational (e.g. α=2/7 → 20/7; observed by our literature check, not stated in the paper) | **N0** |
| A04 | Mermin-3 | 4 (Mermin PRL 65, 1838 (1990)) | analytic (trivial: each term ≤ 1) | trivially yes | **N0** |
| A05 | Svetlichny-3, standard sign pattern (Mitchell–Popescu–Roberts eq. 4) | 4√2: Mitchell, Popescu, Roberts PRA 70, 060101 (2004) | analytic (Cauchy–Schwarz) | analytic | **N0** |
| A06 | GYNI N=3; promise x1⊕x2⊕x3=0, win iff a_i = x_{i+1} | 1/4 = classical: Almeida et al. PRL 104, 230404 (2010), arXiv:1003.3844 | **analytic, rational SOS** (their eq. 8 uses only M_x² = M_x and orthogonality) | yes (analytic rational) | **N0** |
| A07 | Peres–Mermin square (Cabello PRL 101, 210401 (2008), eq. 4) | 6 vs 4 | analytic (state independent) | trivially yes | **N0** |
| A08 | KCBS pentagon, Σ P_i with P_iP_{i+1}=0 | √5 = θ(C5): Klyachko et al. PRL 101, 020403 (2008); Cabello–Severini–Winter | analytic (Lovász) | analytic | **N0** |
| A09 | Elegant Bell, Gisin quant-ph/0702021 eq. (17) (sign table matches ours) | 4√3 vs local 6 | analytic | analytic | **N0** |
| A10 | Hardy paradox | (5√5−11)/2 for all dimensions: Rabelo, Zhi, Scarani PRL 109, 180401 (2012), **arXiv:1205.3280** | analytic (Jordan reduction); NPA used only for the noisy version | analytic | **N0** |
| A11, A12 | Braunstein–Caves chained, N=3,4 | 2N cos(π/2N): Wehner PRA 73, 022110 (2006) | analytic (explicit primal + dual SDP solutions) | analytic | **N0** |
| B01–B03 | I3322; Collins–Gisin J. Phys. A 37, 1775 (2004) eq. (19): marginals A:(−1,0,0), B:(−2,−1,0), correlations [[1,1,1],[1,1,−1],[1,−1,0]], local bound 0 | NPA (Tavakoli et al. RMP 96, 045006 (2024), Table II): L1 0.375; 1+AB 0.25147090; L2 0.25093972; L3 0.25087556; L4 0.25087538. Pál–Vértesi PRA 82, 022116 (2010): lower 0.250875384514 (infinite-dim family), CSDP. NPA 2008 Table 3 prints 0.2515 / 0.25091 / 0.25089 (lower precision; its L2 digit disagrees with later work) | float-SDP | **Yes** (Naceur et al.; Mghirbi; Douglas) | **N0** |
| B04, B05 | CGLMP I_3 (CGLMP PRL 88, 040404 (2002), eq. 5) | 1 + √(11/3) ≈ 2.9148542155 optimal in d=3 (Acín–Durt–Gisin–Latorre PRA 65, 052325 (2002), analytic in d=3); NPA 1+AB = 2.9149 (NPA 2008 Table 1, rank loop) | **float-SDP** for the dimension-free bound | none found | **N1_provisional** |
| B06, B07 | CGLMP I_4 | ADGL d=4 optimum 2.9727 (numerical); NPA 1+AB 2.9727 (NPA 2008 Table 1) | float-SDP | none found | **N1_provisional** |
| B08, B09 | I4422 = CG eq. (38) (marginals A:(−1,0,0,0), B:(−3,−2,−1,0), correlations [[1,1,1,1],[1,1,1,−1],[1,1,−1,0],[1,−1,0,0]]) ≡ Brunner–Gisin I¹₄₄₂₂ ≡ Pál–Vértesi A7 | 0.2878683 in real qutrits, NPA level 2+aa′b matches (Pál–Vértesi PRA 79, 022120 (2009), CSDP) | float-SDP | **Yes** (A7 in Naceur et al.) | **N0** |
| C01–C03 | DI guessing probability of A0 vs CHSH = s | P_guess = ½ + ½√(2 − s²/4): Pironio et al. Nature 464, 1021 (2010) (analytic local bound); Masanes–Pironio–Acín Nat. Commun. 2, 238 (2011), eq. (12), with an **explicit analytic SOS** for the tangent line (appendix). Its coefficients involve √(8 − g₀²); rational at Pythagorean points (our literature check's observation, **UNCONFIRMED** due to garbled extraction) | analytic | analytic (rationality at our points plausible) | **N0** |

## 2. Convention corrections found while checking the brief

1. **I3322 signs.** The brief writes `… − A1B3 + A2B3 − A3B1 + A3B2`. With those signs the exhaustive
   local maximum is **2**, not 0, so this is not the Collins–Gisin facet. We use CG 2004 eq. (19):
   `+A1B3 − A2B3 + A3B1 − A3B2`. Its local bound is 0 (verified by enumerating all 64 deterministic
   strategies).
2. **I3322 NPA level labels.** The brief's "1+AB ≤ 0.2509397…" is the **level-2** value. Its
   "level 2 ≤ 0.25087556…" is the **level-3** value. With our exact basis definitions we reproduce the
   Tavakoli et al. table to 8 digits: 1+AB 0.25147090, L2 0.25093972, L3 0.25087556. The brief's
   target "< 0.25087545" needs **level 4** (0.25087538, Gram size 244). Level 3 and the pruned
   "2+AAB+ABB" basis (0.2508760) cannot reach it, whatever the arithmetic.
3. **GYNI level.** The brief's "NPA level 1+AB+AC+BC" gives 0.29128… > 1/4. The bound 1/4 needs the
   tripartite words ABC (level 1+AB+AC+BC+ABC, 27 words). This is consistent with Almeida et al.'s
   SOS, which is built from the products M_x.
4. **I3322 qutrit realization above 1/4.** We did not find one. Unconstrained BFGS over all
   projective strategies with d = 3 (all rank patterns tried) and d = 4 converges to exactly 1/4. Published
   values above 1/4 come from high-dimensional families: Pál–Vértesi's infinite family, and Mghirbi's
   rational strategy in d = 499. We report the qubit realization with L = 1/4 and do **not** claim a
   d = 3 violation.
5. **Tilted-CHSH rational realization.** For α = 2/7, Bob's observables need Bloch vectors with
   b0·b1 = 1/49. No rational unit vectors in Q³ do this. Here u = b0+b1 has |u|² = (10/7)², so by Witt
   cancellation b0 − b1 would need 96/49 to be a sum of two squares, which it is not. Therefore no
   Gaussian-rational *qubit* realization exists for Bob. Our exact realization gives Bob a 4-dimensional
   Gaussian-rational representation, B1 = cZ⊗I + [[0,P],[P†,0]] with PP† = (1−c²)I from a four-square
   decomposition. This representation is unitarily equivalent to two copies of the qubit optimum.
6. **Hardy.** The plain Lagrangian U − H + Σμ_iZ_i is not attained (multipliers → ∞ numerically).
   We use the exact left-ideal form: each Hardy constraint operator Z_i is a projector, so ⟨Z_i⟩=0
   forces Z_iρ=0, and the certificate may add f_iZ_i + Z_if_i†.

## 3. Bottom line for tags

- Every A-family and C-family certificate is **N0**. Each bound is known analytically, and for A02,
  A03, A06 and C01–C03 an analytic SOS with rational specialisations is already published or easily
  derived.
- I3322 and I4422 are **N0**. Exact rational certificates exist, and for I3322 they are tighter.
- CGLMP-3 and CGLMP-4 at NPA 1+AB / 2 are **N1_provisional**: the published NPA bounds are
  floating-point only, and the literature check found no exact rational CGLMP certificate (Naceur et
  al. do not cover multi-outcome CGLMP). Absence is **not proven**; the tag is provisional.
- **No N2 claims.**
