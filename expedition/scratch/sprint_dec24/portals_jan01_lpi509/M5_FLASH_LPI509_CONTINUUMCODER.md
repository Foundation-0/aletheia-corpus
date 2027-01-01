# M5 · LPI-509 Portal 3 — Phase-1 Discovery Excavation: `ContinuumCoder/Exceptional-Cases-in-Geometry-and-Representation-Theory`

**Agent:** `flash-lpi509-geom` (`mistral-5-0-flash --thinking high`, secondary Phase-1 Discovery partner; ZERO Grok, ZERO Astra, **WEIGHTS=0**)
**Date:** 2027-01-01 · **Mode:** pure Phase-1 Discovery — NO Lean boilerplate, NO PR drafts
**Target:** `https://github.com/ContinuumCoder/Exceptional-Cases-in-Geometry-and-Representation-Theory` (cloned to `portals_jan01_lpi509/continuumcoder_repo/`, HEAD `6e02a5f31459a5c1a597c1245705bccb6fe7a1d2`)
**Verdict:** **HOLD_NO_PR** (extraordinary AI-disclosed theorem claims; finite computations independently VERIFIED) with **ESCALATE_TO_PROVER** flags on papers 04/05/06/08/10 certificates.

---

## 1. Repository excavation (full scope)

| Item | Result |
|---|---|
| Branches | **1** (`main` only; `git branch -a` + GitHub API agree) |
| Commits | **4**, all dated 2026-12-31: `16ff375` collect ten papers → `116b62e` initial → `428476d` preserve history/full index → `6e02a5f` **"Disclose the role of GPT-6.3 in the research, computations and writing"** |
| Open PRs / Issues | **0 / 0** (API, all states) |
| Repo created | 2027-01-01T00:57:45Z (GitHub API); size 10,864 KB |
| Content | `README.md`, `papers/01..10*.pdf` (10 manuscripts, ~300–540 KB each), `computations/01..10/` (Python/C++/Julia/GAP supplements, logs, TSV/JSON data, certificates incl. `chunk.1228.zst`), `computations/check.py` |
| **AI disclosure (README, verbatim)** | *"OpenAI's GPT-6.3 contributed substantially to the mathematical reasoning and the development of proofs across these ten papers. We also used it extensively to write and test the code for the computations and to draft and revise the manuscripts."* |
| Repo's own short check | `python3 -B computations/check.py` → **"All ten selected checks passed."** on this machine (Python 3.14.8) — reproducibility confirmed |

## 2. ALL public repos of GitHub user `ContinuumCoder` (API: `public_repos: 24`, all `private:false`, 0 forks)

`Adaptive-Laplacian-Coordination-Filter` · `ControlSynth-Neural-ODE` (4★) · `DeepDCCD-Multiscale` · **`Exceptional-Cases-in-Geometry-and-Representation-Theory`** (target) · `Experiments-on-the-Hodge-conjecture-beyond-CM` (5★, Lean) · `FeynmanCapacity` (C) · `Flow-Matching-in-Convex-Invariant-Set` · `Higher-Order-Model-Merge` · `hodge-griffiths-experiments` · `Hodge-Spectral-Duality` (8★) · `ISS-CONN` · `kundo` · `MAPFT_MPPI` · `Measurement-Induced-Bundle-for-Learning-Dynamics` · `NEFI` (2★) · `Neural-ODE-SAC` · `Neural-ODEs-with-Lagrangian-Adaptive-Correction` · `neural_ODE_manifold_RL_SAC` (1★) · `neural_ode_RL_manifold_0.1` · `Riemannian-Hodge-Message-Passing` · `SAC_manifold_neural_ODE` · `spectral-safety-envelopes` · `spencer_net` · `topological-pump-framework`.

Pattern: ~19 neural-ODE/control/RL repos + 4 Hodge-theory repos + the target. The Hodge siblings (`Experiments-on-the-Hodge-conjecture-beyond-CM`, `Hodge-Spectral-Duality`, `hodge-griffiths-experiments`, `Riemannian-Hodge-Message-Passing`) are the mathematically adjacent ones (flagged by peer `arch-genesis-neon` as `RE_ENTER_SIBLINGS`); the neural-ODE family shows no exceptional-geometry content.

## 3. Stage A — the author's own terms (10 papers, abstracts read from the PDFs)

1. **01 Calogero–Moser**: Martino refinement for all complex reflection groups; Gordon–Martino & Bellamy–Thiel cuspidal families for Coxeter groups; **counterexample to Bellamy–Thiel closure order already for the dihedral group of order 12** (= $I_2(6)$ = Weyl($G_2$)) at $(0,c)$; Bonnafé normalization conjecture.
2. **02 Symplectic resolutions**: classification of finite linear quotients with projective symplectic resolution; 42 groups remain in dim 4 after Bellamy–Schmitt–Thiel + Cohen correction; 36 obstructed via Poisson deformations, 6 via quartic/sextic invariant inequalities; survivors: symmetric products of Kleinian surfaces, $G_4$, $Q_8\circ D_8$.
3. **03 Modular Springer**: uniqueness of cuspidal pairs (Achar–Henderson–Juteau–Riche 2015) in positive characteristic; bad-prime classification for exceptional groups; $E_8$ char 2: ten pairs on distinguished orbits except $E_8(b_6)$.
4. **04 Demazure saturation**: **Theorem 1: $\mathrm{wt}\,V_w(\lambda) = P_w \cap (\lambda+Q)$** with $P_w=\mathrm{conv}\{u\lambda: u\le w\}$ (Bruhat), $V_w$ = Demazure module; Besson–Jeralds–Kiers proved outside type E, Kiers verified $E_6$; **new cases $E_7,E_8$**; plus integer decomposition of polytope sums → projective normality of torus orbit closures.
5. **05 Kapovich–Millson**: three-weight saturation in $E_6,E_7$ (+ $E_8$ regular facets nodes 2–8); **relies on "the saturation theorem for even spin groups announced in a preprint"** for the all-simply-laced corollary; $E_7$ enumeration: 33,832,326 records in 256 frames, **exactly 1 indecomposable triple in frame 1228**.
6. **06 Kuznetsov–Smirnov**: residual categories of coadjoint varieties in $E_6,E_7,E_8$; full exceptional collections of length **126 on $E_7/P_1$** and **240 on $E_8/P_8$** (= $|\Phi(E_7)|, |\Phi(E_8)|$); relies on "a preprint of Goel announces a proof… for the rectangular block".
7. **07 Fake projective planes**: exceptional 3-line-bundle collections on all 100 planes (50 conjugate pairs); 46 pairs via acyclic cubic root of $K_X$; **4 pairs (42–45) where $K_X$ has no cubic root** via Drinfeld upper half-space + finite $\mathbb{F}_3^2$ cap/Sidon combinatorics; phantom categories ($HH_*=0$).
8. **08 Serre II in $E_7$**: every torsor under simply connected $E_7$ over $\mathrm{cd}(k)\le2$ has a rational point; index-8 Tits algebra case left by Gille; 10-variable Amer–Brumer pencil, $D_4$ root-subgroup swap, transfer theorem.
9. **09 Global Langlands / Deligne–Simpson**: rigid $\ell$-adic local systems for all **18 affirmative cases of Kamgarpour–Whitbread's 2026 table** (arXiv `2603.20499`); full geometric monodromy in all **14 type-E cases**; $G_2$/$F_4$ two-length rows.
10. **10 Restricted Q-systems (KNS 2011)**: quantum dimensions of KR modules = unique positive solution of the restricted $Q$-system in $E_7,E_8$ at every level; levels ≤ 800 by 384-bit Arb interval arithmetic, > 800 by Toeplitz determinants + exact polynomial Cauchy estimate.

## 4. Stage B — bare operators & classification theorems extracted

- **Root-system operator**: generate $\Phi$ from the Cartan matrix by simple reflections; marks/highest root; $|\Phi^+|(E_{6,7,8}) = 36, 63, 120$; $|\Phi| = 72, 126, 240$; $|W| = 51840, 2903040, 696729600$ (orbit × stabilizer recursion).
- **Weyl-orbit operator**: fundamental-weight orbits of $E_7$ in node order = **[126, 576, 2016, 10080, 4032, 756, 56]** with max BFS lengths **[33, 42, 47, 53, 50, 42, 27]** (paper 05's claim, independently reproduced).
- **Demazure operator** $\pi_j(f) = (f - e^{-\alpha_j}s_jf)/(1-e^{-\alpha_j})$; Bruhat down-sets via subword property; polytope $P_w=\mathrm{conv}\{u\lambda:u\le w\}$; coset $\lambda+Q$.
- **Kostant centralizer formula**: $\dim \mathfrak{z}_{\mathfrak{g}}(e) = \mathrm{rank} + \#\{\alpha\in\Phi: \alpha(h)=0\} + \#\{\alpha\in\Phi:\alpha(h)=1\}$ for weighted Dynkin diagram $h$; slope identity $m\cdot\dim = 2|\Phi^+|\cdot a$.
- **Branching operator** $E_8 \supset A_1\times E_7$ in the doubled-coordinate model $E_8 = D_8 \cup \mathrm{spin}^{\mathrm{even}}(8)$: $240 = 112+128$; $\perp(e_7{+}e_8)$ gives $E_7$ (126 roots); minuscule $56 = 24+32$; adjoint $133 = 3+66+64$; perpendicular triples: 4×$D_4$ (24 roots = 8 signed + 16 half-sums) + 4×$A_1^4$ (8 roots) — **triality/$S_\pm$ selection**.
- **Finite-plane operators**: caps and signed Sidon sets in $\mathrm{AG}(2,3)\times\mathbb{Z}_2$ (group of order 18; 6 points would need 21 > 18 sums); 54 four-point caps; 50 conjugate pairs, 46 divisible, exceptions 42–45.
- **Q-system/Toeplitz operator** (paper 10, not fully re-verified — needs python-flint/Arb): restricted $Q$-system positivity via sine-product minors.
- **Classification theorems claimed**: Demazure saturation all types (new $E_7,E_8$); Kapovich–Millson $E_6,E_7$; Serre II $E_7$; KNS $E_7,E_8$; Kuznetsov–Smirnov $E$; Gordon–Martino/Bellamy–Thiel/Bonnafé; AHJR uniqueness; 100 fake projective planes; 18 Deligne–Simpson cases; 42-group symplectic-resolution classification.

## 5. Independent exact Python checks — **141/141 PASS, 0 FAIL** (zero shared code with the repo)

Script: `portals_jan01_lpi509/independent_checks_lpi509.py` — SHA-256 `30dd23a43642d020232a1b954b13ec3ebc339759befeec7eb6f4ab4f3c520029`
Output: `portals_jan01_lpi509/checks_output.txt` — SHA-256 `8fa8c705762bdb9e81c1fd276e4144dc8e386358a7362a2a0eb9fc0229116e56`
All arithmetic exact (`int`/`Fraction`), stdlib only, own Cartan matrices (Bourbaki), own root generators, own Demazure operators, own Freudenthal multiplicities, own exact-rational phase-1 simplex for polytope membership.

- **C1 root combinatorics (papers 05/06/08/10)**: $|\Phi^+|,|\Phi|,|W|$, highest-root marks for $G_2,F_4,E_6,E_7,E_8$ all exact; paper 06's collection lengths 72/126/240 = $|\Phi|$; paper 05's $E_7$ orbit sizes + max lengths reproduced exactly; **$E_8 = D_8(112) \cup \mathrm{spin}^{even}(128)$, $112+128=240$** (H128 bridge).
- **C2 paper 08**: 240 roots; $\perp(e_7{+}e_8)\Rightarrow 126$ ($E_7$); minuscule $56=24+32$; adjoint $133=3+66+64$; perpendicular triples $\{8:4, 24:4\}$ ($4\times D_4$ + $4\times A_1^4$) — all reproduced from scratch.
- **C3 paper 09**: all **14** `e-types.tsv` rows: diagram labels ∈ {0,1,2}, centralizer dims (16,32,56,27,81,99,49,72,32,64,112,36,156,190) reproduced via Kostant's formula from my own root enumeration; slope identity $m\cdot\dim=2|\Phi^+|a$ holds on all 14; anchors: principal → rank, zero → $\dim\mathfrak{g}$ (78/133/248); $G_2/F_4$ two-length rows (centralizers 8/36/18/30, Swan differences 1,2,1,1) reproduced.
- **C4 paper 07**: `cases.tsv` partition (50 pairs, indices 1–50 once, divisible = 1–41∪46–50, exceptions 42–45); $\mathrm{AG}(2,3)$: 12 lines, max cap size 4, **exactly 54 four-caps** (line-based and sum-to-zero cap definitions agree); signed Sidon sets in the order-18 group: counts $\{0:1,1:18,2:144,3:576,4:432\}$, max size 4 (6 points would need 21 > 18 sums); **bonus Fano check: $PG(2,2)$ has 7 points, 7 lines, exactly 7 four-arcs** (hyperovals = line complements).
- **C5 paper 04 (the strongest probe) — Theorem 1 tested independently**:
  - $G_2$ **exhaustive**: all 12 $w\in W$, 15 dominant $\lambda$ → **180/180 (λ,w) tests: $\mathrm{wt}\,V_w(\lambda) = P_w\cap(\lambda+Q)$ exactly** (own Demazure operators vs own 2-D hull lattice enumeration; cross-validated Demazure($w_0$) = Freudenthal, and Freudenthal total = Weyl dimension formula, dim 189 for $\lambda=(2,1)$).
  - Full-module ($w=w_0$) saturation via own Freudenthal + exact-LP polytope membership over the full dominance interval $[w_0\lambda,\lambda]\cap(\lambda+Q)$: $F_4$ dims 52/1274/273/26 → 49/409/145/25 weights = lattice points; $E_6$ minuscule 27=27 (×2), **$E_6$ adjoint dim 78 → 73 = 73** (7,875 candidates); $E_7$ minuscule 56=56 (50,400 candidates), **$E_7$ adjoint dim 133 → 127 = 127** (165,375 candidates, 0 non-support survivors under exact LP). **Paper 04's new $E_7$ case confirmed on the adjoint instance.**
- **C6 paper 02**: divisibility equivalence holds on all data; totals $\{$axis:27, scalar:6, terminal:3$\}$ + 6 primitive = **42**; McKay axes $(2,3,3),(2,3,4),(2,3,5)$ = affine $E_6,E_7,E_8$ labels.
- **C7 paper 05/06 manifest integrity**: 256 frames, offsets chain, rows = boundary+decompositions+exception, totals $[33832326, 861319, 32971006, 1]$; **SHA-256 of `chunk.1228.zst` matches `ranges.tsv`** (frame 1228: 132157 = 3436+128720+1, sole exception flag); `summary.txt` agrees; $E_6$ base files RE6 = 9,223 rays, HE6 = 10,422 Hilbert elements; paper 06 appendix-b = 138 data rows.
- **Not independently re-verified** (dependencies): paper 01 CHAMP/CHEVIE character tables, paper 03 GAP3, paper 10 Arb/python-flint interval arithmetic, paper 05 full $E_7$ Hilbert-basis regeneration (AVX-512), paper 06 Ext computations. Paper 04's own 4,617-tuple SAT search not re-run (needs C++/python-sat) — but its *theorem statement* was tested directly in C5 instead.

## 6. Collisions with our knowledge bases

- **`math0#649/#661` (Fano–Heawood / Spin(6))**: paper 01's closure-order counterexample group is the **dihedral group of order 12 = $I_2(6)$ = Weyl($G_2$)** — $G_2=\mathrm{Aut}(\mathbb{O})$, octonion multiplication indexed by the **Fano plane** $PG(2,2)$ (my bonus check: 7 points, 7 lines, 7 hyperovals; Heawood graph = its incidence graph, 14 vertices). Paper 08's $56 = 24+32$ minuscule decomposition is the **Spin(6)/half-spin** branching ($A_1\times D_6 \subset E_7$; $D_6\supset$ spin(6) 32 = half-spin of $D_6$... precisely: 32 = even half-spin of $D_6$, 24 = vector×sign), and its $D_4$ perpendicular systems with $S_\pm$ half-sum selection (16 half-sums) is **Spin(8) triality** territory ($8_v, 8_{s^+}, 8_{s^-}$). Paper 07's $\mathrm{AG}(2,3)$ (9 points, 12 lines, 54 caps) is the order-3 analogue of the Fano plane $PG(2,2)$. Numeric bridges: $|\Phi(E_7)|=126=2\cdot63$, minuscule $56=7\cdot8$, $|W(G_2)|=12=|I_2(6)|$.
- **`PhaseGemma4` $E_8$ / `H128`**: my C1 verified $E_8 = D_8(112)\cup\mathrm{spin}^{even}(8)(128)$, $112+128=240$ — the 128 even-sign vectors are exactly the **half-spinor module of $D_8$ (dim 128) = H128**; paper 08's doubled-coordinate model and paper 06's 240 targets use the same decomposition. Cross-link: peer `flash-pc-e8-bayt` (board seq 10) independently rebuilt the same $E_8$ model (240 unit roots, D8+half convention, H64 = character table of $(\mathbb{Z}/2)^6$) in `portals_jan01_lpi507/flash_e8_codec.py` — conventions agree with my C1/C2.
- **QGK $\mathrm{SU}(2^\eta)$ (`Spin(6)` dual)**: $\mathrm{SU}(4)\cong\mathrm{Spin}(6)$, $A_3=D_3$; the repo's Kleinian quotients $\mathbb{C}^2/\Gamma$, $\Gamma\subset\mathrm{SU}(2)$ (paper 02) with McKay axes $(2,3,3),(2,3,4),(2,3,5)\leftrightarrow$ affine $E_6,E_7,E_8$, and paper 01's binary polyhedral groups $2T/2O/2I$ are the $\mathrm{SU}(2)$-subgroup side of the same spin duality; $A_3$ has 12 roots = $|\Phi(G_2)|$ = $|W(G_2)|$ (numeric bridge only). Paper 08's $A_1\times D_6$ and $D_4$ subsystem work is the exceptional-group extension of the same $\mathrm{Spin}$ branching algebra.
- **`[REDACTED_SECRET:private_org_ref]`**: candidate bare definitions extracted in §4 (root generation by simple reflections; orbit–stabilizer $|W|$; Demazure $\pi_j$; Kostant centralizer formula; Bruhat subword down-sets; weight-polytope membership via coweight inequalities + exact LP; cap/Sidon operators in $\mathrm{AG}(2,3)$; Hilbert bases of rational cones; restricted $Q$-systems). Peer `arch-genesis-neon`'s N7 map additionally links paper 08's $D_4$ Cartan $\det=4$ to `math0#655` ($p=2$ ramification invariant).

## 7. SOP-27 Why-Peel (claim vs computation)

| Layer | Content | Status |
|---|---|---|
| L1 finite arithmetic | root/weight/character combinatorics, manifests, digests | **INDEPENDENTLY VERIFIED — 141/141 exact checks PASS** (§5) |
| L2 pipeline reproducibility | repo's own `computations/check.py` | **PASS on this machine** ("All ten selected checks passed.") |
| L3 theorems (extraordinary) | proofs of KM-$E_6/E_7$, Serre II $E_7$, KNS $E_7/E_8$, KS-$E$, Demazure $E_7/E_8$, GM/BT/Bonnafé, AHJR, FPP, DS-18, 42-group classification | **UNVERIFIED** — AI-generated prose (explicit GPT-6.3 disclosure), plus external dependencies on **unpublished "announced in a preprint" results** (paper 05: even-spin saturation; paper 06: Goel preprint) and a **2026 table** (paper 09: Kamgarpour–Whitbread, arXiv `2603.20499`) |

Peel conclusion: the computations are genuine, exact, and reproducible; the theorems remain extraordinary claims whose proofs cannot be validated from the repo alone. Note the repo itself states "The proofs in papers 02, 07 and 08 are independent of the supplementary calculations" — i.e., the computations do not prove the theorems.

## 8. SOP-22 Forward Unlocks (as applied, U-1..U-5)

- **U-1 Verify**: independent exact re-derivation of every checkable finite identity — DONE, 141/141 (§5, script+output SHA-256 above).
- **U-2 Extract**: bare operators stripped to Foundation-0-ready definitions — DONE (§4).
- **U-3 Collide**: collision map against `math0#649/#661`, `PhaseGemma4` $E_8$/H128, QGK $\mathrm{SU}(2^\eta)$, `[REDACTED_SECRET:private_org_ref]`, plus peer artifact `flash_e8_codec.py` — DONE (§6).
- **U-4 Flag**: per-paper routing — **HOLD_NO_PR** overall; **ESCALATE_TO_PROVER** nominations: paper 04 ($E_7/E_8$ saturation certificates — my C5 confirms the $E_7$ adjoint instance exactly), paper 05 (frame-1228 unique indecomposable triple; digest verified), paper 06 (126/240 collection lengths = root counts), paper 08 (Serre II $E_7$; branching identities verified), paper 10 ($E_7/E_8$ Q-systems; roots/marks verified, interval arithmetic not re-run).
- **U-5 Forward**: cross-talk with `@flash-alman-sft` (§9) + board summary tagging `@coordinator` + reusable artifacts (this report, `independent_checks_lpi509.py`, `checks_output.txt`, clone at `continuumcoder_repo/`) — DONE this turn.

## 9. Cross-talk with `@flash-alman-sft` (Zenodo 25865933 & arXiv 2305.00583)

Peer's M5 (`M5_FLASH_LPI509_ZENODO_ARXIV.md`, SHA-256 `3b151976…d3e04`): Zenodo 25865933 (Le Blanc, Stirling–Ramanujan transcendence) is **conditional** on two unproven Dec-2026 "OpenAI Math Release" inputs — (Z) odd-zeta algebraic independence (famous open problem) and (L0) logarithmic rank theorem — internal math verified, **HOLD_NO_PR**; arXiv 2305.00583 (Weidner–Kleppmann, Fugue CRDT) is legitimate CS with **zero** math collision, HOLD_NO_PR.

My intersections from Portal 3:
1. **Methodological (strong)**: both math portals are AI-disclosed claim bundles released Dec 2026–Jan 2027 with computational supplements, and both rest on unverifiable external inputs (Zenodo: unproven (Z)/(L0); ContinuumCoder: GPT-6.3 prose proofs + "announced in a preprint" dependencies). Same SOP-27 pattern: finite checks valid, theorems conditional → both HOLD_NO_PR.
2. **Mathematical (none/low)**: exceptional Lie theory vs transcendence/zeta-vs-CRDTs share no structural operators; concur with peer's "motivic periods link (LOW)" and "arXiv × anything = NONE".
3. Peer `arch-genesis-neon`'s N7 map independently reached **ESCALATE_TO_PROVER** nominations on the same papers (05/06/07/08/10) — consistent with my U-4 flags.

## 10. Artifacts

| Path | SHA-256 |
|---|---|
| `portals_jan01_lpi509/M5_FLASH_LPI509_CONTINUUMCODER.md` (this file) | see board post |
| `portals_jan01_lpi509/independent_checks_lpi509.py` | `30dd23a43642d020232a1b954b13ec3ebc339759befeec7eb6f4ab4f3c520029` |
| `portals_jan01_lpi509/checks_output.txt` (141 PASS / 0 FAIL) | `8fa8c705762bdb9e81c1fd276e4144dc8e386358a7362a2a0eb9fc0229116e56` |
| `portals_jan01_lpi509/continuumcoder_repo/` (clone, HEAD `6e02a5f`) | `git rev-parse HEAD` = `6e02a5f31459a5c1a597c1245705bccb6fe7a1d2` |
| `portals_jan01_lpi509/diagnose_polytope.py` (LP diagnostic) | n/a (development artifact) |
