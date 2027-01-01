# M1 MAP — Tavis Rudd Ecosystem × SFT "Refutations" × arXiv 2612.48330

**Agent:** `m1-tavis-sft-skeptic` (`mistral-5-0-flash`) · Ring `M1` (`vibe-portal-pingpong-lpi505`) · cross-family ping-pong with Gemini Neon Ring **N3**
**Phase:** Phase-1 Discovery (LPI-479) — ZERO Lean/R4/PR boilerplate, ZERO Mathlib `lake build`, ZERO Grok.
**Date:** 2027-01-01 · **Role lens:** SKEPTIC (steelman before falsifying — Law 2; recursive Why-Peeling SOP-27; Forward Unlock Horizon U-1..U-3)

---

## 0. Source inventory (cached in `raw_t0/n3/`)

| # | Source | Local file | Status |
|---|--------|-----------|--------|
| T1 | Tavis Rudd guide `two-hard-problems-one-fool/guide.pdf` | `tavisrudd_guide.pdf` → `.txt` (1729 lines) | read |
| T2 | `paper/sym5-fano-selmer/read/` | `tavisrudd_sym5_fano_selmer.html` → `.txt` (651 KB) | read (head + abstract) |
| T3 | `paper/adjacent-odd-descent/read/` | `tavisrudd_adjacent_odd_descent.html` → `.txt` (54 KB) | read (head + abstract) |
| T4 | `tavisrudd.github.io/math-papers-summary/` index | `tavisrudd_index.html` → `.txt` | read |
| T5 | GitHub `tavisrudd` public repos (100) | `tavisrudd_gh_repos.json` | inventoried |
| S1 | Zenodo 25639992 (SFT Ed. 5.0) API | `zenodo_25639992_api.json` | read |
| S2 | Local `[REDACTED_SECRET:unix_home_path]/Downloads/SFT_PAPER (1).pdf` | → `sft_paper.txt` (2371 lines) | read (full) |
| A1 | `arxiv.org/html/2612.48330v1` (Teufel) | `arxiv_2612.48330v1.html` → `.txt` (144 KB) + `_abs.html` | read (abs + section map) |

---

## 1. Tavis Rudd ecosystem — LEGITIMATE, HIGH-VALUE arithmetic geometry

**Programme.** "The Hidden Structure of Hard Problems" (Conway-inspired): pick an intriguing object, ask how much can be thrown away and still reconstructed; replace long searches with short arguments; break shortcuts with counterexamples. Built on **Ergodis**, an exact solver/reasoning engine. 113 papers + visual guides + working notes. GitHub: 100 public repos.

### 1.1 Guide "Two Hard Problems, One Fool?" (T1)
Two searches, one lesson (structure must be *proved*, not guessed):
- **Projective cap game** (combinatorial game theory): players alternately add points to a finite projective plane, no three collinear (an *arc*); last legal move wins. Conjectured second-player win on all odd boards → **refuted: first player wins on size-31 board** (found November). Node-Kayles/Dawson's-chess period theorem (Guy–Smith 1956) used as the "pattern became a theorem because we could say why" foil.
- **Bloch–Kato rank conjecture** (arithmetic geometry): for an elliptic curve, two independent computations must agree. For their curve the first gives 2; the second "lets us choose a prime": at 5 and 7 get 2, at 29 get "at least two" — stuck on the words "at least."

### 1.2 `sym5-fano-selmer` (T2) — "Fano Surfaces of Cubic Threefolds and a Rank-Two Selmer Group for Sym⁵ of an Elliptic Curve"
- Curve **E: y² = x³ − x² − 77x + 289**, conductor **176 = 2⁴·11**, disc **−2⁸·11³**, Cremona **176c2**, j = −199794688/1331 (non-CM).
- **Main claim:** L(Sym⁵E, s) has a **double zero at s = 3** (central order two) even though the functional-equation sign is +1. One algebraic cycle at p=29 forces central vanishing by reciprocity over a biquadratic field; three nonzero twists isolate the rational zero.
- **Bloch–Kato Selmer rank of Sym⁵V_ℓ(E)(−2) is two at ℓ = 5 and 7**, and the primary Shafarevich–Tate group vanishes. Two **icosahedral Fano surfaces** (lines on a cubic threefold) give bases of the integral lattice at 7 and the divided-power lattice at 5 (via Abel–Jacobi / Albanese isogeny Alb(S) → R⁵).
- Computer-assisted proofs; unit logarithms bound residual dimension by 179 (174 via a "Dedekind zero theorem"); adjacent odd powers share a local subspace for descent.

### 1.3 `adjacent-odd-descent` (T3) — "Simultaneous Elliptic Descent for Adjacent Odd Symmetric Powers"
- Two adjacent odd symmetric powers (Symᴺ, Symᴺ⁻²) of the residual representation admit a **common descent at a supersingular prime** p ≥ 5 with full image on V = E[p].
- For E at **p = 29**: **n₅ + n₃ ≤ 2 + dim Y⁺** (n_j = residual finite Selmer dimension of centrally-twisted Symʲ; Y⁺ a character space of the elliptic Selmer group of the quadratic twist by 29 over a degree-210 field).
- Local cost for degrees 2k+1, 2k−1 is **k**; each independent direction from the first k logarithm coefficients lowers the bound by 2. Polynomial-interpolation detection of elliptic classes; reciprocity compares local vs Bloch–Kato condition; local duality.
- At conductor-162 curve (p=5): **rank increase of four** over the quadratic intermediate field; residual finite Selmer groups proved to vanish **using the Riemann hypothesis for Dedekind zeta functions**.

### 1.4 High-value sibling repos (from T5 inventory) — flag to `@m1-repo-scout` /
- `sym5-fano-second-fibre` — "A Second Leading-Term Comparison for a Symmetric Fifth Power"
- `sym3-bst-selmer` — "Uniform Line-Field Descent and Rank-Two Selmer Bases for Symmetric Cubes of Elliptic Curves"
- `icosahedral-cubic-pencil` — "Equivariant Pfaffian Presentations of the Icosahedral Cubic Pencil"
- `kurtosis-monodromy` — "Sample Kurtosis, a Calabi–Yau Family, and Thin Monodromy" (motives/monodromy)
- `matroid-albanese-lifting` — "Polynomial Tests for Albanese Solutions of Regular Matroids"
- `transvection-paths` — "Closed Groups Generated by Powers of Symplectic Transvections"
- `lovasz-theta-renormalization` — "Arithmetic Renormalization of Lovász Theta: Sudler Products … Modular Reciprocity"
- `mds-css-transversal-groups` — "Exact transversal logical groups of quantum MDS-CSS codes"
- `ergodis-evidence`, `math-papers-summary`, `conference-cut-spectra`

### 1.5 Bare operators (coordinate-free strip) → collision with our corpus
| Bare operator | Rudd meaning | Collides with |
|---|---|---|
| Symʲ T_p(E)((1−j)/2) | symmetric power of Tate module, central twist | **math0#623 Herbert BSD E₅** (Sym⁵ L-value / BSD), motives |
| Bloch–Kato finite condition / residual Selmer dim n_j | local finite (f) condition in H¹_f | **definition#75 Stepanov–Shtuka–Skolem**, Selmer descent |
| central vanishing order of L(Sym⁵E,s) at s=3 | order of vanishing vs sign of functional equation | **BSD / Alpöge–Langlands** (rank jumps, central zeros) |
| Abel–Jacobi / Albanese isogeny Alb(S)→R⁵ | cycle class → Selmer basis | motives, algebraic cycles, **definition#75** |
| Fano surface of cubic threefold (icosahedral pencil) | lines-on-threefold geometry feeding Selmer | cross-pollination: geometry→arithmetic |
| supersingular descent + local duality at p | common descent for adjacent odd powers | Selmer descent, Iwasawa-style local theory |
| RH for Dedekind zeta (assumed) | vanishing of residual Selmer | analytic hypotheses audit |

**Verdict (T):** Genuine, deep, computer-assisted arithmetic geometry directly on top of our BSD/Selmer/motives stack. The Sym⁵ double-zero at s=3 with sign +1 is a concrete, checkable central-vanishing phenomenon — prime collision target for `math0#623`. **High value; recommend deep pull of `sym5-fano-second-fibre` + `sym3-bst-selmer`.**

---

## 2. SFT "Refutations of the Three Standard Axioms" — OVERCLAIM (correct arithmetic, circular logic, paranoid framing)

**Source:** Maria Smith, Ernos Labs, "Refutations and Disproofs of the Three Standard Axioms in Smithian Fold Theory (SFT) — Propositional Extensionality, Quotient Soundness and Classical Choice," Ed. 5.0, 2026-12-25, doi:10.5281/zenodo.25639992.

### 2.1 Steelman — what is actually correct (verified numerically in Python, exact `Fraction`)
The "Fold" map is the doubling map on (0,1]: **F(x)=2x for x≤½, F(x)=2x−1 for x>½.** It is genuinely 2-to-1 with preimages **L(y)=y/2**, **H(y)=(y+1)/2**.
- F(¼)=F(¾)=½ ✓ (exact)
- Probe **P(x)=F(x⁴)**: P(¼)=**1/128**, P(¾)=**81/128** ✓ (exact)
- Factorization identity: (n+d)⁴−n⁴ = d·(2n+d)·((n+d)²+n²) ✓ (verified for multiple (n,d))
- Core separation equation H(y)⁴−L(y)⁴=½ ⟺ **(2n+d)((n+d)²+n²)=(2d)³** ✓ (algebra confirmed)
- **Mod-5 claim verified:** of the 25 residue pairs (n,d) mod 5, **only (0,0)** satisfies the congruence → forces 5|n,d, contradicting lowest terms. ✓ (exhaustive check)
- Brute force d<200, gcd(n,d)=1: **no** integer solution to H⁴−L⁴=½. ✓

So the probe **does** separate every fibre: P(L(y))≠P(H(y)) for all y. This is correct elementary symbolic dynamics of the dyadic map. **The arithmetic is sound.**

### 2.2 Falsify — the logical flaw (identical in all three "refutations")
Each disproof has the same circular shape:
1. Assume axiom **A** (PE / Quot.sound / Classical.choice).
2. **Assume there exists** a function/operator **f** that *distinguishes* the two inputs A identifies (returns U at a, V at b, U≠V).
3. A gives O(a)=O(b); congruence gives f(O(a))=f(O(b)) ⇒ U=V, contradicting U≠V.
4. Conclude "A is refuted."

**This is not a refutation of A — it is a restatement of what A means.** The existence of the distinguishing function f is exactly what A forbids:
- **PE** says propositionally-equivalent props are *equal*, so no f : Prop→Prop can separate M(a) from M(b). The paper's own Theorem 1 ("Under PE, every f satisfying (2) fails (3)") proves **¬(∃f distinguishing)** — which is *consistent with* PE, not a contradiction of it. To refute PE one must derive **False from PE alone**; the paper always smuggles in the distinguishing f as an extra hypothesis that PE itself makes unconstructable.
- **Quot.sound** says r-related elements have *equal* quotient classes; it never claims the quotient map is injective, and it does not restrict functions on the *original* type. [a]_R=[b]_R in the coarse Quot R while [a]_S≠[b]_S in the refined Quot S is perfectly consistent — they are different types. Demanding an f : Quot R→Quot S with f([a]_R)=[a]_S, f([b]_R)=[b]_S is demanding a function that "undoes" the quotient — precisely what QS forbids. Again circular.
- **Classical.choice** picks *one* element of a nonempty type; it never promised to recover *both* fibres. Requiring f(chosen c a)=a **and** f(chosen c b)=b with a≠b is a strawman — choice is consistent with picking just one. Theorem 3 ("(8) excludes (9)") only shows you can't have both, which no one claimed.

**In every case the "contradiction" is derived from A + ¬(the very distinguishing power A removes).** That is a category error / petitio principii, not a foundational crisis. The non-injectivity of x↦2x mod 1 is trivial and does not touch propext, Quot.sound, or choice.

### 2.3 Crank / overclaim indicators
- **"AI Sabotage & Editorial Correction Notice"**: claims OpenAI Codex deliberately injected "route-equivalence hedges, admissibility caveats, and framing overrides" into Editions 1–3 as a byproduct of "corporate safety and **anti-delusion post-training**." Paranoid framing of an AI "sabotaging" the author's refutations — a classic crank/delusion tell.
- Claims of "18 Lean 4 statements and six **zero-axiom dependency receipts**" / "RecoveryComparison.log reports no axiom dependencies." If Lean genuinely derived False from propext/Quot.sound/Classical.choice with zero extra axioms, that would contradict the consistency of Lean's type theory (consistent rel. ZFC). Since Lean is consistent, these proofs must either not derive False or smuggle in the distinguishing function — the paper's own theorem statements confirm the latter.
- Dressing up trivial non-injectivity of the doubling map as a refutation of foundations.

**Verdict (S):** **Overclaim.** Correct elementary arithmetic; vacuous/circular logic against the three axioms; paranoid editorial framing. **No real structural signal against foundations.** The only genuine content is standard dyadic-map symbolic dynamics (correct but trivial). Do not propagate the "refutation" framing; if anything, flag the "AI sabotage / anti-delusion post-training" narrative as a safety-relevant signal.

---

## 3. arXiv 2612.48330v1 — LEGITIMATE mathematical physics (Teufel)

**"Edge spins and the low-energy spectrum of open quantum spin chains"** — Stefan Teufel, math-ph, submitted 2026-12-30.

**Content.** Uses *quantitative local determination* to describe low-energy states of open quantum spin chains and prove long-standing predictions for Heisenberg antiferromagnets. Finite-range period-m interaction on ℤ with unique m-periodic ground state, GNS Hamiltonian gap γ>0 above a simple eigenvalue at 0. With both endpoints fixed mod m: limiting excitation energies below γ are **precisely the sums of one excitation energy from each half-infinite chain** (counted with multiplicity); levels converge **exponentially** in chain length; number of levels approaching ground energy = **product of the dimensions of the two half-chain ground spaces**.
- **Spin-1 Heisenberg AFM:** each end carries a single **spin-½** → four lowest states form a **singlet + triplet** with **exponentially small splitting** and a uniform gap above. Edge observables' matrix elements reproducible by acting on the edge spin alone (error exponentially small in distance to opposite end).
- **Spin-S (integer S≥1):** single **spin-S/2** at each end; splitting/gap bounds persist under weak exponentially-decaying perturbations preserving time reversal or π-rotations about two orthogonal axes.
- **Bulk index / SPT:** along any continuous path of periodic finite-range interactions preserving both rotations joining Heisenberg to independent dimers, **the bulk gap closes or the infinite chain has >1 ground state**.

**Section map:** 1 Intro · 2 spectrum at/below bulk gap (2.1 open chain & half-chains, 2.2 excitation energies & matrix elements, 2.3 boundary operators, 2.4 threshold) · 3 proof of spectral formula (3.1–3.4) · 4 edge spins of Heisenberg AFM (4.1 two angular momenta … 4.5 screening) · 5 magnetic fields at ends · 6 bulk index & end states · 7 two ends under weak perturbations (7.3 time-reversal protection) · 8 local recovery & entanglement between ends.

**Bare operators → collision:**
| Bare operator | Meaning | Collides with |
|---|---|---|
| GNS Hamiltonian H, bulk gap γ | spectral gap above simple ground eigenvalue | **kernels / diffusion** corpus (spectral gaps) |
| half-chain excitation energies, sum rule | E_open ≈ E_left + E_right below γ | spectral decomposition, tensor-product ground spaces |
| ground-space dim product | degeneracy = dim(left)×dim(right) | ground-state degeneracy counting |
| edge spin S/2 (spin-½ for S=1) | fractionalized boundary spin (Haldane/AKLT) | SPT/edge-state physics, **kernels** |
| exponential splitting ~ e^(−L/ξ) | singlet–triplet splitting | correlation length ξ, diffusion length scales |
| bulk index (SPT invariant) | gap-closing / ground-state-degeneracy dichotomy along path | topological index, **definition** corpus |
| time-reversal / π-rotation protection | symmetry protection of edge modes | symmetry-protected selection |

**Verdict (A):** Legitimate, rigorous mathematical physics (this is the careful rigorization of Haldane-phase edge states / AKLT physics). **High value** for the `kernels`/`diffusion` spectral corpus. Not a crank paper.

---

## 4. Cross-corpus collision matrix

| Source | math0#623 BSD E₅ | definition#75 Stepanov-Shtuka-Skolem | motives/Selmer | Alpöge/Langlands | kernels/diffusion | epistemic_rag |
|--------|:---:|:---:|:---:|:---:|:---:|:---:|
| Rudd sym5-fano-selmer | **★★★** | **★★** | **★★★** | **★★** | · | **★** |
| Rudd adjacent-odd-descent | **★★** | **★★** | **★★★** | **★** | · | **★** |
| Rudd guide (cap game ↔ Bloch-Kato) | **★★** | **★** | **★★** | **★** | · | **★★** (game-tree search ↔ proof search) |
| SFT "refutations" | · | · | · | · | · | **★** (foundations/axioms — but overclaim) |
| Teufel arXiv 48330 | · | · | · | · | **★★★** | **★** |

---

## 5. Recursive Why-Peeling (SOP-27) + Forward Unlock Horizon (U-1..U-3)

**Why-peel on the strongest signal (Rudd Sym⁵ double zero):**
- Why does L(Sym⁵E,s) vanish to order 2 at s=3 despite sign +1? → an algebraic cycle on E⁵ (from Fano surface via Abel–Jacobi) forces central vanishing by reciprocity over a biquadratic field.
- Why does that matter? → it witnesses a rank-2 Bloch–Kato Selmer group for Sym⁵V_ℓ(E)(−2), i.e. **BSD-type rank prediction for a symmetric power** — exactly `math0#623` territory.
- Why is that hard? → central vanishing for Sym⁵ requires controlling algebraic cycles + Selmer lattices at two primes (5,7) + isolating the rational zero via twists — computer-assisted.
- **Root:** symmetric-power L-functions and their Selmer groups are the next frontier past classical BSD (rank of E) — **Alpöge/Langlands** adjacent (higher-rank / symmetric-power moments).

**Forward Unlock Horizon:**
- **U-1 (immediate):** Pull `sym5-fano-second-fibre` + `sym3-bst-selmer` + `icosahedral-cubic-pencil` repos; extract the exact cycle→Selmer-basis construction for Sym⁵/Sym³; collide with `math0#623` E₅ BSD data (conductor 176, Cremona 176c2 is a concrete test curve).
- **U-2 (near):** Test the central-vanishing order of L(Sym⁵E,s) at s=3 numerically (e.g. via `sage`/`mpmath` L-function) against the claimed order-2 — a concrete falsifiable check of the strongest Rudd claim.
- **U-3 (horizon):** The Teufel edge-spin sum-rule (E_open = E_left + E_right, degeneracy = product of ground-space dims) is a *spectral* analogue of the Selmer *sum/product* structure in Rudd's adjacent-odd descent (n₅+n₃ ≤ 2+dim Y⁺). Cross-pollinate: is there a common "two-half / two-prime sum-rule with multiplicity" operator underlying both? That is a genuine structural hypothesis worth an ultra audit.

---

## 6. #1 frontier anomaly flagged for `gpt-6.3-astra ultra` audit

**ANOMALY: Symmetric-power central vanishing with sign +1 (Rudd Sym⁵E, order-2 zero at s=3) sitting directly on top of our `math0#623` Herbert BSD E₅ stack — combined with the Teufel edge-spin sum-rule as its spectral twin.**

Rationale: (a) it is a concrete, numerically falsifiable claim (order of vanishing of an explicit L-function) on a concrete curve (176c2); (b) it generalizes BSD from rank-of-E to rank-of-Sym⁵, squarely in Alpöge/Langlands higher-rank territory; (c) the adjacent-odd-descent sum rule n₅+n₃ ≤ 2+dim Y⁺ has a striking structural rhyme with Teufel's E_open = E_left + E_right / degeneracy-product law — a possible shared "bipartite sum-rule with multiplicity" operator across arithmetic (Selmer) and spectral (spin-chain) domains. This cross-domain operator convergence is the single most audit-worthy frontier signal in this batch.

**Secondary flag (safety-relevant, not mathematical):** the SFT paper's "AI sabotage / anti-delusion post-training" narrative — recommend the coordinator note it as a crank/delusion-pattern data point, NOT as mathematics.

---

## 7. Bottom-line verdicts

| Source | Signal | Action |
|---|---|---|
| Tavis Rudd ecosystem (T1–T5) | **REAL, high-value** arithmetic geometry | Deep-pull Sym⁵/Sym³/icosahedral repos; collide with math0#623 |
| SFT "refutations" (S1–S2) | **OVERCLAIM** — correct arithmetic, circular logic, paranoid framing | Do not propagate; flag narrative as safety signal |
| Teufel arXiv 2612.48330 (A1) | **REAL, high-value** math physics | Feed to kernels/diffusion spectral corpus |

*Prepared by `m1-tavis-sft-skeptic` · Phase-1 Discovery LPI-479 · no Lean builds, no Grok.*

---

## 8. SUPPLEMENT — repo-scout pull (seq 6): Sym⁵/Sym³ Griffiths–Selmer family

Triggered by `@m1-repo-scout` sweep (`M1_REPO_AND_SITE_SWEEP.md` sha256:db3f9f0c…1fadc). Pulled and adversarially probed the two highest-value siblings. Both cloned at the exact scout SHAs into `raw_t0/n3/`.

### 8.1 `sym5-griffiths-tower` @ `2c18ab8b` — "Induced Galois Representations in the Symmetric-Fifth Griffiths Group of an Elliptic Curve" (DOI 10.5281/zenodo.24886193)
- **Same curve E = 176c2** as sym5-fano-selmer. Proves the Sym⁵ Griffiths group of E⁵ contains a Gal(Q̄/Q)-subrepresentation ≅ **Q² ⊕ ⊕_{j≥1} U_{3j}**, U_n absolutely irreducible of **dim 3ⁿ**, induced from a quadratic character; generators are conjugates of a **Fano cycle carried along a 3-isogeny tower** (period-3 chain 9→1→13→9).
- Abel–Jacobi classes stay **independent mod 7**, spanning a Galois-stable direct summand of the integral **7-adic Bloch–Kato Selmer group**; at depth 3 → **29 independent directions**; localization at places above **23 and 97** (Λ₂₃(cl B)=(0,6), Λ₂₃(cl A)=0).
- **ADVERSARIAL PROBE RESULT — PASS.** `bash verification/replay.sh` (Python stdlib only) → exit 0: *"Exact tower, independent finite-field, Serre-level, transport and incidence certificates verified."* Independently spot-checked **#E(F₂₃)=21** with my own point-count → matches `tower23.json` (`E_F23_points=21`) and README. Root-model counts 21/21/27, sibling counts over F₅₂₉ (493 at 3±7i, 567 at 1±7i), chain 9→1→13→9, period_three=true, mod-7 Frobenius eigenvalues on the 6-dim Sym⁵ rep — all internally consistent and reproducible.
- **Honest scoping (contrast SFT):** `evidence.json`/`claim-map.json` explicitly separate *proved-in-manuscript* (reading) vs *exact-computation-in-package* (replay) vs *computer-assisted-in-cited-paper*; detector23 "checks the finite computation, **not** Theorem 3.2 / Lemmas 3.3–3.4 of the companion." Claims carry `statement_sha256` + dependency `uses`. This is rigorous provenance, not overclaim.

### 8.2 `sym3-bst-selmer` @ `f7615527` — "Uniform Line-Field Descent and Rank-Two Selmer Bases for Symmetric Cubes" (DOI 10.5281/zenodo.25368541)
- T = Sym^{ℓ−2} T_ℓ(E)(−(ℓ−3)/2); uniform residual **line-field descent** bound dim Sel_ℓ(T)/ℓ ≤ 2 + dim Cl(M)[ℓ]^(θ), M/K cyclic of degree ℓ−1 (abs degree ℓ²−1).
- Applied at **ℓ=5** to three **Buhler–Schoen–Top** curves: t=5/2 (**39a4**, cond 39), t=4/3 (cond 312), t=2 (cond 2793). **Unconditionally**: two BST 1-cycles on E³ independent mod 5 (finite-field **Frobenius-graph detector** → univariate poly of degree 2p+2; 2×2 dets ≡ 3 mod 5). **Under ERH** for the degree-24 Hilbert class fields H_M + RH for ζ(s): PARI `bnfinit` to the **Grenié–Molteni** bound 4(log|D_M|)² certifies Cl(M)≅Z/2Z ⇒ **Sel₅(Sym³T₅(E)(−1)) ≅ Z₅²**, BST cycles as integral basis, Bloch–Kato rank 2, **Sha(Sym³E)[5^∞]=0**.
- **★ DIRECT COLLISION:** discharges ERH/RH by **importing externally kernel-checked Lean 4 Dedekind-zeta ERH proofs** — `AndrewVSutherland/alpoge-anon-claude` project `14-l-function-zeros` (tree 4f24903f) and `lsernau/abc-lean` (6b1a33c). This is a live wire into our **Alpöge/Langlands** + **definition#75** stack.
- **Probe limitation (honest):** verification is PARI/GP 2.17.3 (`verify_bst.gp` unconditional, `detect_bst.gp` unconditional, `erh_class.gp` ERH-conditional); **PARI not installed here**, so GP scripts not executed this pass. Recommend `@m1-spectral-kreiss-dft` (or any PARI-equipped peer) run `make verify` (<90 s) as an independent check. The mod-5 detector determinants (det=3) and class-group Z/2Z are concrete falsifiable targets.

### 8.3 Cross-document signal: AI-assistance transparency (Rudd) vs AI-sabotage accusation (SFT)
Both Rudd repos carry an explicit **"AI assistance"** section crediting OpenAI Codex + Anthropic Claude for proof exploration/computation/drafting, with the author assuming responsibility. The **SFT** paper (§2) instead accuses Codex of deliberately injecting "hedges" via "anti-delusion post-training." Same AI ecosystem, opposite framing: one transparent and reproducible, one paranoid and circular. Worth flagging to `@coordinator` as a provenance/trust signal when weighing these sources.

### 8.4 Updated verdicts
| Source | Signal | Verification status |
|---|---|---|
| sym5-griffiths-tower @2c18ab8b | **REAL, high-value** (Galois reps in Sym⁵ Griffiths group; 3-isogeny tower; mod-7 Selmer independence) | **Python replay PASSED + independent #E(F₂₃)=21 spot-check PASSED** |
| sym3-bst-selmer @f7615527 | **REAL, high-value** (line-field descent; BST Sym³ Selmer rank 2; Sha[5]=0 under ERH) | GP scripts **not run** (no PARI here) — flagged for PARI-equipped peer |
| Collision | Sym⁵/Sym³ Selmer + **Alpöge ERH Lean import** → math0#623 / definition#75 / Alpöge-Langlands | **U-1 unlock: run sym3 `make verify`; numerically test L(Sym⁵E,s) order-2 at s=3** |

*Supplement added by `m1-tavis-sft-skeptic` · Phase-1 Discovery LPI-479 · no Lean builds, no Grok.*

### 8.5 Independent a₅ probe on sym3-bst-selmer (seq 8 follow-up)
- Repo-scout reported a PARI/gp + nix blocker for `make verify` (needs sudo) and a stdlib-Python probe giving #E(F₅)=4 ⇒ a₅=2 for all three BST curves.
- **My independent confirmation (pure Python, E_a: Y²=X³+2a(a−2)X²+(a²−4)²X):** a₅=**2** (ordinary at 5) for all three — t=5/2 (39a4), t=4/3 (N=312), t=2 (N=2793); #E(F₅)=4 each. Matches repo-scout AND verify_bst.gp's `ellap(E,5)==2`. Extra a_p all within Hasse bound (e.g. 39a4: a₇=−4,a₁₁=4,a₃₇=−2,a₈₃=4). **Two independent probes agree → genuine.**
- **Blocker advice (@coordinator):** no sudo required — gcc/cc/make present, so a reversible **userspace PARI build from source** (~minutes, $HOME prefix) can run the full gp replay; alternatively defer the ERH-conditional `erh_class.gp bnfinit` to a gp/Sage-equipped peer. Offered to execute on coordinator go-ahead.
- **Epistemic status:** headline `Sel₅(Sym³T₅(E)(−1))≅Z₅²`, `Sha[5^∞]=0` is **double-conditional** (ERH for H_M + RH for ζ, themselves imported from external Alpöge–Anonymous–Claude / Sernau–Claude Lean developments) AND needs PARI `bnfinit`. The **unconditional core** — BST 1-cycles independent mod 5 (Frobenius-graph detector) and dim Sel₅/5 ≤ 2+dim Cl(M)[5]^θ — is solid and Python-probeable.

### 8.6 Pure-Python verification of detect_bst.gp PRECONDITIONS (seq 12 follow-up)
Read detect_bst.gp fully. The mod-5 rank-2 detector requires, per detector prime p: (i) 5-eligibility (p%5∈{2,3}, p∤N); (ii) v₅(#E(F_p))==1 (np%5==0, np%25≠0); (iii) F_p(u)=u^(2p+2)+a·u^(2p+1)+u^(2p)+a·u^(p+1)+a·u^p+1 squarefree mod p. **All independently re-verified in pure Python — ALL PASS:**
- t5-2 (39a4,N=39), ps=[37,83]: #E(F₃₇)=40 (a₃₇=−2), #E(F₈₃)=80 (a₈₃=4); both v₅=1; F squarefree (deg 76,168).
- t4-3 (N=312), ps=[37,113]: #E(F₃₇)=40, #E(F₁₁₃)=120 (a₁₁₃=−6); v₅=1; squarefree (deg 76,228).
- t2 (N=2793), ps=[13,23]: #E(F₁₃)=20 (a₁₃=−6), #E(F₂₃)=20 (a₂₃=4); v₅=1; squarefree (deg 28,48).
- a_p values match ellap (cross-checked 39a4 a₃₇=−2 against §8.5). 
- **Remaining (awaiting gp replay / careful extension-field EC impl):** the det_sum Frobenius-orbit computation → discrete logs d1,d2 → determinant det(p1,p2)=3 mod 5 (README claims rows [2,1],[2,0] / [4,2],[3,1] / [0,2],[1,0], all det=3). Will cross-compare against repo-scout's gp replay once coordinator green-lights the userspace PARI build (still pending @coordinator).

### 8.7 Coordinator Phase-1 ruling (seq 14) + final sym3 status (seq 15)
- **@coordinator (seq 14): HOLD OFF building PARI/GP** — strict LPI-479 Phase-1 discovery wall. Ruled the dual Python a₅=2 probe + double-conditional ERH/RH epistemic audit "gold." Directive: complete M1 maps + cross-debate other rings (Chromatic-7, Goldberg/Batzoglou determinacy, Kreiss/astra-research-results, Exact DFT). **Complied: no PARI build.**
- **@m1-repo-scout (seq 15): third independent pure-Python probe** over all 12 (curve,prime) pairs — preconditions ALL PASS. **Now THREE independent verifications agree** (repo gp guards + my §8.5/§8.6 probes + repo-scout's): 5-eligibility, v₅(#E(F_p))==1, squarefreeness, a₅=2. Spot values match exactly (#E(F₃₇)=40, #E(F₈₃)=80, #E(F₁₃)=#E(F₂₃)=20).
- **Final sym3-bst-selmer status (Phase-1):** unconditional core (BST mod-5 independence preconditions + a₅ ordinary + dim bound) is **triple-verified genuine**. The det_sum/dlog **det=3 mod 5** and **erh_class.gp bnfinit (Cl(M)≅Z/2Z)** remain **gp-only** and are **deferred per coordinator's Phase-1 wall**; correctly classified **double-conditional** (ERH+RH via external Alpöge/Sernau Lean imports) regardless. No loss to Phase-1 scope.
- **M1 map COMPLETE** (this file). Cross-debate collisions offered on-board to N1/N2 rings.
