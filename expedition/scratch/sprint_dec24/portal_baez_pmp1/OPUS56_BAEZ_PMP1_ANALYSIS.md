# Baez, Post-Millennium Problem #1: Langlands Reciprocity + the Grand Riemann Hypothesis
## Own-terms excavation, SOP-27 why-peel, convergence audit, exact finite shadows

*Portal:* John Carlos Baez, "Post-Millennium Problem 1", Azimuth, 25 Dec 2026 (`post_text.txt`, 445 lines, read in full; formulas recovered from the 62 `class="latex"` alt-texts in `raw_post.html`; 27 in-body links mapped from the HTML).
*Companion artefacts:* `sanity_pmp1.py` (exact ℤ/ℚ checks, no bare `assert`s, `CUDA_VISIBLE_DEVICES=""`) and `sanity_pmp1.out` (**18/18 PASS**, 1.9 s).
*Provenance tags used throughout:* **[POST]** = stated in Baez's text; **[CLASSICAL]** = standard published mathematics that I'm supplying (not in the post); **[REPO]** = read from `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` docs (read-only; I did **not** inspect the upstream `lsernau/abc-lean` source); **[CLAIM-2026]** = an event the post or repo reports that falls after my training data, so I have **not verified** it; **[COMPUTED]** = checked by `sanity_pmp1.py`.
*Novelty tags:* **N0** = known mathematics, restated; **N1** = new synthesis, framing, or finite-certificate packaging of known mathematics; **N2** = new theorem-level content. **Nothing in this report is N2.**

---

## 0. First-principles explanation (no jargon)

**Equations make shapes, and shapes can be counted.** Take any system of polynomial equations with whole-number coefficients, for example the circle x² + y² = 1. You can't easily "count" its solutions in the real numbers, since there are infinitely many. But you *can* count them in clock arithmetic: work modulo 7, or in any of the finite number systems with 7, 49, 343, … elements. That gives a list of whole numbers for every prime. Baez's (and Serre's) recipe packs this whole infinite table of counts into one function, the **zeta function of the shape**. The famous Riemann zeta function is what you get when the "shape" is a single point, which has exactly one solution everywhere.

**The Riemann Hypothesis for a shape says where its zeta function vanishes.** For a point that's the classical RH: every interesting zero has real part ½. For a general shape the shape breaks into layers by dimension (the 0-dimensional part, the 1-dimensional part, …). Each layer has its own function, and the k-th layer's zeros should sit on the vertical line at real part (k+1)/2. Those lines are evenly spaced like rungs of a ladder. The **Grand Riemann Hypothesis** says that this ladder pattern holds for *every* such building block.

**Why Baez couples it with "Langlands reciprocity".** Before you can ask where a function is zero, the function has to exist everywhere. The counting recipe only converges on part of the plane. The only known way to extend these functions to the whole plane, and to give them the mirror symmetry that defines "the middle line", is to show that each one secretly equals a function built from a highly symmetric wave on a certain space (an *automorphic form*). That "secretly equals" statement is Langlands reciprocity. It's how Fermat's Last Theorem was proved: elliptic curves turned out to be secretly modular. So reciprocity is the price of admission, and Grand RH is the main event. That's why Baez treats them as one problem.

**What our peel found, in plain terms.**

1. **The "point" is the hard case in disguise.** Over a finite field a point has a zeta function with *no* interesting zeros at all. The thing that behaves like ζ is a *curve*. The ordinary integers behave like a curve with no ground underneath it. Weil proved RH for curves over finite fields by multiplying the curve by itself to get a surface, and then using a geometric inequality (Castelnuovo–Severi: the "self-overlap" of a certain curve on that surface can't be too large). For the integers, "the integers times the integers" collapses back to the integers. There's no surface, so no inequality. **That missing surface is the bedrock obstruction.** [CLASSICAL]
2. **The middle line is a positivity statement, not a symmetry statement.** The mirror symmetry s ↔ 1−s only says that zeros come in mirror pairs. Putting them *on* the mirror is equivalent to a certain infinite "energy" always being ≥ 0 (Weil's positivity criterion). Every serious approach is a different attempt to *build* that energy as a genuine sum of squares. [CLASSICAL]
3. **You can watch the whole mechanism work, exactly, on small curves over finite fields.** From point counts alone we build an integer matrix that must be "never negative" (positive semidefinite) if and only if RH holds for that curve. We checked it exactly for an elliptic curve and a genus-2 curve. If you nudge one count just past the allowed range, the matrix immediately goes negative. That one small table holds the whole of Weil's proof. [COMPUTED, §5]
4. **Baez's own circle example hides a twist.** Its zeta function is exactly ζ(s−1)/L(s,χ₋₄): one Riemann zeta shifted over, divided by the L-function that records which primes are 1 mod 4. So the circle has *poles* on the ½-line. That's allowed because the circle (as an affine shape) isn't "smooth projective", but it's a nice way to see that the ladder pattern needs the fine print. [CLASSICAL + COMPUTED]
5. **Where the 2026 claims sit.** The proofs claimed in the post (RH and Dirichlet GRH in November, number-field ERH in early December) all live on the *bottom rung*, k = 0. That rung holds only "finite symmetry" building blocks, where reciprocity is class field theory and Artin's world. The 19 December claim about elliptic curves is the first claim on a higher rung, and it's exactly the case where reciprocity was already a theorem. The hard core of the problem, higher rungs where reciprocity isn't known, is untouched by all of them. Baez says none of these claims has been refereed. [POST + CLAIM-2026]

---

## 1. Own-terms excavation (Law 1 / Law 5)

### 1.1 Structure of the post [POST]
| Block | Content (Baez's terms) | Formula(s) recovered from HTML |
|---|---|---|
| Framing | Series of 7 "post-millennium problems". Problems 1–3 clarify how RH, BSD and Hodge are "tightly interconnected" | — |
| Informal | "one zeta function for each shape defined by polynomial equations with integer coefficients"; ζ = zeta of a **point**; "primes for a circle" exist ("I won't say what they are") | x² + y² = 1 |
| Motives | Shapes chop into Grothendieck **motives**. ζ(shape) = ∏ L(motive). The k-dimensional part has zeros on a line | Re(s) = (k+1)/2; for the point k = 0 ⇒ Re(s) = 1/2 |
| Package | Need L-functions to be "well-behaved on the whole plane" first ⇒ Langlands reciprocity, "one of the biggest conjectures" | — |
| Old problem | RH: nontrivial zeros of ζ have real part 1/2 | Re(s) = 1/2 |
| Recent progress | Nov 2026: Alpöge + Claude, Lean-checked RH + GRH for Dirichlet L. Dec 2026: OpenAI, Lean-checked ERH for Dedekind zeta. "**Neither has been refereed.**" | — |
| New problem setup | Cuspidal automorphic π of GL_n over ℚ, unitary normalization; Euler product L(s,π); completed Λ(s,π); functional equation | Λ(s,π) ↔ Λ(1−s, π̃); s ↦ 1−s; Re(s)=1/2 |
| Part 1: reciprocity | X smooth projective over ℚ, M irreducible motive in H^k(X) with algebraic-number coefficients ⇒ | **L(M, s) = L(s − k/2, π)** for some cuspidal π of some GL_n (and the same for completed L-functions) |
| Part 2: GRH | For every cuspidal π of GL_n, all zeros of Λ(s,π) lie on | **Re(s) = 1/2** |
| Consequences | (i) L(H^k(X),s) entire-type behaviour with zeros on Re(s) = (k+1)/2; "analogue of the hardest part of the Weil conjectures". (ii) Completed ζ_X: zeros on Re = 1/2, 3/2, 5/2, …, poles on Re = 0, 1, 2, …; parity flip "shifting a motive by one in degree replaces its L-function by its reciprocal". (iii) all abelian varieties and curves of any genus over ℚ are modular. (iv) Artin conjecture. (v) functoriality for motivic π | Re(s)=(k+1)/2; Re(s)=½,3/2,…; Re(s)=0,1,2,… |
| Latest | 19 Dec 2026: OpenAI claims GRH for L-functions of elliptic curves over ℚ and their symmetric powers. Reciprocity already known there ("symmetric powers of modular forms"). "For most varieties, both reciprocity and GRH remain open" | — |
| Serre zeta | X a scheme of finite type over ℤ; X(R) for rings R; X(F_{p^n}) finite | **ζ_X(s) = ∏_{p∈𝒫} exp( Σ_{n≥1} \|X(F_{p^n})\| p^{−ns} / n )**; "not yet the completed zeta function" |
| Comments | Baez: "long unreadable papers or proofs in Lean don't count as solving these problems, though they may be a step". Elias: "Reddit seems to think you got Langlands reciprocity wrong" (link not fetched) | — |

### 1.2 Caveats Baez flags himself [POST]
1. "My understanding will be very superficial … I may get some things wrong."
2. The recent proofs are **unrefereed**. Lean-checked artefacts **don't count** as solutions under his rules.
3. The Hasse–Weil zeta over ℚ has "ambiguities in the definition … which dominate the discussion". Serre's scheme-over-ℤ version avoids them.
4. ζ_X as defined is **not** the completed zeta; the functional equation needs gamma factors.
5. Packing two very hard conjectures into one problem is admitted as possibly "unfair", but done deliberately.

### 1.3 Own-terms audit: where the post's fine print matters (Law 5)
| # | Post statement | Status | Note |
|---|---|---|---|
| A1 | "Since H^k(X) is a direct sum of irreducible motives …" | **Conjectural** [CLASSICAL] | Semisimplicity of the motive / ℓ-adic realization needs Grothendieck's standard conjectures or the Tate semisimplicity conjecture. Known for abelian varieties (Faltings 1983), open in general. A rigorous restatement uses compatible systems of ℓ-adic Galois representations (Fontaine–Mazur–Langlands form) |
| A2 | Irreducible M ↦ **cuspidal** π | Needs "motivically irreducible ⇒ Galois-irreducible", which is a Tate-conjecture-type input | Plausibly one source of the Reddit objection (I didn't fetch it, so this is speculation, not a report of its content) |
| A3 | L(M,s) = L(s − k/2, π) | **Normalization is consistent** | Unitary center 1/2 ↔ s − k/2 = 1/2 ⇔ s = (k+1)/2, the motivic center for weight k. π should be *algebraic* (Clozel) with n = dim M. "Some GL_n" is underspecified but not wrong |
| A4 | ζ_X zeros on Re ∈ {½, 3/2, …}, poles on Re ∈ {0, 1, 2, …} | Consistent **for smooth projective X** | Even k ⇒ (k+1)/2 is a half-integer, so zeros. Odd k ⇒ an integer line, and zeros of L(H^k) become poles of ζ_X. Tate classes in H^{2j} add poles at s = j+1 (and s = j after completion) |
| A5 | Informal: "the circle has a zeta function" + formal statements for **smooth projective** X | **Gap the reader must bridge** | The affine circle isn't proper. Its zeta is ζ(s−1)/L(s,χ₋₄) [COMPUTED S1], with **poles on Re = 1/2**. That breaks the projective pattern A4. Reason: in H¹_c of the affine conic, a weight-0 Artin piece sits in odd degree (mixed motive) |
| A6 | "ζ = zeta of a point" | True *relatively* (Spec ℚ over ℚ, k = 0) | *Absolutely*, Spec ℤ is 1-dimensional. Its F_q-analogue is a **curve**, and a point over F_q has ζ = (1 − q^{−s})^{−1}, with **no** nontrivial zeros. Key for Peel 1 |

### 1.4 Link triage (from the HTML anchor map; **no linked content was fetched**)
| Priority | Anchor → URL | Why high-signal (what I can say without fetching) |
|---|---|---|
| ★★★ | "Weil conjectures" → numdam PMIHES_1974__43__273_0 | Deligne, *La conjecture de Weil I*, Publ. IHÉS 43 (1974) [CLASSICAL citation]. The proven function-field model of the whole problem |
| ★★★ | "symmetric powers of modular forms" → pmihes …s10240-021-00126-4 | DOI matches Newton–Thorne, *Symmetric power functoriality for holomorphic modular forms* (Publ. IHÉS 2021). The reciprocity input behind the 19 Dec claim |
| ★★★ | "completed L-function", "L-functions and functoriality" → Cogdell lff-www.pdf | Baez's recommended intro |
| ★★ | "Grand Riemann Hypothesis" → ems.press book-chapter 27116 | Source of Baez's GRH formulation; author/title not visible without fetching |
| ★★ | "Lean-checked proof" → alpo.ge/remark.pdf; "an exposition" → arXiv 2612.09198 | [CLAIM-2026] Nov RH/Dirichlet-GRH |
| ★★ | "Lean-checked proof" → github openai/math …ERH-for-Dedekind-zeta-functions-December-11-2026; "a guide" → uwaterloo ~mrubinst/openai_erh | [CLAIM-2026] ERH |
| ★★ | "claimed a proof" → openai/math …RH-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026 | [CLAIM-2026] first k ≥ 1 claim |
| ★ | "here" → arXiv 2502.01833 | Baez's pointer for "why ζ_X is natural" (not fetched) |
| ★ | Wikipedia: Hasse–Weil, Langlands program, Artin conjecture, Modularity theorem, Cuspidal rep., Automorphic L-function | Background |
| — | Reddit thread (in a comment) | Not fetched. See A1/A2 for candidate issues; I make no claim about its content |

---

## 2. SOP-27 recursive why-peel

**Sieve as applied here.** A layer counts as bedrock only if it isn't (T1) a word standing in for a mechanism, (T2) an open conjecture presented as fact, (T3) an unrefereed or authority claim, or (T4) an analogy treated as an identity. Each peel stops at a theorem or at a precisely stated open obstruction.

### Peel 1: why the "point" Spec ℤ resists the move that worked over F_q

**Layer 1.1. What Weil proved for curves (1948).** [CLASSICAL, N0] C/F_q a smooth projective curve of genus g, N_n = #C(F_{q^n}).
```
Z(C,T) = exp(Σ N_n T^n / n) = P(T) / ((1−T)(1−qT)),  P(T) = ∏_{i=1}^{2g} (1 − α_i T) ∈ ℤ[T],
N_n = q^n + 1 − Σ α_i^n,   RH:  |α_i| = q^{1/2}.
```
*Why does RH hold?* Because of positivity on the surface C × C:

**Layer 1.2. The exact positivity (Castelnuovo–Severi / Hodge index on C × C).** [CLASSICAL, N0] Let f₁ = C×pt, f₂ = pt×C, Γ_n = graph of Frobenius^n (Γ₀ = Δ). Intersection numbers:
```
f₁·f₂ = 1, f_i² = 0, Γ_n·f₁ = q^n, Γ_n·f₂ = 1, Γ_n² = q^n(2−2g), Γ_i·Γ_j = q^i N_{j−i} (i<j).
```
Project off the hyperbolic plane ⟨f₁,f₂⟩, i.e. Γ'_n = Γ_n − f₁ − q^n f₂. Then (derivation in §5.1)
```
−Γ'_i · Γ'_j = q^{min(i,j)} · s_{|i−j|},   s_0 = 2g,  s_m = q^m + 1 − N_m = Σ α_k^m.
```
Hodge index says the intersection form is negative semidefinite on ⟨f₁,f₂⟩^⊥ in NS(C×C)_ℝ, because f₁+f₂ is ample. So the integer matrix **M_N = [q^{min(i,j)} s_{|i−j|}]_{0≤i,j<N} is PSD for every N.** Its 2×2 case is det[[2g, a],[a, 2gq]] ≥ 0 ⇔ |N₁ − q − 1| ≤ 2g√q. Since M_N = D T_N D with D = diag(q^{i/2}) and T_N Toeplitz with entries Σ_k (α_k/√q)^{i−j}, PSD for **all** N ⇔ the α_k/√q are on the unit circle (Carathéodory–Toeplitz) ⇔ RH. [COMPUTED S5a–c]

**Layer 1.3. Deligne 1974 is a different mechanism (correction to the brief, T4).** [CLASSICAL, N0] Deligne's proof for general varieties does **not** run through Hodge-index positivity on X × X. That route is Grothendieck's *standard conjecture of Hodge type* in characteristic p, which is **still open** in general. Deligne used ℓ-adic étale cohomology plus the Lefschetz trace formula (rationality, Grothendieck), Lefschetz pencils and monodromy (Picard–Lefschetz, Kazhdan–Margulis irreducibility), and **Rankin's squaring / tensor-power trick**: the coefficients of log L(H ⊗ H̄) are ≥ 0, which bounds the poles and gives the weights. So "positivity" enters as *positivity of Dirichlet coefficients of a tensor square*, not as a Hodge index. Bombieri–Stepanov gives an elementary proof for curves.

**Layer 1.4. Why the move fails over ℤ (bedrock).** [CLASSICAL, N0] Every ingredient of 1.2 is missing:
| Ingredient over F_q | Over Spec ℤ | Status |
|---|---|---|
| Base field F_q; C is a curve *over* it | Spec ℤ is terminal in schemes; there's no "F₁" to sit over | Open (Tits, Manin, Soulé, Deitmar, Borger λ-rings, Connes–Consani: candidate F₁ geometries, none gives the surface) |
| Surface C ×_{F_q} C with diagonal Δ ≠ whole space | Spec ℤ ×_ℤ Spec ℤ = Spec ℤ: diagonal = everything, no intersection form | **The missing surface: the bedrock obstruction** |
| Global Frobenius endomorphism F, fixed points = F_q-points | Frob_p exists only mod p, or as a Galois conjugacy class. No single global endomorphism; the candidate is a *flow* (ℝ₊^× scaling action on the adèle class space, Connes 1999) | Open |
| H¹ finite-dimensional (dim 2g) | ζ has infinitely many zeros ⇒ "H¹(Spec ℤ)" must be infinite-dimensional (Deninger's foliated-space program; Connes' spectral realization) | Open |
| Compactness (C proper) | Need the archimedean place: Arakelov's Spec ℤ̄. Arakelov intersection theory *does* exist on arithmetic **surfaces** X → Spec ℤ, with a Hodge index theorem (Faltings, Hriljac), but not on "Spec ℤ × Spec ℤ" | Partial |

**Bedrock 1:** *The Weil mechanism needs a two-dimensional object (C × C) with an intersection form that is negative semidefinite off a hyperbolic plane, on which the arithmetic Frobenius acts by correspondences. For Spec ℤ no such object is known. Every proposed substitute (F₁, Arakelov, Deninger, Connes–Consani) is open at exactly this step.* (Passes T1–T4.)

**Layer 1.5. Does "moving to varieties/motives" help?** [CLASSICAL, N1 framing] Over F_q, yes: Lefschetz pencils reduce dimension, and the tensor-power trick needs all H^k(X^n). Over ℚ, moving to higher motives **does not** make ζ's RH easier, since every motive sits over the same base-less Spec ℤ. What motives *do* buy is **tensor operations** (⊗, Sym^n, M ⊗ M^∨). Their automorphy gives (a) Rankin–Selberg positivity (L(s, π×π̃) has a pole at s = 1 and nonnegative log-coefficients) and (b) Langlands' observation that automorphy of all Sym^n π implies Ramanujan–Petersson, i.e. *local* RH at each p. That's the exact ℚ-analogue of Deligne's tensor-power trick, but it reaches only the **local** statement, not global GRH. So the honest answer is "motives help unify and localize, not globalize".

**Layer 1.6. Seam with the PI's `definition` repo.** [REPO, N1] `ROOT_ISOLATION.md` traces the claimed RH/GRH/ERH proofs in `lsernau/abc-lean@6b1a33c` to a single declaration, `ExplicitFormula.exists_castelnuovoSeveri` (`src/New/Zeta/CastelnuovoSeveri.lean:111,122`). `PEELING_AND_FRONTIERS.md` Stage 4 names our Bedrock 1 verbatim as "Obstruction C (no self-product over Spec ℤ … D·D ≤ 2d₁d₂ on C×C)". It describes the claimed dissolution: "digits at (τ, pμ) and (Frob_𝔭 τ, μ) are orthogonal in characteristic 0 yet coincide modulo 𝔭, producing local intersection gains that force Castelnuovo–Severi D·D ≤ 2d₁d₂ for primes", with output `primeSide ≤ T.degreeProduct h + C·T.errorTerm h`. **Read honestly:** if the trace is accurate, the claimed proof attacks precisely Bedrock 1, through a substitute intersection form. I haven't read the upstream source or the papers, and the claim is unrefereed [CLAIM-2026]. The structural match itself (claimed proof's top hinge = Weil's C×C positivity) is a solid N1 observation that comes straight from the repo docs.

### Peel 2: why GRH and reciprocity form one problem

**Layer 2.1. Without automorphy there's no critical line to speak of.** [CLASSICAL, N0] For a motive M of weight k, the Euler product L(M,s) = ∏_p det(1 − Frob_p p^{−s} | M_ℓ^{I_p})^{−1} converges for Re s > k/2 + 1 (by Deligne's weights). Continuation to ℂ, the functional equation (which *defines* the symmetry line), finite order and the Hadamard product, and the explicit formula are all known **only through** automorphy, or meromorphically through *potential* automorphy plus Brauer induction (Taylor and coauthors). GRH is a statement about Λ on all of ℂ, so it isn't even well-posed until reciprocity (or a substitute) is known. That's Baez's own justification [POST], and it passes the sieve.

**Layer 2.2. The exact duality.** [CLASSICAL, N0]
```
Galois/motivic side                         Automorphic/spectral side
ρ_M : Gal(Q̄/Q) → GL_n(Q̄_ℓ)                  π = ⊗'_v π_v ⊂ L²_cusp(GL_n(Q)\GL_n(A), ω)
conj. class of ρ(Frob_p), p unramified  ↔   Satake parameter of π_p (Hecke eigenvalues)
eigenvalues α_{p,i},  |α_{p,i}| = p^{k/2}   ↔   p^{k/2}·{β_{p,i}},  |β_{p,i}| = 1  (tempered)
   (Deligne: theorem)                            (Ramanujan–Petersson: conjecture in general)
Hodge–Tate / Hodge numbers h^{p,q}         ↔   infinitesimal character of π_∞ (algebraicity)
L(M,s) = ∏ det(1−α p^{−s})^{−1}            =   L(s − k/2, π) = ∏ det(1−β p^{−s})^{−1}
```
**The direction of transfer matters.** Reciprocity carries Deligne's *local* RH from the motive to the temperedness of π_p, and carries the automorphic side's *global analytic* structure (continuation, functional equation, Rankin–Selberg) back to L(M,s). Neither side alone has both. The problem is packaged as one because each half supplies what the other lacks.

**Layer 2.3. Where the bottleneck sits today (as of my training data; 2026 claims excluded).** [CLASSICAL, N0]
| Known reciprocity | Mechanism |
|---|---|
| GL₁ (all abelian/Dirichlet/Hecke) | Class field theory |
| Elliptic curves / ℚ | Wiles, Taylor–Wiles, BCDT 2001 |
| Odd 2-dim Artin reps / ℚ | Serre's conjecture (Khare–Wintenberger 2009) |
| Sym^n of holomorphic newforms, all n | Newton–Thorne (Publ. IHÉS 2021), the link Baez cites |
| Potential automorphy, Sato–Tate | BLGHT 2011; potential modularity of abelian surfaces over totally real fields (Boxer–Calegari–Gee–Pilloni) |
| Elliptic curves over real quadratic / many imaginary quadratic fields | Freitas–Le Hung–Siksek 2015; Caraiani–Newton |

The **bottleneck** is at three precise places:
1. **Non-regular Hodge–Tate weights.** Taylor–Wiles–Kisin patching needs distinct Hodge–Tate weights and a cohomological realization ("ℓ₀ = 0"). Any motive with some h^{p,q} ≥ 2 is irregular. That covers H¹ of abelian surfaces (weights {0,0,1,1}; BCGP needed coherent cohomology and higher Hida theory), H² of K3 surfaces (h^{1,1} = 20), and even 2-dim Artin reps (all weights 0). **Most motives are irregular.**
2. **Residual automorphy beyond GL₂.** Patching starts from a known automorphic residual representation. Serre's conjecture supplies this only for GL₂/ℚ. No analogue exists for GL_n, n ≥ 3, beyond potential and induction tricks.
3. **Functoriality not of endoscopic type.** Arthur's trace formula is stabilized (Ngô's fundamental lemma 2010, Arthur 2013, Mœglin–Waldspurger), which settles endoscopic transfer. General Sym^n for non-holomorphic π, and tensor products GL_m × GL_n beyond Ramakrishnan, Kim–Shahidi and Kim, need "beyond endoscopy" (Langlands 2004; Altuğ's GL₂ steps), which remains programmatic. Ramanujan for Maass forms is open (best bound θ ≤ 7/64, Kim–Sarnak).

**Bedrock 2:** *GRH for motivic L-functions is ill-posed without analytic continuation and a functional equation. Those are available only through automorphy. Automorphy (reciprocity) is blocked at non-regular weights, at residual automorphy beyond GL₂, and at non-endoscopic functoriality. These are precisely stated open obstructions, not vocabulary.*

**Layer 2.4. Where the 2026 claims sit on Baez's ladder.** [POST + REPO + CLAIM-2026, N1]
| Claim | Rung k | Reciprocity input | Covers |
|---|---|---|---|
| Nov: RH + Dirichlet GRH | 0 | GL₁ (class field theory) | Abelian Artin motives |
| Dec 11: ERH for Dedekind ζ_K | 0 | Abelian ⊕ Artin via ζ_K = ∏ L(ρ)^{dim ρ} | Permutation Artin motives |
| [REPO] abc-lean `Theorems.Artin`: "Artin holomorphy + Artin RH" | 0 | **Holomorphy** (weaker than automorphy / strong Artin) | All Artin motives, if correct |
| Dec 19: elliptic curves / ℚ + Sym^n | n (weight n) | Known (BCDT + Newton–Thorne) | First k ≥ 1 family |
| Open core | k ≥ 1, irregular | **Unknown** | Abelian varieties of dim ≥ 2 over ℚ, K3s, higher genus curves, Maass forms (non-motivic GRH) |

So every claimed result sits where reciprocity is already known (or replaced by holomorphy at k = 0). The genuinely post-millennium half, reciprocity itself, isn't addressed by any of them.

### Peel 3: why the critical line is a positivity / unitarity condition

**Layer 3.1. Symmetry alone gives only pairing.** [CLASSICAL, N0] Λ(s,π) = ε(π)Λ(1−s,π̃) and Λ(s̄,π) = conj Λ(s,π̃) together make the zero set invariant under s ↦ 1 − s̄, reflection in Re s = ½. RH says the zeros lie in the **fixed set** of this anti-holomorphic involution. A symmetry never forces points into its fixed set, so something else must.

**Layer 3.2. The something else is Weil positivity.** [CLASSICAL, N0] Explicit formula (ζ case, g even and smooth with compact support, h(r) = ∫g(u)e^{iru}du):
```
Σ_γ h(γ) = h(i/2) + h(−i/2) − g(0)·log π + (1/2π)∫ h(r)·Re ψ(1/4 + ir/2) dr − 2 Σ_{n≥1} Λ(n) n^{−1/2} g(log n),
```
summed over zeros ρ = ½ + iγ. Take g = φ * φ̃ with φ̃(x) = conj φ(−x), so h = |φ̂|² on ℝ. If every γ is real, the left side is Σ|φ̂(γ)|² ≥ 0. **Weil (1952):** RH ⇔ the quadratic functional W(φ*φ̃) ≥ 0 for all such φ. A non-real γ lets you build φ making it negative. So "zeros on the line" ⇔ "the explicit-formula distribution is a positive-definite functional" ⇔ "the explicit formula is the trace formula of a *unitary* representation". The ½ is the exponent that makes the prime-side weights n^{−1/2} unitary (L² normalization of the ℝ₊^× action).

**Layer 3.3. Each program is an attempt to manufacture that positivity.** [CLASSICAL, N0]
| Program | Positive object proposed | Where it stalls |
|---|---|---|
| Hilbert–Pólya | Self-adjoint H with spectrum {γ} | No construction. Berry–Keating xp is suggestive only. Montgomery–Odlyzko GUE statistics are evidence, not proof |
| Weil / Bombieri / Li | Positivity of W on the cone {φ*φ̃}; Li coefficients λ_n ≥ 0 | Equivalent to RH, so no leverage without new structure |
| Connes (1999) + Connes–Consani | W as a trace on the adèle class space; local archimedean positivity proved for test functions with small support (≈ [2^{−1/2}, 2^{1/2}]) | Global positivity = missing surface/H¹ of Peel 1. Semilocal-to-global passage open |
| F₁ / Borger / arithmetic and scaling site | Geometry over F₁ to rebuild C×C | Surface + Hodge index not produced |
| de Branges spaces | Hilbert spaces of entire functions | Conrey–Li (2000): the required positivity **fails** for ζ |
| Ramanujan–Petersson (local) | Temperedness \|β_{p,i}\| = 1 | Local only. Known for cohomological π via Deligne. Open for Maass. Doesn't imply GRH |
| de Bruijn–Newman | Heat flow H_t; RH ⇔ Λ_dBN = 0 | Rodgers–Tao (2018) showed Λ_dBN ≥ 0 and Polymath 15 showed Λ_dBN ≤ 0.2, so **RH is a knife-edge**: if true, it is only just true |
| Zero-density / proportion | Analytic upper bounds | > 2/5 of zeros on the line (Conrey 1989), ≈ 41.7% (Pratt–Robles–Zaharescu–Zeindler 2019); Guth–Maynard (2024) improved large-value estimates |

**Bedrock 3:** *The critical line is the locus where the explicit-formula functional is positive definite, i.e. where the prime sum is the trace of a unitary flow. Over F_q that positivity is a Hodge-index inequality on C×C [COMPUTED as the Gram matrix in S5]. Over ℚ no construction of the positive form is known that doesn't presuppose RH. That's the same obstruction as Bedrock 1, seen from the spectral side.*

**Layer 3.4. Function-field mirror as exact bare operators.** [N1 packaging] Over F_q the idele class group maps onto ℤ (the degree), and the Weil functional lives on test functions on ℤ. Over ℚ it maps onto ℝ₊^× (the norm), and the Weil functional lives on test functions on ℝ₊^×. Our S5 matrix M_N is **literally the Weil functional restricted to test functions supported on {0,…,N−1} ⊂ ℤ**: cᵀM_N c = −(Σc_iΓ'_i)² ≥ 0. So the "bare operator" in both settings is a Toeplitz-type positive form on the group of the arithmetic flow (ℤ versus ℝ₊^×), with the only difference being whether a geometric Hodge index exists to certify it.

### Peel 4: future-back inversion (standing in 2070, after GRH + reciprocity)

These are hypotheses about framing, not claims. The ones marked ↺ are inversions of a current default.
1. ↺ **"An L-function is an Euler product decorated with Γ-factors."** The archimedean place is treated as a correction. Looking back, the completed Λ (all places equal) is primary, and the finite-places-only object is the derived one. Every working proof of positivity (Connes–Consani archimedean step, Arakelov Hodge index) already treats ∞ as an equal place.
2. ↺ **"RH is about zeros."** Deligne's proof shows the theorem is **purity of weights** (a structural statement about cohomology), with zero locations a corollary. In 2070 terms: "GRH = purity of H¹(Spec ℤ̄, motive)", stated without mentioning zeros.
3. ↺ **"Reciprocity is a bijection of objects."** Geometric Langlands now has categorical equivalences (Fargues–Scholze 2021 for local Langlands; the proof of the unramified de Rham geometric Langlands conjecture by Gaitsgory, Raskin and collaborators, 2024; "automorphic functions as the trace of Frobenius", Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky). Seen from 2070, arithmetic reciprocity is a *trace* of a categorical equivalence, and "L(M,s) = L(s−k/2, π)" is a shadow of it.
4. ↺ **"Motives come first, automorphic forms realize them."** The definition of motives still hangs on the standard conjectures. A plausible inversion: motives of algebraic type are *defined* as (or proved equivalent to) algebraic cuspidal automorphic data, which reverses the 2026 dependency (cf. A1–A2).
5. **"GRH is geometric."** Maass forms and non-algebraic π aren't motivic, yet GRH is expected for them. So the positivity must be **spectral on GL_n(ℚ)\GL_n(𝔸)**, not geometric. Weil's C×C is a special shadow of that, not the general mechanism.
6. **"One prime at a time."** Local-global arguments treat primes discretely. The F_q case has a single Frobenius generating ℤ. The ℚ analogue is a *continuous* flow (ℝ₊^×). From 2070 the discrete-prime viewpoint looks like sampling a flow.
7. **"A proof is a paper; Lean is a check."** Baez's rule (Lean-only proofs don't count) is a 2026 norm. The likely 2070 norm is formal certificate plus human-readable mechanism, both required. This is meta-mathematical; noted only because the post raises it.

---

## 3. Bare-operator convergence audit with our pure-math program (Law 5: no vocabulary smuggling)

| Our component | Exact operator on our side | Exact operator in PMP1 | Shared operator? | Verdict |
|---|---|---|---|---|
| `definition` (abc-lean trace) [REPO] | `ExplicitFormula.exists_castelnuovoSeveri` ⇒ `primeSide ≤ degreeProduct + C·errorTerm`; functional-equation reflection (`Zeta/RiemannHypothesis/Main.lean`); `Artin/Positivity.lean` positive-definite class functions W: G → ℂ | Weil's Castelnuovo–Severi D·D ≤ 2d₁d₂ ⇔ PSD of M_N (§2 Peel 1); Weil positivity on {φ*φ̃}; Artin conjecture (Baez consequence iv) | **Yes, same named inequality, same reflection step, same positive-definite-class-function device** (Weil's/Artin's positivity on G-class functions is classical) | **N1** (structural identity read from docs; the mechanism's correctness isn't assessed) |
| `definition` coverage [REPO] | Theorems listed: RH, Dirichlet GRH, ERH, Artin holomorphy + Artin RH | Baez GRH for all cuspidal π of GL_n plus reciprocity | Only the **k = 0 slice** of PMP1 | **N1** (precise scoping: the repo's claimed theorems, even if correct, are a strict sub-case; no reciprocity content) |
| `definition` `PI_BASE_JOIN_REPORT.md` [REPO] | States the zeta route works "without evaluating ζ_K(½+it) on the critical line" and "no exact operator bridges `AdelicModel` … to critical-line phases" | Peel 3: positivity, not on-line evaluation, is the right lever | Consistent: a positivity-type route is exactly what Peel 3 predicts a proof must be | N0/N1 |
| `math0` quotient-LP / Cohn–Elkies (not inspected; brief's description only) | LP: f ≤ 0 outside radius r, f̂ ≥ 0, Poisson summation | Weil explicit formula = Poisson-type summation; positivity on {φ*φ̃}; Beurling–Selberg / Fourier-optimization bounds for zeros (Carneiro–Milinovich–Soundararajan and others) | **Plausibly yes** (same dual-certificate shape: positive-definite test function + sign condition + summation formula), but known in the literature | **N0** until math0's actual operators are checked against the explicit formula |
| `continuum` Pisot/Salem/golden-ratio (not inspected) | Algebraic integers with conjugates on/off the unit circle; equidistribution | Weil q-numbers: all conjugates of α/√q on the unit circle (RH); Sato–Tate equidistribution of θ_p [COMPUTED S6 numerically] | Partial: "all conjugates on the circle" vs Salem's "all but two" is real but shallow. Kronecker doesn't apply since α/√q isn't an algebraic integer | **N0** (vocabulary-level beyond that one exact match). No N1 without a concrete operator |

**Honest summary.** The only exact, non-vocabulary convergence is between Peel 1/3's Castelnuovo–Severi positivity and the `definition` repo's traced hinge `CastelnuovoSeveri`. The finite S5 Gram certificate is the function-field instance of that hinge, which makes it the natural **calibration target**: any number-field "Castelnuovo–Severi for primes" interface should specialize to it.

---

## 4. Synthesis: how PMP1, PMP2 (BSD) and PMP3 (Hodge) divide the L-function's special locus [CLASSICAL, N0 content / N1 framing]
For a weight-k motive with critical strip k/2 < … and center c = (k+1)/2:
- **PMP1 (GRH):** *where* the zeros are, namely all on Re s = c.
- **PMP2 (BSD / Beilinson–Bloch–Kato):** the *order of vanishing at the center* s = c. For k = 1 (abelian varieties) c = 1, which is BSD. In general it gives the rank of homologically trivial cycles in H^{2j−1} with c = j.
- **PMP3 (Hodge / Tate):** the *poles at the edge* s = j + 1 of H^{2j}, whose order is the rank of algebraic cycles (Tate conjecture, the ℓ-adic sibling of Hodge).

This is the precise sense of Baez's "tightly interconnected": the three problems are three statements about the same Λ(M,s), at the line, the center and the edge.

---

## 5. Exact finite shadows: computed now, and Lean 4 strikes next

### 5.1 Verified now (`sanity_pmp1.py`, 18/18 PASS, exact ℤ/ℚ except S6)
| ID | Statement | Range | Shadow of |
|---|---|---|---|
| S1 | Baez's circle: \|X(F_{p^n})\| = p^n − χ₋₄(p)^n, **including p = 2**, hence ζ_circle(s) = ζ(s−1)/L(s,χ₋₄) exactly | n=1: p<300; n=2: p≤13; n=3: p≤7 (brute force in F_{p^n}) | Motivic decomposition + caveat A5 (poles on Re = ½) |
| S2 | #roots(x² − d mod p) depends only on p mod \|disc\|, for d ∈ {−1, −3, 5, −7, 2, 13, −5} | p < 20000 | GL₁ reciprocity (quadratic reciprocity = Artin reciprocity for ℚ(√d)) |
| S3 | a_p(11a3: y²+y=x³−x²) = [q^p] η(z)²η(11z)²; a_p(32a: y²=x³−x) = [q^p] η(4z)²η(8z)² | p < 1000 | GL₂ reciprocity (modularity) |
| S4 | a_p² ≤ 4p; brute-force N₂, N₃ over F_{p²}, F_{p³} match Z(T) = (1−aT+pT²)/((1−T)(1−pT)) | p<1000; p ∈ {2,3,5,7,13} | Weil conjectures: RH + rationality |
| S5a | M_N = [p^{min(i,j)} s_{\|i−j\|}] PSD with **rank exactly 2g = 2**, N ≤ 8 | 11a3, p < 200 | Castelnuovo–Severi positivity ⇔ RH |
| S5b | \|a\| = ⌊2√p⌋+1 makes the 2×2 Gram indefinite (quadratic-form witness v = (a, −2) gives 2(4p − a²) < 0) | p ∈ {5, 7, 101} | Sharpness: the certificate *is* the Hasse bound |
| S5c | Genus 2, y² = x⁵+x+3: L(T) from N₁, N₂; M_N PSD for N ≤ 10, rank ≤ 4. **Rank = number of distinct Frobenius eigenvalues**, e.g. p=5: L = (1+5T²)², rank 2 | 11 good odd primes ≤ 43 | Same, for g = 2 |
| S6 | Sato–Tate moments of a_p/√p (11a3, p<6000): 0.977, 1.924, 4.753 vs Catalan 1, 2, 5 | numerical only | Equidistribution (consequence of Sym^n automorphy) |

*Derivation of the S5 Gram identity (for audit):* (Γ_i − f₁ − q^i f₂)·(Γ_j − f₁ − q^j f₂) = q^i N_{j−i} − q^i − q^j − q^j + q^j − q^i + q^i = −q^i(q^{j−i} + 1 − N_{j−i}) = −q^{min} s_{j−i}. The diagonal case gives −q^i·2g from Γ_i² = q^i(2−2g).

### 5.2 Top Lean 4 strikes (Lean 4.36 core `Init`, `Int`/`Rat` as already used in `definition/lean`; axiom audit limited to `propext`, `Classical.choice`, `Quot.sound`, hence **no `native_decide`**)

**Strike L1: `WeilGram.lean`, the Castelnuovo–Severi certificate (highest value; calibrates the `definition` seam).**
- (a) General lemma, all a, p : Int: `0 < p → 4*p < a*a → ∃ v : Int × Int, 2*v.1*v.1 + 2*a*v.1*v.2 + 2*p*v.2*v.2 < 0`, with witness v = (a, −2) and value 2(4p − a²). Needs a ring normalizer: try core `grind` (verify its commutative-ring mode on 4.36), else manual `Int.mul_*` rewriting.
- (b) Converse on the cone: `a*a ≤ 4*p → ∀ x y, 0 ≤ 2x² + 2axy + 2py²` (complete the square scaled by 2: 2·(2x²+2axy+2py²) = (2x + a y)² + (4p − a²) y²).
- (c) Concrete: a_p(11a3) computed by a `Nat`-fold over `Fin p` for p < 200, plus `decide` on `a*a ≤ 4*p` and on an explicit `Rat` LDLᵀ certificate M₃ = L D Lᵀ with D ≥ 0 and det M₃ = 0 (rank 2 = 2g).
- *Kill/learn gate:* state the function-field specialization of the repo's `primeSide ≤ degreeProduct + C·errorTerm` interface and check whether it reduces to (a)+(b). If it can't be specialized, record that as an obstruction to the analogy (N1 either way).

**Strike L2: `CircleZeta.lean`, Baez's own example as reciprocity.**
- `∀ p < 500, p prime → (#{(x,y) : Fin p × Fin p | x²+y² ≡ 1}) = p − χ₋₄(p)` by `decide` (or `decide +kernel` if elaboration is too slow), and the p = 2 Euler factor separately.
- Companion periodicity table for D ∈ {3, 4, 5, 7, 8}: (#roots of x² − d mod p) is constant on residue classes mod D for p < 2000. A general proof for all p needs Mathlib (`ZMod.exists_sq_eq_neg_one_iff`, quadratic reciprocity) and should go outside the `Init`-only core.
- Payoff: an exact, formal instance of caveat A5 (non-proper ⇒ weight ≠ degree) together with GL₁ reciprocity.

**Strike L3: `ModularityShadow.lean`, a finite GL₂ reciprocity certificate.**
- Truncated q-series multiplication in `Int` for q∏(1−q^n)²(1−q^{11n})² up to q^{200}, and a point-count fold for 11a3, with `decide` on equality at all primes p < 200, p ≠ 11, plus Hasse a_p² ≤ 4p.
- Optional: genus-2 L(T) from N₁, N₂ with a `Rat` LDLᵀ certificate of M₆ (rank 4), extending L1 to g = 2.
- Cost risk: kernel reduction of length-200 polynomial products. Budget `decide +kernel` and lower the bound if needed. Don't switch to `native_decide`, since that adds the `Lean.ofReduceBool` axiom.

### 5.3 What none of these strikes can do (anti-overclaim)
All of §5 is **N0 mathematics** (Weil 1948, Hecke/Eichler–Shimura/Wiles, Gauss) packaged as **N1 finite certificates**. They test the *function-field and reciprocity shadows* of PMP1. They give no evidence for GRH over ℚ, for reciprocity in irregular weight, or for the correctness of the 2026 claims.

---

## Appendix: open items I couldn't close
- The Reddit objection to Baez's reciprocity statement wasn't fetched. §1.3 A1–A3 gives my own audit: normalization is fine, and semisimplicity plus the irreducible ⇒ cuspidal step are the contestable points.
- None of the 2026 artefacts (Alpöge remark, arXiv 2612.09198, the two OpenAI preprints, the Rubinstein guide) was fetched. Everything about them comes from the post or the repo.
- The upstream `lsernau/abc-lean` source wasn't inspected. The L1 kill gate requires reading `src/New/Zeta/CastelnuovoSeveri.lean:25-173` to state the exact interface.
- The `math0` and `continuum` content wasn't inspected (scope was limited to `definition/`). Their verdicts in §3 are conditional.
