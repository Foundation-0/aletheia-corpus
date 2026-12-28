# SOP-27 Recursive Why-Peel and T1–T4 False-Bedrock Sieve — Delta3Lifting (Δ = 3 mod-p² lifting)

Auditor-owned document. Scope: `deliverable/` of the Δ = 3 unrestricted mod-p² tensor
lifting classification (`L₃(p) = σ₃ ∪ (Tan + σ₁) ∪ C₁ ∪ C₂ ∪ C₃`) plus the Strassen
adjugate-commutator obstruction. All claims below were re-derived or re-verified during
this audit (7-gate run); Lean theorem names refer to the audited library.

---

## T1 — Bedrock claim: "σ₃ ∪ (Tan + σ₁) already exhausts the Δ = 3 locus" (Branch C adds nothing)

**Verdict: FALSE — sieved.**

**Peel (why ALG escapes σ₃ ∪ (Tan + σ₁) yet lands cleanly in C₃):**

1. *What σ₃ ∪ (Tan + σ₁) is.* Branches A and B of a Δ = 3 lift (some term ≡ 0 mod p)
   reduce to the Δ = 2 theorem plus one extra rank-one term, giving exactly σ₃
   (all three terms divisible by p) and Tan + σ₁ (exactly one term divisible by p).
   This is `branchAB` + `delta2_mod_p2_iff_secant_or_tangent`. So σ₃ ∪ (Tan + σ₁) is
   precisely the "rank ≤ 3 plus one tangent direction" closure — the naive guess for
   the whole locus.
2. *Why the naive guess fails.* Take ALG = e₀₀₀ + e₁₀₁ + e₀₁₁ + e₂₀₂ + e₀₂₂, the
   structure tensor of the algebra F[x,y]/(x,y)² (basis 1, x, y; all products of
   degree ≥ 2 vanish). Its mode-1 slices are I, E₀₁, E₀₂. Any decomposition from
   σ₃ writes the slices as combinations of three rank-≤1 matrices P, Q, R; any
   decomposition from Tan + σ₁ gives P, R of rank ≤ 1 and Q of rank ≤ 2. Multiplying
   the 3×3 coefficient matrix by its adjugate forces c₀₀² ≡ c₂₀² ≡ c₁₀³ ≡ 0 (mod p),
   hence det ≡ 0, hence every adjugate entry ≡ 0, and then the slice minor
   I₀₀·(E₀₁)₀₁ − I₀₁·(E₀₁)₀₀ = 1 would vanish mod p — impossible for every prime p.
   This is `ALG_not_three_slices` → `ALG_not_sigma3`, `ALG_not_tanP1`,
   `branchC_genuinely_new` (Lean, all primes p), re-verified independently in this
   audit by exhaustive F₂ search (auditor script: ALG ∉ σ₃, ALG ∉ Tan + σ₁).
3. *Why it nevertheless lands in C₃.* With u = v = e₀, z = e₀, a₁ = b₁ = e₁, w₁ = e₁,
   a₂ = b₂ = e₂, w₂ = e₂:
   u⊗v⊗z + (a₁⊗v + u⊗b₁)⊗w₁ + (a₂⊗v + u⊗b₂)⊗w₂ = e₀₀₀ + e₁₀₁ + e₀₁₁ + e₂₀₂ + e₀₂₂ = ALG
   exactly (`ALG_cfam3`, `ALG_reach3`). The auditor independently confirmed reachability
   with a concrete integer Δ = 3 lift, exact mod 4 (p = 2) and mod 9 (p = 3):
   x₁ = (e₀+p·e₁)⊗(e₀+p·e₁)⊗e₁, x₂ = (e₀+p·e₂)⊗(e₀+p·e₂)⊗e₂,
   x₃ = e₀⊗e₀⊗(p·e₀−e₁−e₂), with Σx_s ≡ p·ALG (mod p²) and no term p-divisible
   (genuine Branch C).
4. *The rank-vs-degeneration gap (the real content of the peel).* ALG has tensor rank
   5 (Alder–Strassen: rank of the multiplication tensor of a 3-dimensional algebra is
   ≥ 2·3−1 = 5) but degree-1 border rank 3: it lies on a tangent fiber of a collinear
   cancelling triple. σ₃ ∩ (rank-5 tensors) = ∅, so no rank-based bedrock can capture
   Branch C; the C families are degeneration (border-rank) phenomena, not rank
   phenomena. Degree-1 border rank 3 vs tensor rank 5 is the exact quantitative
   statement of "genuinely new."

**Residue after the peel:** Branch C is real, nonempty for every prime p, and invisible
to any rank-only invariant. Census confirmation (deliverable Python, reproduced in this
audit): |C ∖ (σ₃ ∪ B)| = 7,056 at 2×3×3 over F₂ and 296,352 at 3×3×3 over F₂.

---

## T2 — Bedrock claim: "flattening ranks μ capture the Δ = 3 obstruction" (μ = (3,3,3) ⇒ reachable)

**Verdict: FALSE — sieved.**

**Peel (why K annihilates all five families yet catches STR):**

1. *The invariant.* For a 3×3×3 tensor with mode-3 slices T₀, T₁, T₂, Strassen's
   commutator written with the adjugate (so it is a polynomial, valid mod p and over
   ℤ): K(E) = T₁·adj(T₀)·T₂ − T₂·adj(T₀)·T₁.
2. *Why it annihilates all five families.* Each family factors the slices as
   Tₖ = A·Nₖ·B with N₁·adj(N₀)·N₂ = N₂·adj(N₀)·N₁ (Nₖ diagonal for σ₃; a commuting
   block family for Tan + σ₁; symmetric L-shaped for C₁, C₂, C₃). Then
   adj(XY) = adj(Y)·adj(X) and X·adj(X) = det(X)·I collapse K to 0
   (`strassenK_factor`, `strassenK_sigma3/tanP1/cfam1/cfam2/cfam3`,
   `strassenK_L3`, `delta3_obstruction_sound`). K is a polynomial map, so it respects
   congruence mod p (`strassenK_cong`): K ≡ 0 on the whole reachable locus, every prime.
3. *Why it catches STR.* STR has slices I, E₀₁, E₁₀. adj(I) = I, so
   K(STR) = E₀₁·E₁₀ − E₁₀·E₀₁ = E₀₀ − E₁₁ ≠ 0 mod every p (`strassenK_STR`, proved by
   `rfl`). Yet each of STR's three flattenings contains a 3×3 minor equal to 1
   (`STR_flattening_minors`), so μ(STR) = (3,3,3) over every F_p — every flattening-rank
   invariant is maxed out and still STR ∉ L₃(p) (`STR_not_reach3`,
   `STR_not_reach3_mod4`, `STR_not_reach3_mod9`). Hence Δ(STR) ≥ 4 for all p,
   including mod 4 and mod 9. Auditor independently recomputed μ = (3,3,3) and
   K = E₀₀ − E₁₁ over F₂ and F₃ (nonzero in both).
4. *Why flattening bedrock fails.* μ only sees linear projections of the tensor; the
   obstruction lives in the noncommutativity of the slice algebra, which is invisible
   to all three flattenings simultaneously. Rank/flattening bedrock is therefore
   insufficient in both directions: ALG (rank 5, reachable) and STR (μ = (3,3,3),
   unreachable) are the two counterexamples.

**Residue after the peel:** flattening rank is necessary-looking but not sufficient;
the slice-commutator is the first invariant that separates STR from L₃(p).

---

## T3 — Bedrock claim: "Strassen's commutator K is a complete invariant of L₃" (K ≠ 0 ⟺ excluded)

**Verdict: FALSE as a completeness claim — sieved; TRUE only as a soundness claim.**

**Peel (why K misses the 57,456 small-field exclusions):**

1. *Soundness holds.* K ≡ 0 (mod p) on all of Reach3 — proved in Lean for every prime
   (`delta3_obstruction_sound`) and re-verified by the auditor's kernel replay and
   independent Python (STR excluded from σ₃, B, C₁, C₂, C₃ over F₂ and F₃).
2. *Completeness fails at small sizes.* Over F₂ the first size with excluded tensors is
   2×3×3: 57,456 of 262,144 tensors are unreachable, and all of them have
   μ ≤ (2,3,3) — some mode has only two slices. With fewer than three slices in a mode
   the 3-slice commutator K is degenerate/undefined, so K cannot see these exclusions.
   They fail for rank reasons specific to the small field F₂ (over F₂ the rank-≤3 locus
   is proportionally much smaller inside the ambient space), not for
   slice-commutator reasons. Reproduced in this audit: census p=2 2×3×3 excluded =
   57,456, first excluded tensor has flattening ranks (2,3,3).
3. *Even at 3×3×3 over F₂ K is incomplete.* Of the 128,319,744 excluded tensors,
   127,113,168 have μ exactly (3,3,3) — full flattening rank — yet are excluded;
   K catches some of these (STR-type) but the census shows the excluded (3,3,3) class
   is far larger than what a single commutator invariant can account for. K is a
   necessary condition, not a characterization.

**Residue after the peel:** K is sound (K ≡ 0 on L₃) but incomplete; the exact
characterization of L₃ remains the five-family classification, not any single
invariant. The 57,456 (and the 127,113,168) are open territory for sharper invariants
(pencil/Kronecker or slice-rank methods).

---

## T4 — Bedrock claim: "the mod-p² (Witt-vector) locus equals the dual-number border-rank locus at every Δ" (the carry is always absorbed)

**Verdict: NOT FALSE but NOT YET BEDROCK at Δ ≥ 3 — flagged open; bedrock only for Δ ≤ 2.**

**Peel (the exact Witt-carry vs F_p[ε]/(ε²) boundary, Δ = 1, 2, 3 vs Δ ≥ 4):**

1. *The two loci.* Over ℤ/p² = W₂(F_p) (length-2 Witt vectors), a cancelling Δ-tuple
   U = {(u_s,v_s,w_s)} with Σu_s⊗v_s⊗w_s ≡ 0 (mod p) has a fiber that is an affine
   coset κ(U) + T(U), where κ(U) = (1/p)Σũ_s⊗ṽ_s⊗w̃_s mod p is the Witt arithmetic
   carry and T(U) = {Σ(a'_s⊗v_s⊗w_s + u_s⊗b'_s⊗w_s + u_s⊗v_s⊗c'_s)} is the tangent
   subspace. Over F_p[ε]/(ε²) the fiber is the linear subspace T(U) alone. Equality of
   the two global loci at budget Δ is exactly the statement that every carry class
   [κ(U)] ∈ F_p^{n₁×n₂×n₃}/T(U) vanishes (or is absorbed by another tuple).
2. *Δ = 1, 2: bedrock (equality holds).* Δ = 1: both loci are σ₁. Δ = 2: the audited
   library's base theorem `delta2_mod_p2_iff_secant_or_tangent` gives
   Reach2 ⟺ σ₂ ∪ Tan, which is exactly the degree-1 border-rank-2 locus (cancelling
   pairs are proportional, so T(U) is a full Segre tangent space, and the carry is
   absorbed). So L_Δ(p) = B_Δ^(1)(F_p) for Δ ≤ 2, all primes — proven, not assumed.
3. *Δ = 3: exact locus known, carry-absorption not yet proven in general.* This
   audit's library proves L₃(p) = σ₃ ∪ (Tan+σ₁) ∪ C₁ ∪ C₂ ∪ C₃ exactly, for every
   prime and all dimensions. The rigidity lemma
   (`rank1_sum3_zero_implies_two_modes_collinear`) forces every cancelling triple of
   nonzero rank-ones to be collinear in two modes, and the C families are precisely
   the tangent fibers T(U) of such collinear triples (the auditor verified this
   concretely: for the collinear triple underlying its ALG lift, T(U) equals the C₃
   shape). ALG ∈ C₃ with tensor rank 5 but degree-1 border rank 3 shows the Δ = 3
   mod-p² locus already contains full border-rank-3 degenerations outside σ₃ ∪ (Tan+σ₁).
   What is NOT yet proven is the universal statement [κ(U)] = 0 for every cancelling
   triple (i.e. L₃ = B₃^(1) globally); the five-family theorem characterizes the union
   of the cosets κ(U) + T(U), not each class separately. This is the open frontier
   ( delegated to the next sprint), not a false bedrock — but it must not be assumed.
4. *Δ ≥ 4: the boundary is provably strict on the mod-p² side, and the carry can be
   nonzero entrywise.* STR proves Δ(STR) ≥ 4 for every prime p (T2 above), so
   L₄(p) ⊋ L₃(p) strictly — the mod-p² locus grows at Δ = 4 while every flattening
   invariant stays at 3. Over F₂ the carry at Δ = 4 is entrywise the second elementary
   symmetric function e₂ of the four binary rank-one tensors: at each entry the number
   of ones is 0, 2 or 4, and κ = 1 exactly when exactly two of the four terms are 1
   there — so nonzero carries exist as tensors, and whether some [κ(U)] escapes T(U)
   (fiberwise separation) or the global loci L_Δ and B_Δ^(1) separate at Δ ≥ 4 is the
   exact open question. What this audit establishes as bedrock for the boundary:
   equality at Δ ≤ 2 (proven), exact five-family locus at Δ = 3 (proven), strict
   growth L₄ ⊋ L₃ witnessed by STR for all p (proven), and non-absorption of carries
   at Δ ≥ 4 (open, with an explicit entrywise mechanism over F₂).

**Residue after the peel:** the Witt-carry vs dual-number boundary is proven equal for
Δ ≤ 2, exactly characterized (five families) but not yet proven carry-absorbed at
Δ = 3, and provably strict (L₄ ⊋ L₃, STR) with open carry-separation at Δ ≥ 4.

---

## Sieve summary

| ID | Bedrock claim | Verdict | Sieve witness |
|----|---------------|---------|---------------|
| T1 | σ₃ ∪ (Tan+σ₁) exhausts Δ = 3 | FALSE | ALG ∈ C₃ ∖ (σ₃ ∪ Tan+σ₁), rank 5 vs border rank 3 (`branchC_genuinely_new`; auditor exhaustive F₂ check + concrete mod-4/mod-9 lift) |
| T2 | flattening ranks μ capture the obstruction | FALSE | STR: μ = (3,3,3) yet K = E₀₀−E₁₁ ≠ 0, Δ ≥ 4 all p (`STR_not_reach3_mod4/mod9`) |
| T3 | K is a complete invariant of L₃ | FALSE (sound only) | 57,456 excluded 2×3×3 tensors over F₂ with μ ≤ (2,3,3), invisible to K; 127,113,168 excluded (3,3,3) tensors at 3×3×3 |
| T4 | Witt locus = dual-number locus at every Δ | bedrock only for Δ ≤ 2; OPEN at Δ ≥ 3 | Δ ≤ 2 equality proven (`delta2_mod_p2_iff_secant_or_tangent`); Δ = 3 exact locus proven, universal carry absorption unproven; Δ ≥ 4 strict via STR, carry separation open (e₂ mechanism over F₂) |

No false bedrock survives the sieve; T4 is the single claim that must be carried as
"open" rather than "true" into any downstream work.
