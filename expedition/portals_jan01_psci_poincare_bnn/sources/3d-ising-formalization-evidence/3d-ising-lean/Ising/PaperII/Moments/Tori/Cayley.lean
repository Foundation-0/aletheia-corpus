import Ising.PaperII.Moments.Tori.Definitions

/-!
# Stage ExAH: the weight `y^{3|S| - e(S)}` on a lattice with three generators

The lattice `ℤ³` and the tori `(ℤ/L)³` are abelian groups `G` with three distinguished
generators `u 0, u 1, u 2`; a bond is a pair `(x, d)` standing for `{x, x + u d}`. This file
treats both at once (tex 527-549 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`).

* `exAH_cBonds u S`, the bonds inside `S`; `exAH_cW u S = y^{3|S| - e(S)}`, the weight of the
  set `S` of down spins; `exAH_cAdj u`, adjacency.
* `exAH_cW_mul`: the weight is multiplicative over unions of two sets joined by no bond
  ("setting the other activities to zero factorizes the polynomial over disconnected components
  of the induced adjacency graph").
* `exAH_cW_image`, `exAH_gen_image`, `exAH_genRoot_image`: a map that respects the generators
  and is injective and adjacency-reflecting on a set `B` carries the weights and the (rooted)
  generating polynomials of `B` to those of its image (translations; the reduction `ℤ³ → (ℤ/L)³`
  on a small ball).
* `exAH_reach_cayley`: a vertex reached in at most `j` steps from the image of `o ∈ ℤ³` is the
  image of a point of the graph-distance ball of radius `j` about `o`.
* `exAH_X_mul_derivative_gen`: `t ∂_t Σ_{S ⊆ V} ω(S) t^{|S|} = Σ_{o ∈ V} Σ_{o ∈ S ⊆ V} ω(S)
  t^{|S|}` ("translation invariance gives the normalized derivative by the single local
  logarithmic derivative").
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The Euler derivative of a generating polynomial -/

/-- `t ∂_t Σ_{S ⊆ V} ω(S) t^{|S|} = Σ_{o ∈ V} Σ_{o ∈ S ⊆ V} ω(S) t^{|S|}`: each set `S` is
counted once for each of its `|S|` elements. -/
theorem exAH_X_mul_derivative_gen {W R : Type*} [DecidableEq W] [CommRing R]
    (ω : Finset W → R) (V : Finset W) :
    X * derivative (exAH_gen ω V) = ∑ o ∈ V, exAH_genRoot ω V o := by
  have h : ∀ S : Finset W, X * derivative (monomial S.card (ω S)) =
      ∑ _o ∈ S, monomial S.card (ω S) := by
    intro S
    rw [derivative_monomial, Finset.sum_const, ← Nat.cast_smul_eq_nsmul R, smul_monomial,
      smul_eq_mul, mul_comm (S.card : R)]
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [h0]
      simp
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hn, Nat.succ_sub_one, X_mul_monomial]
  rw [exAH_gen, derivative_sum, Finset.mul_sum, Finset.sum_congr rfl fun S _ ↦ h S]
  simp only [exAH_genRoot]
  refine Finset.sum_comm' fun S o ↦ ?_
  simp only [Finset.mem_powerset, Finset.mem_filter]
  exact ⟨fun ⟨hS, ho⟩ ↦ ⟨⟨hS, ho⟩, hS ho⟩, fun ⟨h, _⟩ ↦ h⟩

/-- Taking images under a map injective on `B` is injective on the subsets of `B`. -/
theorem exAH_image_injOn_powerset {α β : Type*} [DecidableEq β] (φ : α → β) (B : Finset α)
    (hinj : Set.InjOn φ B) : Set.InjOn (Finset.image φ) (B.powerset : Set (Finset α)) := by
  intro S hS T hT h
  rw [Finset.mem_coe, Finset.mem_powerset] at hS hT
  ext x
  constructor
  · intro hx
    have : φ x ∈ T.image φ := h ▸ Finset.mem_image_of_mem φ hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
    rwa [← hinj (hT hy) (hS hx) hxy]
  · intro hx
    have : φ x ∈ S.image φ := h ▸ Finset.mem_image_of_mem φ hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
    rwa [← hinj (hS hy) (hT hx) hxy]

/-! ### Bonds, adjacency and the weight -/

section Cayley

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The bonds inside `S`: the pairs `(x, d)` with `x ∈ S` and `x + u d ∈ S`. -/
def exAH_cBonds (u : Fin 3 → G) (S : Finset G) : Finset (G × Fin 3) :=
  (S ×ˢ Finset.univ).filter fun b ↦ b.1 + u b.2 ∈ S

/-- Adjacency: `y = x + u d` for some generator `u d`. -/
def exAH_cAdj (u : Fin 3 → G) (x y : G) : Prop := ∃ d, y = x + u d

/-- The weight `y^{3|S| - e(S)}` of the set `S` of down spins, `e(S)` the number of bonds
inside `S`. -/
def exAH_cW (u : Fin 3 → G) (S : Finset G) : ℤ[X] :=
  (X : ℤ[X]) ^ (3 * S.card - (exAH_cBonds u S).card)

/-- A set `S` spans at most `3|S|` bonds. -/
theorem exAH_cBonds_card_le (u : Fin 3 → G) (S : Finset G) :
    (exAH_cBonds u S).card ≤ 3 * S.card := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The empty set has weight one. -/
theorem exAH_cW_empty (u : Fin 3 → G) : exAH_cW u ∅ = 1 := by
  simp [exAH_cW, exAH_cBonds]

/-- The number of bonds is additive over unions of two disjoint sets joined by no bond. -/
theorem exAH_cBonds_card_union (u : Fin 3 → G) {A B : Finset G} (hd : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬exAH_cAdj u a b ∧ ¬exAH_cAdj u b a) :
    (exAH_cBonds u (A ∪ B)).card = (exAH_cBonds u A).card + (exAH_cBonds u B).card := by
  have hU : exAH_cBonds u (A ∪ B) = exAH_cBonds u A ∪ exAH_cBonds u B := by
    ext ⟨x, d⟩
    simp only [exAH_cBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hy | hy⟩
      · exact Or.inl ⟨hx, hy⟩
      · exact absurd ⟨d, rfl⟩ (hsep x hx _ hy).1
      · exact absurd ⟨d, rfl⟩ (hsep _ hy x hx).2
      · exact Or.inr ⟨hx, hy⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨Or.inl hx, Or.inl hy⟩
      · exact ⟨Or.inr hx, Or.inr hy⟩
  have hdis : Disjoint (exAH_cBonds u A) (exAH_cBonds u B) := by
    refine Finset.disjoint_left.2 fun b hA hB ↦ ?_
    simp only [exAH_cBonds, Finset.mem_filter, Finset.mem_product] at hA hB
    exact Finset.disjoint_left.1 hd hA.1.1 hB.1.1
  rw [hU, Finset.card_union_of_disjoint hdis]

/-- **Factorisation over disconnected components.** The weight is multiplicative over unions of
two disjoint sets joined by no bond. -/
theorem exAH_cW_mul (u : Fin 3 → G) (A B : Finset G) (hd : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬exAH_cAdj u a b ∧ ¬exAH_cAdj u b a) :
    exAH_cW u (A ∪ B) = exAH_cW u A * exAH_cW u B := by
  have hA := exAH_cBonds_card_le u A
  have hB := exAH_cBonds_card_le u B
  rw [exAH_cW, exAH_cW, exAH_cW, ← pow_add, exAH_cBonds_card_union u hd hsep,
    Finset.card_union_of_disjoint hd]
  congr 1
  omega

/-! ### Transport along a local isomorphism -/

variable {G' : Type*} [AddCommGroup G'] [DecidableEq G']

/-- A map `φ` that respects the generators, is injective on `S` and reflects adjacency on `S`
preserves the number of bonds inside `S`. -/
theorem exAH_cBonds_card_image (u : Fin 3 → G) (u' : Fin 3 → G') (φ : G → G')
    (hφ : ∀ x d, φ (x + u d) = φ x + u' d) (S : Finset G) (hinj : Set.InjOn φ S)
    (hrefl : ∀ x ∈ S, ∀ y ∈ S, ∀ d, φ y = φ x + u' d → y = x + u d) :
    (exAH_cBonds u' (S.image φ)).card = (exAH_cBonds u S).card := by
  symm
  refine Finset.card_bij (fun b _ ↦ (φ b.1, b.2)) ?_ ?_ ?_
  · rintro ⟨x, d⟩ hb
    simp only [exAH_cBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hb ⊢
    exact ⟨Finset.mem_image_of_mem φ hb.1, by
      rw [← hφ]
      exact Finset.mem_image_of_mem φ hb.2⟩
  · rintro ⟨x, d⟩ hb ⟨x', d'⟩ hb' h
    simp only [exAH_cBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hb hb'
    simp only [Prod.mk.injEq] at h
    rw [hinj hb.1 hb'.1 h.1, h.2]
  · rintro ⟨y, d⟩ hb
    simp only [exAH_cBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, Finset.mem_image] at hb
    obtain ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx⟩⟩ := hb
    have h := hrefl x hx x' hx' d hxx
    refine ⟨(x, d), ?_, rfl⟩
    simp only [exAH_cBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨hx, h ▸ hx'⟩

/-- A local isomorphism preserves the weight. -/
theorem exAH_cW_image (u : Fin 3 → G) (u' : Fin 3 → G') (φ : G → G')
    (hφ : ∀ x d, φ (x + u d) = φ x + u' d) (S : Finset G) (hinj : Set.InjOn φ S)
    (hrefl : ∀ x ∈ S, ∀ y ∈ S, ∀ d, φ y = φ x + u' d → y = x + u d) :
    exAH_cW u' (S.image φ) = exAH_cW u S := by
  rw [exAH_cW, exAH_cW, exAH_cBonds_card_image u u' φ hφ S hinj hrefl,
    Finset.card_image_of_injOn hinj]

/-- A local isomorphism on `B` carries the generating polynomial of `B` to that of its
image. -/
theorem exAH_gen_image (u : Fin 3 → G) (u' : Fin 3 → G') (φ : G → G')
    (hφ : ∀ x d, φ (x + u d) = φ x + u' d) (B : Finset G) (hinj : Set.InjOn φ B)
    (hrefl : ∀ x ∈ B, ∀ y ∈ B, ∀ d, φ y = φ x + u' d → y = x + u d) :
    exAH_gen (exAH_cW u') (B.image φ) = exAH_gen (exAH_cW u) B := by
  rw [exAH_gen, exAH_gen, Finset.powerset_image,
    Finset.sum_image (exAH_image_injOn_powerset φ B hinj)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSB := Finset.mem_powerset.1 hS
  rw [exAH_cW_image u u' φ hφ S (hinj.mono (Finset.coe_subset.2 hSB))
    fun x hx y hy ↦ hrefl x (hSB hx) y (hSB hy),
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 hSB))]

/-- A local isomorphism on `B` carries the rooted generating polynomial of `B` at a root `o ∈ B`
to that of the image at `φ o`. -/
theorem exAH_genRoot_image (u : Fin 3 → G) (u' : Fin 3 → G') (φ : G → G')
    (hφ : ∀ x d, φ (x + u d) = φ x + u' d) (B : Finset G) (hinj : Set.InjOn φ B)
    (hrefl : ∀ x ∈ B, ∀ y ∈ B, ∀ d, φ y = φ x + u' d → y = x + u d) (o : G) (ho : o ∈ B) :
    exAH_genRoot (exAH_cW u') (B.image φ) (φ o) = exAH_genRoot (exAH_cW u) B o := by
  rw [exAH_genRoot, exAH_genRoot, Finset.sum_filter, Finset.sum_filter, Finset.powerset_image,
    Finset.sum_image (exAH_image_injOn_powerset φ B hinj)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSB := Finset.mem_powerset.1 hS
  have hmem : φ o ∈ S.image φ ↔ o ∈ S := by
    constructor
    · intro h
      obtain ⟨y, hy, hyo⟩ := Finset.mem_image.1 h
      rwa [← hinj (hSB hy) ho hyo]
    · exact Finset.mem_image_of_mem φ
  rw [exAH_cW_image u u' φ hφ S (hinj.mono (Finset.coe_subset.2 hSB))
    fun x hx y hy ↦ hrefl x (hSB hx) y (hSB hy),
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 hSB))]
  simp only [hmem]

end Cayley

/-! ### Reachability and the graph-distance balls of `ℤ³` -/

/-- Moving by one unit vector changes the distance to `o` by at most one. -/
theorem exAH_dist_step (o x : Site) (d : Fin 3) (ε : ℤ) (hε : |ε| ≤ 1) :
    ∑ i, |(x + ε • unitVec d) i - o i| ≤ ∑ i, |x i - o i| + 1 := by
  have h : ∀ i, |(x + ε • unitVec d) i - o i| ≤ |x i - o i| + if i = d then 1 else 0 := by
    intro i
    by_cases hi : i = d
    · subst hi
      simp only [Pi.add_apply, Pi.smul_apply, unitVec, Pi.single_eq_same, smul_eq_mul, mul_one,
        ↓reduceIte]
      have := abs_add_le (x i - o i) ε
      have e : x i + ε - o i = x i - o i + ε := by ring
      rw [e]
      linarith
    · simp [unitVec, hi]
  calc ∑ i, |(x + ε • unitVec d) i - o i|
      ≤ ∑ i, (|x i - o i| + if i = d then 1 else 0) := Finset.sum_le_sum fun i _ ↦ h i
    _ = ∑ i, |x i - o i| + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ d]
        simp

/-- **Graph balls.** Let `φ` map `ℤ³` to a group with three generators, respecting the
generators. A vertex reached from `φ o` in at most `j` steps is the image of a site of the
graph-distance ball of radius `j` about `o`. -/
theorem exAH_reach_cayley {G' : Type*} [AddCommGroup G'] (u' : Fin 3 → G') (φ : Site → G')
    (hφ : ∀ x d, φ (x + unitVec d) = φ x + u' d) (o : Site) :
    ∀ (j : ℕ) (v : G'), exAH_reach (exAH_cAdj u') j (φ o) v →
      ∃ x : Site, x ∈ exAH_ball o j ∧ φ x = v := by
  intro j
  induction j with
  | zero =>
    intro v hv
    exact ⟨o, exAH_self_mem_ball o 0, (show v = φ o from hv).symm⟩
  | succ j ih =>
    intro v hv
    rcases hv with hv | ⟨w, hw, hwv⟩
    · obtain ⟨x, hx, rfl⟩ := ih v hv
      exact ⟨x, exAH_ball_mono o (Nat.le_succ j) hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := ih w hw
      rw [exAH_mem_ball] at hx
      rcases hwv with ⟨d, hd⟩ | ⟨d, hd⟩
      · refine ⟨x + (1 : ℤ) • unitVec d, ?_, ?_⟩
        · rw [exAH_mem_ball]
          have := exAH_dist_step o x d 1 (by simp)
          push_cast
          linarith
        · rw [one_smul, hφ, hd]
      · refine ⟨x + (-1 : ℤ) • unitVec d, ?_, ?_⟩
        · rw [exAH_mem_ball]
          have := exAH_dist_step o x d (-1) (by simp)
          push_cast
          linarith
        · have h1 := hφ (x + (-1 : ℤ) • unitVec d) d
          have e : x + (-1 : ℤ) • unitVec d + unitVec d = x := by
            rw [neg_one_smul]
            abel
          rw [e, hd] at h1
          exact (add_right_cancel h1).symm

end

end Ising3D
