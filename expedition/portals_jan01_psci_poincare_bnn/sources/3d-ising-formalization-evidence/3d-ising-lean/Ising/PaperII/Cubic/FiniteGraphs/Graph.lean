import Ising.PaperII.Cubic.FiniteGraphs.Definitions

/-!
# Elementary properties of the per-edge graph polynomials (stage AA)

`manuscript/cubic_ising_ams.tex`, Definition 1.1 (tex 117-140) and the factorisation used in
Lemma 2.2 and Lemma 19.3 (tex 202-214, 3887-3901).

* Handshake: an edge set without loops has an even number of odd vertices
  (`cubAA_even_card_bdry`), so `N_G(S) = 0` for `|S|` odd (`cubAA_N_eq_zero_of_odd`);
  `C_G(∅) = 1` (`cubAA_C_empty`).
* Vertex-disjoint unions: `N_{G₁ ⊔ G₂}(S) = N_{G₁}(S₁) N_{G₂}(S₂)` and
  `P_{G₁ ⊔ G₂} = P_{G₁} P_{G₂}` (`cubAA_N_union`, `cubAA_P_union`).
* Setting the variables outside a finite set `F` to zero is a ring endomorphism `cubAA_trunc F`
  of `R[[x]]`; it maps `N_G`, `P_G`, `C_G` to the same objects of the graph `E ∩ F`
  (`cubAA_trunc_coe_map_N`, `cubAA_trunc_C`). Consequently `C_G(S)` only involves the variables
  of the edges of `G` (`cubAA_support_subset_of_coeff_C_ne_zero`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Vertices and degrees -/

/-- The boundary consists of incident vertices. -/
theorem cubAA_bdry_subset_verts (A : Finset (Sym2 V)) : cubAA_bdry A ⊆ cubAA_verts A :=
  Finset.filter_subset _ _

/-- The vertex set is monotone in the edge set. -/
theorem cubAA_verts_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) :
    cubAA_verts A ⊆ cubAA_verts B :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- The vertex set of a union is the union of the vertex sets. -/
theorem cubAA_verts_union (A B : Finset (Sym2 V)) :
    cubAA_verts (A ∪ B) = cubAA_verts A ∪ cubAA_verts B :=
  Finset.union_biUnion

/-- Edge sets with disjoint vertex sets are disjoint. -/
theorem cubAA_disjoint_of_disjoint_verts {A B : Finset (Sym2 V)}
    (h : Disjoint (cubAA_verts A) (cubAA_verts B)) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro e hA hB
  induction e using Sym2.ind with
  | h x y =>
    exact Finset.disjoint_left.1 h (cubAA_mem_verts.2 ⟨_, hA, Sym2.mem_mk_left x y⟩)
      (cubAA_mem_verts.2 ⟨_, hB, Sym2.mem_mk_left x y⟩)

/-- A non-loop edge has exactly two vertices in any vertex set containing it. -/
theorem cubAA_card_filter_mem_edge (e : Sym2 V) (he : ¬ e.IsDiag) (W : Finset V)
    (hW : ∀ v ∈ e, v ∈ W) : (W.filter fun v ↦ v ∈ e).card = 2 := by
  induction e using Sym2.ind with
  | h x y =>
    rw [Sym2.mk_isDiag_iff] at he
    have hfil : W.filter (fun v ↦ v ∈ s(x, y)) = {x, y} := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl)
        · exact ⟨hW _ (Sym2.mem_mk_left _ _), Or.inl rfl⟩
        · exact ⟨hW _ (Sym2.mem_mk_right _ _), Or.inr rfl⟩
    rw [hfil, Finset.card_pair he]

/-- Degree sum: for an edge set without loops, `Σ_v deg_A(v) = 2 |A|`, the sum over any vertex
set containing the incident vertices. -/
theorem cubAA_sum_deg (A : Finset (Sym2 V)) (hA : ∀ e ∈ A, ¬ e.IsDiag) (W : Finset V)
    (hW : cubAA_verts A ⊆ W) : ∑ v ∈ W, cubAA_deg A v = 2 * A.card := by
  simp only [cubAA_deg, Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.card_filter, cubAA_card_filter_mem_edge e (hA e he) W
    fun v hv ↦ hW (cubAA_mem_verts.2 ⟨e, he, hv⟩), mul_one]

/-- The handshake lemma: an edge set without loops has an even number of odd vertices. -/
theorem cubAA_even_card_bdry (A : Finset (Sym2 V)) (hA : ∀ e ∈ A, ¬ e.IsDiag) :
    Even (cubAA_bdry A).card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h1 := congrArg (fun n : ℕ ↦ (n : ZMod 2)) (cubAA_sum_deg A hA _ subset_rfl)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at h1
  have h2 : ∀ v ∈ cubAA_verts A, ((cubAA_deg A v : ℕ) : ZMod 2) =
      if Odd (cubAA_deg A v) then 1 else 0 := by
    intro v _
    split_ifs with h
    · exact ZMod.natCast_eq_one_iff_odd.2 h
    · exact ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 h)
  rw [Finset.sum_congr rfl h2, Finset.sum_boole] at h1
  exact h1

/-- Degrees add on edge-disjoint unions. -/
theorem cubAA_deg_union {A B : Finset (Sym2 V)} (h : Disjoint A B) (v : V) :
    cubAA_deg (A ∪ B) v = cubAA_deg A v + cubAA_deg B v := by
  rw [cubAA_deg, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter h), cubAA_deg, cubAA_deg]

/-- The degree vanishes outside the incident vertices. -/
theorem cubAA_deg_eq_zero {A : Finset (Sym2 V)} {v : V} (hv : v ∉ cubAA_verts A) :
    cubAA_deg A v = 0 := by
  by_contra h
  exact hv (cubAA_deg_pos_iff.1 (Nat.pos_of_ne_zero h))

/-- Boundary of a vertex-disjoint union: `∂(A ∪ B) = ∂A ∪ ∂B`. -/
theorem cubAA_bdry_union {A B : Finset (Sym2 V)} (h : Disjoint (cubAA_verts A) (cubAA_verts B)) :
    cubAA_bdry (A ∪ B) = cubAA_bdry A ∪ cubAA_bdry B := by
  ext v
  rw [Finset.mem_union, cubAA_mem_bdry, cubAA_mem_bdry, cubAA_mem_bdry,
    cubAA_deg_union (cubAA_disjoint_of_disjoint_verts h)]
  by_cases hA : v ∈ cubAA_verts A
  · have hB : v ∉ cubAA_verts B := Finset.disjoint_left.1 h hA
    rw [cubAA_deg_eq_zero hB, add_zero]
    exact ⟨Or.inl, fun h' ↦ h'.elim id fun h'' ↦ absurd h'' (by simp)⟩
  · rw [cubAA_deg_eq_zero hA, zero_add]
    exact ⟨Or.inr, fun h' ↦ h'.elim (fun h'' ↦ absurd h'' (by simp)) id⟩

/-! ### Odd source sets and the empty source set -/

/-- `N_G(S) = 0` when `|S|` is odd, for a graph without loops (Definition 1.1, tex 138-139). -/
theorem cubAA_N_eq_zero_of_odd (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (S : Finset V) (hS : Odd S.card) : cubAA_N E S = 0 := by
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  obtain ⟨hAE, hAS⟩ := Finset.mem_filter.1 hA
  have hev := cubAA_even_card_bdry A fun e he ↦ hE e (Finset.mem_powerset.1 hAE he)
  rw [hAS] at hev
  exact absurd hS (Nat.not_odd_iff_even.2 hev)

/-- `C_G(∅) = 1` (Definition 1.1, tex 137-138). -/
theorem cubAA_C_empty (E : Finset (Sym2 V)) : cubAA_C E ∅ = 1 := by
  rw [cubAA_C, cubAA_N_empty]
  exact MvPowerSeries.mul_invOfUnit _ _ (by rw [cubAA_constantCoeff_coe_P]; rfl)

/-- `C_G(S) = 0` when `|S|` is odd, for a graph without loops. -/
theorem cubAA_C_eq_zero_of_odd (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (S : Finset V) (hS : Odd S.card) : cubAA_C E S = 0 := by
  rw [cubAA_C, cubAA_N_eq_zero_of_odd E hE S hS]
  simp

/-! ### Vertex-disjoint unions -/

/-- For edge sets `F₁`, `F₂` with disjoint vertex sets and subsets `A₁ ⊆ F₁`, `A₂ ⊆ F₂`:
`∂(A₁ ∪ A₂) = S` iff `∂A₁ = S \ V(F₂)` and `∂A₂ = S ∩ V(F₂)`. -/
theorem cubAA_bdry_union_eq_iff {F₁ F₂ A₁ A₂ : Finset (Sym2 V)}
    (h : Disjoint (cubAA_verts F₁) (cubAA_verts F₂)) (h₁ : A₁ ⊆ F₁) (h₂ : A₂ ⊆ F₂)
    (S : Finset V) :
    cubAA_bdry (A₁ ∪ A₂) = S ↔ cubAA_bdry A₁ = S.filter (fun v ↦ v ∉ cubAA_verts F₂) ∧
      cubAA_bdry A₂ = S.filter (fun v ↦ v ∈ cubAA_verts F₂) := by
  have hA : Disjoint (cubAA_verts A₁) (cubAA_verts A₂) :=
    (h.mono_left (cubAA_verts_mono h₁)).mono_right (cubAA_verts_mono h₂)
  have hb₁ : ∀ v ∈ cubAA_bdry A₁, v ∉ cubAA_verts F₂ := fun v hv ↦
    Finset.disjoint_left.1 h (cubAA_verts_mono h₁ (cubAA_bdry_subset_verts A₁ hv))
  have hb₂ : ∀ v ∈ cubAA_bdry A₂, v ∈ cubAA_verts F₂ := fun v hv ↦
    cubAA_verts_mono h₂ (cubAA_bdry_subset_verts A₂ hv)
  rw [cubAA_bdry_union hA]
  constructor
  · rintro rfl
    constructor
    · ext v
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hv
        exact ⟨Or.inl hv, hb₁ v hv⟩
      · rintro ⟨hv | hv, hv'⟩
        · exact hv
        · exact absurd (hb₂ v hv) hv'
    · ext v
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hv
        exact ⟨Or.inr hv, hb₂ v hv⟩
      · rintro ⟨hv | hv, hv'⟩
        · exact absurd hv' (hb₁ v hv)
        · exact hv
  · rintro ⟨e₁, e₂⟩
    rw [e₁, e₂, ← Finset.filter_or]
    exact Finset.filter_true_of_mem fun v _ ↦ (em _).symm

/-- Factorisation of the source polynomial over a vertex-disjoint union:
`N_{F₁ ∪ F₂}(S) = N_{F₁}(S \ V(F₂)) · N_{F₂}(S ∩ V(F₂))`. -/
theorem cubAA_N_union {F₁ F₂ : Finset (Sym2 V)} (h : Disjoint (cubAA_verts F₁) (cubAA_verts F₂))
    (S : Finset V) :
    cubAA_N (F₁ ∪ F₂) S = cubAA_N F₁ (S.filter fun v ↦ v ∉ cubAA_verts F₂) *
      cubAA_N F₂ (S.filter fun v ↦ v ∈ cubAA_verts F₂) := by
  have hd := cubAA_disjoint_of_disjoint_verts h
  unfold cubAA_N
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun A ↦ (A ∩ F₁, A ∩ F₂)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A₁, A₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
    exact ⟨Finset.union_subset_union hp.1.1 hp.2.1,
      (cubAA_bdry_union_eq_iff h hp.1.1 hp.2.1 S).2 ⟨hp.1.2, hp.2.2⟩⟩
  · intro A hA
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    have hA' : A ∩ F₁ ∪ A ∩ F₂ = A := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA.1]
    have hb := hA.2
    rw [← hA'] at hb
    have h3 := (cubAA_bdry_union_eq_iff h Finset.inter_subset_right
      Finset.inter_subset_right S).1 hb
    exact ⟨⟨Finset.inter_subset_right, h3.1⟩, ⟨Finset.inter_subset_right, h3.2⟩⟩
  · rintro ⟨A₁, A₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
    have e₁ : (A₁ ∪ A₂) ∩ F₁ = A₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2.1),
        Finset.union_empty]
    have e₂ : (A₁ ∪ A₂) ∩ F₂ = A₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1.1),
        Finset.empty_union]
    simp [e₁, e₂]
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA.1]
  · rintro ⟨A₁, A₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
    simp only
    rw [Finset.prod_union ((hd.mono_left hp.1.1).mono_right hp.2.1)]

/-- Multiplicativity of the even-subgraph polynomial on vertex-disjoint unions:
`P_{F₁ ∪ F₂} = P_{F₁} P_{F₂}`. -/
theorem cubAA_P_union {F₁ F₂ : Finset (Sym2 V)}
    (h : Disjoint (cubAA_verts F₁) (cubAA_verts F₂)) :
    cubAA_P (F₁ ∪ F₂) = cubAA_P F₁ * cubAA_P F₂ := by
  have := cubAA_N_union h ∅
  simpa only [Finset.filter_empty, cubAA_N_empty] using this

/-! ### Setting the variables outside a finite set to zero -/

section Trunc

variable {σ R : Type*} [DecidableEq σ] [CommSemiring R]

/-- The coefficient of the truncation. -/
theorem cubAA_coeff_truncFun (F : Finset σ) (f : MvPowerSeries σ R) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (cubAA_truncFun F f) =
      if m.support ⊆ F then MvPowerSeries.coeff m f else 0 := rfl

/-- The truncation at `F`, setting every variable outside `F` equal to zero, is a ring
endomorphism of `R[[x]]`. -/
def cubAA_trunc (F : Finset σ) : MvPowerSeries σ R →+* MvPowerSeries σ R where
  toFun := cubAA_truncFun F
  map_one' := by
    ext m
    rw [cubAA_coeff_truncFun, MvPowerSeries.coeff_one]
    split_ifs with h1 h2 <;> simp_all
  map_mul' f g := by
    ext m
    rw [cubAA_coeff_truncFun, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    split_ifs with hm
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : p.1.support ⊆ F := fun s hs ↦ hm (by
        rw [← hp, Finsupp.mem_support_iff, Finsupp.add_apply]
        exact fun h0 ↦ (Finsupp.mem_support_iff.1 hs) (Nat.eq_zero_of_add_eq_zero_right h0))
      have h2 : p.2.support ⊆ F := fun s hs ↦ hm (by
        rw [← hp, Finsupp.mem_support_iff, Finsupp.add_apply]
        exact fun h0 ↦ (Finsupp.mem_support_iff.1 hs) (Nat.eq_zero_of_add_eq_zero_left h0))
      rw [cubAA_coeff_truncFun, cubAA_coeff_truncFun]
      simp only [h1, h2, ↓reduceIte]
    · symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [cubAA_coeff_truncFun, cubAA_coeff_truncFun]
      by_cases h1 : p.1.support ⊆ F
      · by_cases h2 : p.2.support ⊆ F
        · exfalso
          refine hm fun s hs ↦ ?_
          rw [← hp] at hs
          rcases Finset.mem_union.1 (Finsupp.support_add hs) with h | h
          · exact h1 h
          · exact h2 h
        · simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  map_zero' := by
    ext m
    rw [cubAA_coeff_truncFun]
    simp
  map_add' f g := by
    ext m
    simp only [cubAA_coeff_truncFun, map_add]
    split_ifs <;> simp

/-- The coefficient of the truncation: `[x^m] f|_F = [x^m] f` if `supp m ⊆ F`, else `0`. -/
theorem cubAA_coeff_trunc (F : Finset σ) (f : MvPowerSeries σ R) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (cubAA_trunc F f) =
      if m.support ⊆ F then MvPowerSeries.coeff m f else 0 := rfl

/-- The truncation of a variable. -/
theorem cubAA_trunc_X (F : Finset σ) (s : σ) :
    cubAA_trunc F (MvPowerSeries.X s : MvPowerSeries σ R) =
      if s ∈ F then MvPowerSeries.X s else 0 := by
  ext m
  rw [cubAA_coeff_trunc, MvPowerSeries.coeff_X]
  by_cases hs : s ∈ F
  · simp only [hs, ↓reduceIte]
    rw [MvPowerSeries.coeff_X]
    by_cases hm : m = Finsupp.single s 1
    · subst hm
      simp [hs]
    · simp [hm]
  · simp only [hs, ↓reduceIte, map_zero]
    by_cases hm : m = Finsupp.single s 1
    · subst hm
      simp [hs]
    · simp [hm]

/-- The truncation of the polynomial `x^A = ∏_{s ∈ A} x_s`. -/
theorem cubAA_trunc_coe_prod_X (F A : Finset σ) :
    cubAA_trunc F ((∏ s ∈ A, MvPolynomial.X s : MvPolynomial σ R) : MvPowerSeries σ R) =
      if A ⊆ F then ((∏ s ∈ A, MvPolynomial.X s : MvPolynomial σ R) : MvPowerSeries σ R)
      else 0 := by
  have h : ((∏ s ∈ A, MvPolynomial.X s : MvPolynomial σ R) : MvPowerSeries σ R) =
      ∏ s ∈ A, (MvPowerSeries.X s : MvPowerSeries σ R) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
    simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  rw [h, map_prod]
  simp only [cubAA_trunc_X]
  rw [Finset.prod_ite_zero]
  rfl

end Trunc

/-- The source polynomial with coefficients in any commutative ring. -/
theorem cubAA_map_N {R : Type*} [CommRing R] (E : Finset (Sym2 V)) (S : Finset V) :
    MvPolynomial.map (Int.castRingHom R) (cubAA_N E S) =
      ∑ A ∈ E.powerset.filter (fun A ↦ cubAA_bdry A = S), ∏ e ∈ A, MvPolynomial.X e := by
  simp [cubAA_N, map_sum, map_prod]

/-- Setting the variables outside `F` to zero maps `N_E(S)` to `N_{E ∩ F}(S)`. -/
theorem cubAA_trunc_coe_map_N {R : Type*} [CommRing R] (F E : Finset (Sym2 V))
    (S : Finset V) :
    cubAA_trunc F ((MvPolynomial.map (Int.castRingHom R) (cubAA_N E S) :
        MvPolynomial (Sym2 V) R) : MvPowerSeries (Sym2 V) R) =
      ((MvPolynomial.map (Int.castRingHom R) (cubAA_N (E.filter (· ∈ F)) S) :
        MvPolynomial (Sym2 V) R) : MvPowerSeries (Sym2 V) R) := by
  rw [cubAA_map_N, cubAA_map_N, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum,
    map_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, cubAA_trunc_coe_prod_X]
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext A
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e he ↦ ⟨h1 he, h3 he⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he ↦ (h1 he).1, h2, fun e he ↦ (h1 he).2⟩

/-- The integer source polynomial, viewed in `ℤ[[x]]`, under truncation. -/
theorem cubAA_trunc_coe_N (F E : Finset (Sym2 V)) (S : Finset V) :
    cubAA_trunc F (cubAA_N E S : MvPowerSeries (Sym2 V) ℤ) =
      (cubAA_N (E.filter (· ∈ F)) S : MvPowerSeries (Sym2 V) ℤ) := by
  have h := cubAA_trunc_coe_map_N (R := ℤ) F E S
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := RingHom.ext_int _ _
  simpa only [hid, MvPolynomial.map_id] using h

/-- Setting the variables outside `F` to zero maps `C_E(S)` to `C_{E ∩ F}(S)`. -/
theorem cubAA_trunc_C (F E : Finset (Sym2 V)) (S : Finset V) :
    cubAA_trunc F (cubAA_C E S) = cubAA_C (E.filter (· ∈ F)) S := by
  refine cubAA_eq_C_of_mul_P ?_
  rw [← cubAA_N_empty, ← cubAA_trunc_coe_N, ← map_mul, cubAA_N_empty, cubAA_C_mul_P,
    cubAA_trunc_coe_N]

/-- `C_G(S)` involves only the variables of the edges of `G`: a monomial with nonzero
coefficient is supported in `E`. -/
theorem cubAA_support_subset_of_coeff_C_ne_zero {E : Finset (Sym2 V)} {S : Finset V}
    {m : Sym2 V →₀ ℕ} (hm : MvPowerSeries.coeff m (cubAA_C E S) ≠ 0) : m.support ⊆ E := by
  have h : cubAA_trunc E (cubAA_C E S) = cubAA_C E S := by
    rw [cubAA_trunc_C, Finset.filter_true_of_mem fun _ h ↦ h]
  rw [← h, cubAA_coeff_trunc] at hm
  by_contra h'
  exact hm (by simp only [h', ↓reduceIte])

end

end Ising3D
