module
public import AbcConjecture.NumberFields.Vojta.Effective.Size.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Size
open MvPolynomial

namespace Cramer

theorem exists_fin_linearIndependent {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, hspan]

theorem exists_det_ne_zero {K μ ι : Type*} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, hspan⟩ := exists_fin_linearIndependent (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, hli', hspan'⟩ := exists_fin_linearIndependent (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card hli'
    rw [hspan', ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := hli'
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [hspan]
    exact Submodule.subset_span ⟨m, rfl⟩

theorem det_mem {K n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n] (L : IntermediateField ℚ K)
    (N : Matrix n n K) (h : ∀ i j, N i j ∈ L) : N.det ∈ L := by
  let N' : Matrix n n L := fun i j => ⟨N i j, h i j⟩
  have hN : N = L.val.mapMatrix N' := by
    ext i j
    rfl
  rw [hN, ← AlgHom.map_det]
  exact N'.det.2

theorem algOfSize_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

theorem algOfSize_zero {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, ?_⟩
  · rw [totalDegree_X]
    exact hg
  · simpa [support_X] using Nat.one_le_two_pow
  · simp

theorem le_apply {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_self_pow (by omega) (b + 2)).trans' (by omega)).trans (hG.2 b)

theorem iterate_three_le {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : G (G (G b)) ≤ G^[99] b := by
  have hid : id ≤ G := fun c => le_apply hG c
  have h := Function.id_le_iterate_of_id_le hid 96 (G^[3] b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact h

end Cramer

theorem cramerOf : CramerOf := by
  intro G G' hGG' hAM hR E g L μ ι _ A b hι hAb hsol
  classical
  obtain ⟨c', hc'⟩ := hsol
  obtain ⟨r, f, e, hdet, hspan⟩ := Cramer.exists_det_ne_zero A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' hkk
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun i => by simp [M, hkk])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have hrow : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hdet]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · have hG := hGG'.1
    have htop : G (G (G g)) ≤ G' g := (Cramer.iterate_three_le hG g).trans (hGG'.2 g)
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have hMentry : ∀ k₁ k₂, M k₁ k₂ ∈ L ∧ AlgOfSize g E.y (M k₁ k₂) := fun k₁ k₂ => (hAb (f k₁)).2 (e k₂)
      have hentry : ∀ k₁ k₂, M.updateCol k (b ∘ f) k₁ k₂ ∈ L ∧
          AlgOfSize g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact (hAb (f k₁)).1
        · exact hMentry k₁ k₂
      have hval : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [hval]
      have hd := (hR E g (Fin r)).2 M hcard fun k₁ k₂ => (hMentry k₁ k₂).2
      have hn := (hR E g (Fin r)).2 _ hcard fun k₁ k₂ => (hentry k₁ k₂).2
      have hinv := (hAM E (G g) _ _ hd hd).2.2.2.1
      have hn' := Cramer.algOfSize_mono (Cramer.le_apply hG (G g)) hn
      have hprod := (hAM E (G (G g)) _ _ hinv hn').2.1
      exact ⟨L.mul_mem (L.inv_mem (Cramer.det_mem L M fun k₁ k₂ => (hMentry k₁ k₂).1))
        (Cramer.det_mem L _ fun k₁ k₂ => (hentry k₁ k₂).1), Cramer.algOfSize_mono htop hprod⟩
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      have h1 : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
      exact ⟨L.zero_mem, Cramer.algOfSize_zero _
        (h1.trans (((Cramer.le_apply hG _).trans (Cramer.le_apply hG _)).trans htop))⟩
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (hspan m)
    have hlin : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hlin, ← hc', hlin]
    simp only [hrow, hc']

end AbcNumberFields.V.EffectiveHeightInequalities.Size
