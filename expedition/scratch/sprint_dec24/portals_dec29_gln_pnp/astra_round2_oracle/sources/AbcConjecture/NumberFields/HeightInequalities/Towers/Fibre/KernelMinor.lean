module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.HeightStatements
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.KernelVectorMinors
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes
public import AbcConjecture.NumberFields.HeightInequalities.Effective.Size.Cramer

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.EffSharp.Adjunction.KernelHeightOf
open Fintype (card)

namespace KernelMinor

theorem le_apply {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))

theorem le_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_apply hG _)

theorem mul_add_self_le_leastPolyDominating (a g : ℕ) : g * (g + g) ≤ fair a g := by
  unfold fair
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem mul_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h9 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (le_iterate h.1 8 g)
  exact (mul_add_self_le_leastPolyDominating a g).trans ((h.1.2 g).trans (h9.trans (h.2 g)))

end KernelMinor

open KernelMinor in
theorem kernelMinors : KernelMinors := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA hsol
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, hdet, hspan⟩ := Size.Cramer.exists_det_ne_zero M
  have he := injective_of_det_ne_zero M hdet
  obtain ⟨l₀, hl₀⟩ := exists_not_mem_range M hdet hsol
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    minorVec e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have hmap : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = minorVec e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [map_minorVec]
    congr 1
    · funext k
      simp only [Function.comp_apply, hmap]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, hmap]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (mul_le_of_step hS g)
  have hdetP : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, Bounded g (N i j)) →
      Bounded (G' g) N.det := fun N hN =>
    BoundedLaws.bounded_mono (by simpa using hsize) (BoundedLaws.bounded_det N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have hne : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, minorVec, Pi.add_apply, he.extend_apply, Pi.single_apply, hne, ↓reduceIte, add_zero]
      refine hdetP _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, minorVec, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩),
        Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact BoundedLaws.bounded_neg (hdetP _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact BoundedLaws.bounded_zero _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [minorVec, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact hdet
  · have h := sum_mul_minorVec_eq_zero M he l₀ hspan m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end AbcNumberFields.Extra.Towers.Fibre
