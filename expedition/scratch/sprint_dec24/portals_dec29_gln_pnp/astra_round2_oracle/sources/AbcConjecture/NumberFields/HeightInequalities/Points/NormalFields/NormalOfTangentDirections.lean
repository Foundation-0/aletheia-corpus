import AbcConjecture.NumberFields.HeightInequalities.Points.NormalFields.Statements

noncomputable section
namespace AbcNumberFields.Extra.Points.NormalFieldsOf
open MvPolynomial NumberField AbcNumberFields.V AbcNumberFields.V.Four
open AbcNumberFields.Extra.Towers.Normal.NormalFields.Directions (exists_logSlope_eq_sum sum_elim_mul)
open Fintype (card)

namespace NormalOfDirections

theorem house_one_le {F : Type} [Field F] [NumberField F] : house (1 : F) ≤ 1 := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  simp

theorem logHouse_one₅ {F : Type} [Field F] [NumberField F] : AbcNumberFields.UniformInequality.lh (1 : 𝓞 F) = 0 := by
  rw [AbcNumberFields.UniformInequality.lh, show ((1 : 𝓞 F) : F) = 1 by simp]
  rw [max_eq_left house_one_le, Real.log_one]

theorem exists_max_ne_zero {F ι : Type} [Field F] [Fintype ι] (v : F → ℝ) (hv : ∀ a, 0 < v a ↔ a ≠ 0)
    (μ : ι → F) (I₀ : ι) (h₀ : μ I₀ ≠ 0) : ∃ I, μ I ≠ 0 ∧ ∀ I', v (μ I') ≤ v (μ I) := by
  obtain ⟨I, -, hI⟩ := Finset.exists_max_image Finset.univ (fun I => v (μ I)) ⟨I₀, Finset.mem_univ _⟩
  refine ⟨I, fun hzero => ?_, fun I' => hI I' (Finset.mem_univ _)⟩
  have hle := hI I₀ (Finset.mem_univ _)
  have hzero' : ¬ 0 < v 0 := fun h => (hv 0).1 h rfl
  rw [hzero] at hle
  exact hzero' (lt_of_lt_of_le ((hv _).2 h₀) hle)

end NormalOfDirections

open NormalOfDirections in
theorem normalOfDirections : NormalOfDirections := by
  intro F γ σ _ _ _ _ _ r 𝓛 c₀ x V A hAt ρ hρ 𝒮 c t ϑ _ hcoord hA z' Λ hΛ hspan hdir
  choose L hL using fun l => exists_logSlope_eq_sum 𝒮 c t ϑ l
  have hx := hAt.ne_zero
  have hAL : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, sum_elim_mul] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → F) l,
      x l * 𝒮.logSlope c t ϑ (Sum.elim (z' b) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.logSlope c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, sum_elim_mul, hAL, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hminor : ∀ I, 𝒮.minor c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [Sheet.minor]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.minor c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have hone : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, hAt.dual']
    rw [hminor, hone, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  have hdet : ∀ I, 𝒮.minor c t ϑ I ≠ 0 → (A.submatrix id I).det ≠ 0 := fun I hI hzero =>
    hI (by rw [hminor, hzero, mul_zero])
  have hkill : ∀ b y (I : Fin 𝓛.s → σ ⊕ Fin r),
      (∀ j, ((fun l => x l * 𝒮.logSlope c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) (I j) = 0) →
      ∀ j, 𝒮.logSlope c t ϑ (Sum.elim (z' b) y) (I j) = 0 := by
    intro b y I hzero j
    have h := hzero j
    simp only [Pi.add_apply] at h
    rw [hsplit] at h
    exact (mul_eq_zero.1 h).resolve_left (hx _)
  have hquot : ∀ b y l, ((fun l => x l * 𝒮.logSlope c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) l / x l =
      𝒮.logSlope c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Pi.add_apply]
    rw [hsplit, mul_div_cancel_left₀ _ (hx l)]
  refine ⟨fun b i => ?_, fun zv => ?_, 1, one_ne_zero, by rw [logHouse_one₅]; exact hΛ, fun w => ?_, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [hcoord] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [AbcNumberFields.V.evalAt, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', hyy⟩ := hspan fun i => zv i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := hyy i
    rw [hL, sum_elim_mul, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, sum_elim_mul, hAL, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, hI, hImax⟩ := exists_max_ne_zero w (fun _ => FinitePlace.pos_iff) (𝒮.minor c t ϑ) _ hI₀
    refine ⟨I, hdet I hI, fun b y hzero l => ?_⟩
    have key := (((hdir b).2 I y hI (hkill b y I hzero) l).1 w hImax)
    rw [hquot]
    simpa using key
  · obtain ⟨I, hI, hImax⟩ := exists_max_ne_zero w (fun _ => InfinitePlace.pos_iff) (𝒮.minor c t ϑ) _ hI₀
    refine ⟨I, hdet I hI, fun b y hzero l => ?_⟩
    rw [hquot]
    exact ((hdir b).2 I y hI (hkill b y I hzero) l).2 w hImax

end AbcNumberFields.Extra.Points.NormalFieldsOf
