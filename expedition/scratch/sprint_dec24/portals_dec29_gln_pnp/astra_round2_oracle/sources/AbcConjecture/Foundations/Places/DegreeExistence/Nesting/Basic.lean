module

public import AbcConjecture.Foundations.Places.DegreeExistence.Runs

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Nest
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section Act
variable {R : Type} [CommRing R]

theorem act_apply {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    act W t x k = ∑ i, t k i • x i := rfl

theorem act_mul {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : act W (s * t) x = act W s (act W t x) := by
  funext m
  simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem act_one {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    act W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [act_apply, Matrix.one_apply]

variable {M : PP.{u} R}

theorem mem_map {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, act M.W t x = y := Submodule.mem_map

theorem mem_comap {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.comap t).1 ↔ act M.W t x ∈ S.1 := Submodule.mem_comap

theorem mem_inf {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Submodule.mem_inf

theorem mem_bot {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem mem_oplus {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.oplus S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem sub_ext {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := by
  refine sub_ext fun z => ?_
  simp only [mem_map, act_mul]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩

theorem map_one [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := by
  refine sub_ext fun z => ?_
  simp only [mem_map, act_one]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun h => ⟨z, h, rfl⟩⟩

theorem inf_comap_bot_of_split [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ PP.Sub.comap t ⊥ = ⊥ := by
  refine sub_ext fun x => ?_
  rw [mem_inf, mem_comap, mem_bot, mem_bot]
  refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← act_one (R := R) x, ← h, act_mul, hx, map_zero]
  · rw [hx, map_zero]
    exact ⟨S.1.zero_mem, rfl⟩

theorem eq_bot_of_isEmpty [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  sub_ext fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => mem_bot.2 rfl, fun _ => S.1.zero_mem⟩

theorem rel_le_rel_map (N : PreLen.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toPP.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  have := N.rel_map_le s (X.map t) (Y.map t)
  rwa [map_map, map_map, h, map_one, map_one] at this

theorem zero_le_length {N : FiniteLengthSystem.{u} R} (S : N.Sub ι) : 0 ≤ FiniteLengthSystem.lg S := ENNReal.toReal_nonneg

theorem length_map_le₄ {N : FiniteLengthSystem.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : FiniteLengthSystem.lg (M := N) (S.map t) ≤ FiniteLengthSystem.lg S := by
  rw [FiniteLengthSystem.length_eq_map_add_ker t S]
  exact le_add_of_nonneg_right (zero_le_length _)

theorem length_map_of_split {N : FiniteLengthSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : FiniteLengthSystem.lg (M := N) (S.map t) = FiniteLengthSystem.lg S := by
  rw [FiniteLengthSystem.length_eq_map_add_ker t S, inf_comap_bot_of_split h, FiniteLengthSystem.length_bot₂, add_zero]

end Act

omit [Fintype ι] [Fintype μ] in
theorem intCastMatrix_rat_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ ℚ (s * t) = intCastMatrix₂ ℚ s * intCastMatrix₂ ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem intCastMatrix_rat_one [DecidableEq ι] : intCastMatrix₂ ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem exists_left_inverse [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * intCastMatrix₂ ℚ g = 1 := by
  have hdet : (g.transpose * g).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsq : g.mulVec v ⬝ᵥ g.mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, zero_dotProduct]
    exact hv (hg (by rw [dotProduct_self_eq_zero.1 hsq, Matrix.mulVec_zero]))
  have hunit : IsUnit (intCastMatrix₂ ℚ (g.transpose * g)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast hdet
  refine ⟨(intCastMatrix₂ ℚ (g.transpose * g))⁻¹ * intCastMatrix₂ ℚ g.transpose, ?_⟩
  rw [Matrix.mul_assoc, ← intCastMatrix_rat_mul, Matrix.nonsing_inv_mul _ hunit]

variable {A : Arith}
open Arith

theorem img_img (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : img s (img t S) = img (s * t) S := by
  rw [img, img, img, map_map, intCastMatrix_rat_mul]

theorem length_img_of_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FiniteLengthSystem.lg (img g S) = FiniteLengthSystem.lg S := by
  classical
  obtain ⟨s, hs⟩ := exists_left_inverse hg
  exact length_map_of_split hs S

theorem eTotalTorsion_eq_zero_of_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.eTotalTorsion t S = 0 := by
  simp [eTotalTorsion, tauAtE_split _ h]

theorem eTotalTorsion_add_le {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (h ℓ) _

theorem eTotalTorsion_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.eTotalTorsion (s * t) S ≤ A.eTotalTorsion s (img t S) + A.eTotalTorsion t S := by
  rw [eTotalTorsion, eTotalTorsion, eTotalTorsion, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (tauAtE_mul_le ℓ s t S) _

theorem closes_of_renaming (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = bijectionMatrix ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.Closes κ (img t S) a c X y) :
    A.eTotalTorsion t S = 0 ∧ A.Closes ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  have hinv : bijectionMatrix ℤ e * t = 1 := by
    ext i j
    simp [ht, bijectionMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcast : bijectionMatrix ℚ e = intCastMatrix₂ ℚ (bijectionMatrix ℤ e) := by
    ext i j
    simp [bijectionMatrix]
  have hS : perm e (img t S) = S := by
    rw [perm, hcast, ← img, img_img, hinv, img, intCastMatrix_rat_one, map_one]
  refine ⟨eTotalTorsion_eq_zero_of_split hinv S, ?_⟩
  have := h.perm e
  rwa [hS] at this

end Nest
end AbcFoundations
