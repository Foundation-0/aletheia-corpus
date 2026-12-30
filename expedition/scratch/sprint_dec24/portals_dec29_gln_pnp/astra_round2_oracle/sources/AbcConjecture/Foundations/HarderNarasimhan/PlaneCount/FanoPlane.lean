module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount
import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount.Means

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneCount
open HCone HarderNarasimhan Classical
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K}

abbrev N3 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section Mob
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem norm_strongFiber_mobius (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    nrm (hInf p N w s) = nrm (hInf p N z s) := by
  rw [← strongFiber_mobius p N z s γ, hInf_nrm p N w s (γ • s), hN]
  refine congrArg nrm (hInf_congr p N _ _ _ fun v hv => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ hv)
  rw [inv_smul_smul, h u hu]

variable {z w : OnePoint K → M.F}

theorem nrm_swap_zero_one (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    nrm (hInf p (N3 K) w s) = nrm (hInf p (N3 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine norm_strongFiber_mobius γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]

theorem nrm_swap_one_infty (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    nrm (hInf p (N3 K) w s) = nrm (hInf p (N3 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine norm_strongFiber_mobius γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end Mob

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem rat_two : rat 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    rat 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ rat (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩

omit [Infinite K] in
theorem allRationalNodes_two : allRationalNodes 2 K = N3 K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [allRationalNodes, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, rat_two.1, rat_two.2.1, rat_two.2.2]

variable [CharP K 2] [PerfectRing K 2]

theorem hInf_onRat {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    hInf 2 (allRationalNodes 2 K) (onRat 2 y) s = hInf 2 (N3 K) w s := by
  rw [allRationalNodes_two]
  refine hInf_congr 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨rat_two (K := K).1 ▸ onRat_rat y _, rat_two (K := K).2.1 ▸ onRat_rat y _, onRat_rat y ∞⟩

theorem hInf_star (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    hInf 2 (allRationalNodes 2 K) (pencilLabelsAtDirection 0 z j) s = z j 0 ⊞₂ z j 1 := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [pencilLabelsAtDirection, hInf_onRat (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    hInf_subset 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), hInf_pair 2 _ s ne]
  simp

theorem plane_two (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = hInf 2 (N3 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, nrm (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, nrm (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, nrm (z j a) ^ 2 ≤
      nrm (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      hInf 2 (allRationalNodes 2 K) (onRat 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, hInf_onRat h₀ h₁ h]
  let c : Cells M := ⟨0, 0, 0, box_zero 0, IsIntegerLabel.zero⟩
  have count := plane (p := 2) 0 c z ∞
  simp only [c, HCone.smul_zero, box_zero, nrm_zero, CurveFiltration.curveFiltrationGradedFiber_zero _ _ _ c rfl, hC_fib, nrm_hC 2 _ _ ∞, hInf_star,
    pencilLabelsAtAffinePoint, three] at count
  simpa using count
end Two

end PlaneCount
end AbcFoundations.JetTheory
