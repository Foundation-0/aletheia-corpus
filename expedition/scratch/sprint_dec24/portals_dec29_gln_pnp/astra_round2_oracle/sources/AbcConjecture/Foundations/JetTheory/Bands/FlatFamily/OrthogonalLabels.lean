module

public import AbcConjecture.Foundations.JetTheory.Bands.Star

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FlatFamily
open HCone Hadamard HarderNarasimhan

section Cone
variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {x y z : X} {n : ℝ}
theorem le_inner_box_of_inner_eq_zero (hx : nrm x ^ 2 = n) (hxy : ip x y = 0) : n ≤ ip x (x ⊞₂ y) := by
  have := coneInner_box_superadditive x x y
  rwa [coneInner_self, hx, hxy, add_zero] at this
theorem nrm_box_sq_of_orth (hx : nrm x ^ 2 = n) (hy : nrm y ^ 2 = n) (hxy : ip x y = 0) :
    nrm (x ⊞₂ y) ^ 2 = 2 * n := by rw [nrm_box_sq, hx, hy, hxy]; ring
theorem nrm_box_eq (hx : nrm x ^ 2 = n) (hy : nrm y ^ 2 = n) (hz : nrm z ^ 2 = n) (hxy : ip x y = 0)
    (hxz : ip x z = 0) : nrm (x ⊞₂ y) = nrm (x ⊞₂ z) :=
  (sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (by rw [nrm_box_sq_of_orth hx hy hxy, nrm_box_sq_of_orth hx hz hxz])
theorem inner_box_le_of_orthogonal (hx : nrm x ^ 2 = n) (hy : nrm y ^ 2 = n) (hz : nrm z ^ 2 = n) (hxy : ip x y = 0)
    (hxz : ip x z = 0) : ip (x ⊞₂ y) z ≤ n := by
  have h₁ := coneInner_box_superadditive (x ⊞₂ y) x z
  have h₂ := (le_abs_self _).trans (abs_coneInner_le (x ⊞₂ y) (x ⊞₂ z))
  rw [← nrm_box_eq hx hy hz hxy hxz, ← pow_two, nrm_box_sq_of_orth hx hy hxy] at h₂
  have h₃ := le_inner_box_of_inner_eq_zero hx hxy
  rw [coneInner_comm] at h₃
  linarith
theorem box_eq_of_orth (hx : nrm x ^ 2 = n) (hy : nrm y ^ 2 = n) (hz : nrm z ^ 2 = n) (hxy : ip x y = 0)
    (hxz : ip x z = 0) (h : n ≤ ip (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z := by
  refine eq_box (nrm_box_eq hx hy hz hxy hxz).le ?_
  have h₃ := le_inner_box_of_inner_eq_zero hx hxy
  rw [coneInner_comm] at h₃
  rw [nrm_box_sq_of_orth hx hz hxz]
  linarith
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K}
theorem card_nodes : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem exists_curve (z : OnePoint (ZMod p) → M.F) : ∃ h : StrongCurve₂ p M, h.HasFiniteCurveDegree ∧ nrm h = sR z ∧
    sR z ^ 2 = ∑ s, CurveFiltration.con (rat p s) (z s) h - h.dg := by
  classical
  have H := isHarderNarasimhan_strongCurve p (Finset.univ.map (rat (K := K) p)) fun v => z (Function.invFun (rat p) v)
  refine ⟨_, H.fin, nrm_hC p _ _ OnePoint.infty, ?_⟩
  rw [sR, hAll, ← nrm_hC, ← H.eq, CurveFiltration.Deg, Finset.sum_map]
  simp only [Function.leftInverse_invFun (rat (K := K) p).injective _]

theorem sR_sq_le_sum [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F) {a b : OnePoint (ZMod p)}
    (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) : ∑ s ∈ (Finset.univ.erase a).erase b,
      (sR z ^ 2 - sR z * nrm ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, hdeg⟩ := exists_curve z
  set T := (Finset.univ.erase a).erase b with hT
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hcard : (T.card : ℝ) = c := by
    have : T.card + 1 + 1 = p + 1 := by
      rw [hT, Finset.card_erase_add_one hb, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ,
        card_nodes]
    have : (T.card : ℝ) + 1 + 1 = p + 1 := by exact_mod_cast this
    linarith
  have two := two_nodes p ((rat (K := K) p).injective.ne hab) (z a) (z b) hfin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, ← hT] at hdeg
  have node : ∀ s, ip h (CurveFiltration.cst _ (z a ⊞₂ z b)) + c * CurveFiltration.con (rat p s) (z s) h ≤
      sR z * nrm ((z a ⊞₂ z b) ⊞₂ c • z s) := fun s => by
    have h₁ := CurveFiltration.inner_le_inner_fiber h (CurveFiltration.cst _ (z a ⊞₂ z b)) (rat p s)
    have h₂ := mul_le_mul_of_nonneg_left (CurveFiltration.con_le_fib h (rat p s) (z s)) c.coe_nonneg
    have h₃ := coneInner_box_superadditive (h.fib (rat p s)) (z a ⊞₂ z b) (c • z s)
    have h₄ := (le_abs_self _).trans (abs_coneInner_le (h.fib (rat p s)) ((z a ⊞₂ z b) ⊞₂ c • z s))
    rw [CurveFiltration.cst_fib] at h₁
    rw [coneInner_smul_right, coneInner_comm _ (z s)] at h₃
    rw [CurveFiltration.nrm_fib, hn] at h₄
    linarith
  have sum := Finset.sum_le_sum fun s (_ : s ∈ T) => node s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard] at sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have := mul_le_mul_of_nonneg_left two c.coe_nonneg
  rw [hdeg]
  linarith

theorem flat_of_star (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, nrm (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → ip (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ sR z ^ 2) {a b s : OnePoint (ZMod p)}
    (hab : a ≠ b) (has : a ≠ s) (hbs : b ≠ s) : z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = p - 1 := ⟨⟨p - 1, by linarith⟩, rfl⟩
  have hS0 : 0 ≤ sR z := nrm_nonneg _
  have sq : ∀ t, nrm ((z a ⊞₂ z b) ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * ip (z a ⊞₂ z b) (z t) :=
    fun t => by
      rw [nrm_box_sq, nrm_box_sq_of_orth (hn a) (hn b) (h0 a b hab), nrm_smul, mul_pow, hn, coneInner_smul_right, hc]
      ring
  have le : ∀ t ∈ (Finset.univ.erase a).erase b, 0 ≤ sR z ^ 2 - sR z * nrm ((z a ⊞₂ z b) ⊞₂ c • z t) := by
    intro t ht
    have hat : a ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have h₁ := inner_box_le_of_orthogonal (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hat)
    have h₂ : nrm ((z a ⊞₂ z b) ⊞₂ c • z t) ≤ sR z := by
      refine (sq_le_sq₀ (nrm_nonneg _) hS0).1 ?_
      rw [sq t]
      nlinarith
    nlinarith
  have hs : s ∈ (Finset.univ.erase a).erase b := by simp [has.symm, hbs.symm]
  have h₁ := (Finset.single_le_sum le hs).trans (sR_sq_le_sum z hab hc)
  have h₂ : sR z ^ 2 ≤ nrm ((z a ⊞₂ z b) ⊞₂ c • z s) ^ 2 := by
    nlinarith [sq_nonneg (sR z - nrm ((z a ⊞₂ z b) ⊞₂ c • z s))]
  refine box_eq_of_orth (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s has) ?_
  rw [sq s] at h₂
  nlinarith

end AbcFoundations.JetTheory.FlatFamily
