import ZilberPink.SiegelEffective.ThetaDerivatives.Derivatives
import ZilberPink.SiegelEffective.ScaleArithmetic

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.P
open SiegelZilberPink Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS)
variable {g : ℕ}

theorem analyticOnNhd_and_pl_fderiv {ν : Type} [Fintype ν] {φ : ν → SymmetricCoordinateSpace g → ℂ} {b b' : ℕ} {X : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g} {f : SymmetricCoordinateSpace g → ℂ} (op : IsOpen (SiegelReducedSet g))
    (an : ∀ a, AnalyticOnNhd ℂ (φ a) (SiegelReducedSet g)) (hX : ∀ a, IsPolynomialOnReducedSet φ b' fun v => fderiv ℂ (φ a) v (X v)) (h : IsPolynomialOnReducedSet φ b f) :
    AnalyticOnNhd ℂ f (SiegelReducedSet g) ∧ IsPolynomialOnReducedSet φ (b + b') fun v => fderiv ℂ f v (X v) := by
  classical
  obtain ⟨P, h1, h2⟩ := h
  have k : ∀ (Q : MvPolynomial ν ℂ), ∀ v ∈ SiegelReducedSet g, AnalyticAtWithDirDeriv v (X v) (fun u => MvPolynomial.eval (fun a => φ a u) Q)
      (∑ a, MvPolynomial.eval (fun a => φ a v) (MvPolynomial.pderiv a Q) * fderiv ℂ (φ a) v (X v)) := by
    intro Q v hv
    induction Q using MvPolynomial.induction_on with
    | C z => simpa using AnalyticAtWithDirDeriv.const z
    | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.add hq
    | mul_X p a hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul ⟨an a v hv, rfl⟩).eq ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
  have k' := fun v hv => (k P v hv).congr (h := f) (mem_of_superset (op.mem_nhds hv) fun u hu => (h2 u hu).symm)
  refine ⟨fun v hv => (k' v hv).1, (IsPolynomialOnReducedSet.sum Finset.univ fun a => IsPolynomialOnReducedSet.mul ⟨MvPolynomial.pderiv a P, ?_, fun _ _ => rfl⟩ (hX a)).congr
    fun v hv => (k' v hv).2⟩
  refine le_trans ?_ h1
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _

theorem pkg_of : ThetaPackageOfInputs := by
  intro mom es der alg g M b gd
  classical
  have hM : IsLargeLevel g M := ⟨gd.low, dvd_trans ⟨16, rfl⟩ gd.dvd⟩
  obtain ⟨e1, e2, e3⟩ := es g M hM
  obtain ⟨an, d⟩ := der g M hM
  have op : IsOpen (SiegelReducedSet g) := (mom g).2.2.2.2.1
  have bg := gd.big
  have gb := gd.g_le
  set N := Fintype.card (UpperTriangleIndex g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have hNb : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ powerTower 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (tw_mono_left (show 2 ≤ 3 by norm_num) (g + 8)).trans (gd.low.trans gd.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have b3 : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (step0 bg (((Le.atom le_rfl).mul Le.num).of_le h))
  have b0 : 65536 ≤ b := bg
  let φ : Option (N0 g M) → SymmetricCoordinateSpace g → ℂ := fun o => o.elim (fun v => (VectorFieldJacobian M v).det⁻¹) (ph M)
  have rn : ∀ {k f}, IsPolynomialOnReducedSet (ph M) k f → IsPolynomialOnReducedSet φ k f := fun h => h.rename some fun _ => rfl
  have pd : IsPolynomialOnReducedSet (ph M) (N * 200) fun v => (VectorFieldJacobian M v).det := IsPolynomialOnReducedSet.det fun p k => (d p).2.1 k
  have nX : ∀ v ∈ SiegelReducedSet g, (VectorFieldJacobian M v).det ≠ 0 := fun v hv => (e3 v hv).2.2.1
  have pI : ∀ k p, IsPolynomialOnReducedSet φ (1 + N * 200) fun v => (VectorFieldJacobian M v)⁻¹ k p := fun k p =>
    ((IsPolynomialOnReducedSet.var (φ := φ) none).mul (rn (IsPolynomialOnReducedSet.det (A := fun v => (VectorFieldJacobian M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [IsPolynomialOnReducedSet.const _, (d i).2.1 j]))).congr fun v _ => inv_entry _ k p
  let δ : UpperTriangleIndex g → SymmetricCoordinateSpace g → SymmetricCoordinateSpace g := fun k v => ∑ p, (VectorFieldJacobian M v)⁻¹ k p • XX M p v
  have fd : ∀ (f : SymmetricCoordinateSpace g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (VectorFieldJacobian M v)⁻¹ k p * fderiv ℂ f v (XX M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (analyticOnNhd_and_pl_fderiv (X := 0) (b' := 0) op an (fun a => (IsPolynomialOnReducedSet.const 0).congr fun _ _ => by simp) pd).1
  choose Ω pΩ hΩ using fun p => (d p).2.2
  refine ⟨Option (N0 g M), inferInstance, φ, psi M, δ, GG M, fun v => (T0 M v)⁻¹, ?_, ?_, e1, fun k v hv => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (VectorFieldJacobian M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v hv i j => ?_⟩, fun v hv => ?_,
    fun i j v hv => ?_, ?_, fun c => ⟨some (.inl c), fun v hv => ⟨inv_ne_zero (T0_ne es hM hv 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact gd.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (step0 bg ?_)
    repeat' first | exact Le.atom hm | exact Le.atom gb | (apply Le.lit; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v hv => (ad v hv).fun_inv (nX v hv), an a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (nX v hv).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, IsPolynomialOnReducedSet φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (XX M p v) := fun p => by
      rcases a with _ | a
      · refine (((rn (analyticOnNhd_and_pl_fderiv op an (d p).1 pd).2).mul ((IsPolynomialOnReducedSet.var none).mul (IsPolynomialOnReducedSet.var none))).neg).congr fun v hv => ?_
        exact (AnalyticAtWithDirDeriv.comp ⟨ad v hv, rfl⟩ (analyticAt_inv (nX v hv)) (hasDerivAt_inv (nX v hv))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (rn ((d p).1 a)).mono (by omega)
    exact ((IsPolynomialOnReducedSet.sum Finset.univ fun p => (pI k p).mul (this p)).mono (b3 (by omega))).congr fun v _ => fd _ k v
  · exact ((IsPolynomialOnReducedSet.sum Finset.univ fun p => (pI k p).mul (rn (pΩ p i j))).mono (b3 (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [hΩ p v hv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have nB := (e3 v hv).2.1
    have h2 := mul_nonsing_inv _ nB.isUnit
    have h3 : (BB M v)⁻¹ᵀ * (BB M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (mm M v)ᵀ = mm M v := by ext i j; simp [mm, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, sym_T]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [GG, fromBlocks_multiply]
    · simpa [GG, fromBlocks_multiply] using nB
  · obtain ⟨k1, k2, k3⟩ := e2 i j v hv
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast b3 (a := 4) (by omega)
    exact ⟨k1, k2.trans this, fun Δ => (k3 Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, k1, k2, k3⟩ := alg g M b gd _ _ (IsPolynomialOnReducedSet.const 1) (pd.mono hNb) nX
      exact ⟨P, k1, up k2, fun v hv => by have := k3 v hv; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, k1, k2, k3⟩ := alg g M b gd _ _ ((IsPolynomialOnReducedSet.var a).mono (by omega)) (IsPolynomialOnReducedSet.const 1) fun _ _ => one_ne_zero
      exact ⟨P, k1, up k2, fun v hv => by have := k3 v hv; simp only [div_one] at this; exact this⟩
  · rw [← ((mom g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

end SiegelEffective.P
