import ZilberPink.Shimura.HermitianDomains.ConvexBall
import ZilberPink.Shimura.HermitianDomains.DerivationExponential
import ZilberPink.Shimura.HermitianDomains.RationalSubspaceSpans
import ZilberPink.Shimura.Counting.Statements
import ZilberPink.Shimura.LieTheory.Statements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ} {D : LieLatticeDatum} {y y' b v : CoordVector D.n ℝ} {w ξ : CoordVector D.n ℂ}

def ccL (n : ℕ) : CoordVector n ℝ →ₗ[ℝ] CoordVector n ℂ := ofRealAm.toLinearMap.compLeft _
theorem c_cc (x : CoordVector n ℝ) : cc x = ccL n x := rfl
theorem adComplex_mulVec_ofReal (x z : CoordVector D.n ℝ) : D.aC x *ᵥ cc z = cc (ad D.L ℝ x *ᵥ z) := by rw [LieLatticeDatum.aC, ad_cc, cc_mul]
theorem c_pts (h : y ∈ D.X) : y ∈ pts D.L := connectedComponentIn_subset _ _ h
theorem c_dom (h : y ∈ D.X) : dom D.L y = D.X := (connectedComponentIn_eq h).symm
theorem mem_cartanComplement_iff (h : y ∈ pts D.L) : b ∈ D.pp y ↔ MemCartanComplement D.L y b :=
  ⟨fun ⟨z, e⟩ => e ▸ Pp_ad_mulVec h z, fun p => ⟨-(ad D.L ℝ y *ᵥ b), by rw [mulVecLin_apply, mulVec_neg, memCartanComplement_iff_ad_ad.1 p, neg_neg]⟩⟩
theorem c_pp' : b ∈ Lie.pp D.L y ↔ MemCartanComplement D.L y b := by
  rw [memCartanComplement_iff_ad_ad, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_eq_zero_iff_neg_eq,
    eq_comm]
theorem c_ball (h : y ∈ pts D.L) : Lie.ball D.L y = bl D.L y := Set.ext fun b => (and_congr_left' c_pp').trans
  (and_congr_right fun p => by
    obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) (p.sym h)
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have := c.pos (1 - id) fun a m => by
        obtain ⟨v, d, k⟩ := c.eig a m
        have := eig_pos (a := 1 - a * a) (cartanForm_posDef h) q (by
          rw [sub_mulVec, pow_two, ← mulVec_mulVec, k, mulVec_smul, k, one_mulVec]; module) d
        change 0 < 1 - a
        nlinarith
      rwa [map_sub, map_one, c.id] at this
    · have l : ∀ (a : ℝ) v, ad D.L ℝ b *ᵥ v = a • v → v ≠ 0 → 0 < 1 - a := fun a v k d =>
        eig_pos (cartanForm_posDef h) q (by rw [sub_mulVec, k, one_mulVec]; module) d
      have := c.pos (1 - id ^ 2) fun a m => by
        obtain ⟨v, d, k⟩ := c.eig a m
        have := mul_pos (l a v k d) (l _ _ (p.eig h k) fun q => d (by rw [← tt h v, q, mulVec_zero]))
        change 0 < 1 - a ^ 2
        nlinarith
      rwa [map_sub, map_one, map_pow, c.id] at this)
theorem c_app {s : ℂ} (e : D.aC y *ᵥ w = s • w) :
    D.pm y *ᵥ w = (2⁻¹ * (I * s - s * s)) • w ∧ D.pl y *ᵥ w = -(2⁻¹ * (I * s + s * s)) • w := by
  simp only [LieLatticeDatum.pm, LieLatticeDatum.pl, neg_mulVec, smul_mulVec, sub_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul]
  constructor <;> module
theorem projPlus_eq_self_of_eigen_I (e : D.aC y *ᵥ w = I • w) : D.pm y *ᵥ w = 0 ∧ D.pl y *ᵥ w = w :=
  ⟨by rw [(c_app e).1, sub_self, mul_zero, zero_smul], by rw [(c_app e).2, I_mul_I]; module⟩
theorem projMinus_eq_self_of_eigen_neg_I (e : D.aC y *ᵥ w = -I • w) : D.pm y *ᵥ w = w := by
  rw [(c_app e).1, neg_mul_neg, mul_neg, I_mul_I]; module
theorem c_plus (p : MemCartanComplement D.L y v) : D.aC y *ᵥ (cc (ad D.L ℝ y *ᵥ v) + I • cc v) = I • (cc (ad D.L ℝ y *ᵥ v) + I • cc v) := by
  rw [mulVec_add, mulVec_smul, adComplex_mulVec_ofReal, adComplex_mulVec_ofReal, memCartanComplement_iff_ad_ad.1 p, smul_add, smul_smul, I_mul_I, c_cc (-v), map_neg, c_cc v]; module
theorem c_xi (p : MemCartanComplement D.L y b) : D.aC y *ᵥ Lie.xi D.L y b = -I • Lie.xi D.L y b := by
  rw [Lie.xi, Lie.br, mulVec_add, mulVec_smul, adComplex_mulVec_ofReal, adComplex_mulVec_ofReal, memCartanComplement_iff_ad_ad.1 p, smul_add, smul_smul, neg_mul, I_mul_I, c_cc (-b), map_neg,
    c_cc b]
  module
theorem c_e2 (e : D.aC y *ᵥ ξ = -I • ξ) : D.e2 ξ *ᵥ cc y = cc y + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ cc y = I • ξ := by rw [ad_alt, show ad D.L ℂ (cc y) *ᵥ ξ = _ from e, neg_smul, neg_neg]
  rw [LieLatticeDatum.e2, add_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this, mulVec_smul, ad_self, one_mulVec]; simp
theorem c_mv {Y : CoordVector D.n ℝ} (h : y ∈ pts D.L) (p : MemCartanComplement D.L y Y) (q : MemCartanComplement D.L y b) (e : ad D.L ℝ Y *ᵥ b = 0) :
    MemCartanComplement D.L (exp (ad D.L ℝ Y) *ᵥ y) b := by
  have k := (p.ex h).2.2.2 b e
  rw [memCartanComplement_iff_ad_ad, ← k, ← (p.ex h).1.br, ← (p.ex h).1.br, memCartanComplement_iff_ad_ad.1 q, mulVec_neg]
theorem c_tr (h : y ∈ pts D.L) (m : b ∈ bl D.L y) : D.aC (ph D.L y b) *ᵥ (cc (ph D.L y b) - (cc y + I • Lie.xi D.L y b)) =
    I • (cc (ph D.L y b) - (cc y + I • Lie.xi D.L y b)) := by
  obtain ⟨Y, p, e, k⟩ := exists_cayleyTransform_eq_exp h m
  have q := c_plus (c_mv h p m.1 k)
  have r := congrArg (ccL _) ((eq_cayleyTransform_iff m).1 (rfl : ph D.L y b = _))
  rw [← e] at q
  rw [show _ - _ = -(cc (ad D.L ℝ (ph D.L y b) *ᵥ b) + I • cc b) from ?_, mulVec_neg, q, smul_neg]
  simp only [sub_mulVec, add_mulVec, one_mulVec, ad_alt b, map_sub, map_add, map_neg] at r
  simp only [Lie.xi, Lie.br, c_cc]
  linear_combination (norm := module) r - I_mul_I • ccL _ (ad D.L ℝ y *ᵥ b)
theorem c_pos {M : SquareMatrix₁₁ n ℝ} (h : M.PosDef) : (M.map ofReal).PosDef := by
  obtain ⟨P, P', -, e, rfl, -⟩ := diag_ex h (T := 1) (by simp)
  have := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 e)
  rw [map_mul, map_one] at this
  convert PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ this)) using 1
  ext i j
  simp [Matrix.mul_apply]
theorem c_blk {Q G G' P : SquareMatrix₁₁ n ℂ} (q : (Q * G').PosDef) (e : G' * G = 1) (i : P * P = P) (s : Pᴴ * Q = Q * P) {u : CoordVector n ℂ}
    (z : (G * P * G' * P) *ᵥ u = 0) : P *ᵥ u = 0 := by_contra fun d => (q.dotProduct_mulVec_pos d).ne' (by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show Pᴴ * (Q * G') * P = Q * G' * (G * P * G' * P) by
    linear_combination (norm := noncomm_ring) s * G' * P - Q * e * P * G' * P, ← mulVec_mulVec, z, mulVec_zero, dotProduct_zero])
theorem c_idem (h : y ∈ pts D.L) : D.pm y * D.pm y = D.pm y := by
  have a : D.aC y * D.aC y ^ 2 = -D.aC y := (pow_succ' _ 2).symm.trans (cube_c h)
  have a' : D.aC y ^ 2 * D.aC y = -D.aC y := (pow_succ _ 2).symm.trans (cube_c h)
  have a2 : D.aC y ^ 2 * D.aC y ^ 2 = -D.aC y ^ 2 := by linear_combination (norm := noncomm_ring) a' * D.aC y
  simp only [LieLatticeDatum.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a, a', a2]
  rw [← pow_two]
  linear_combination (norm := module) (4 : ℂ)⁻¹ • I_mul_I • D.aC y ^ 2
theorem c_det (h : y ∈ pts D.L) (m : b ∈ bl D.L y) :
    (D.pm (ph D.L y b) * D.pm y + (1 - D.pm (ph D.L y b)) * (1 - D.pm y)).det ≠ 0 := by
  obtain ⟨Y, p, k, -⟩ := exists_cayleyTransform_eq_exp h m
  have e := congrArg ofRealHom.mapMatrix (ex_inv (ad D.L ℝ Y))
  have q : (ofRealHom.mapMatrix _).PosDef := c_pos (p.ex h).2.2.1
  have a : D.aC (ph D.L y b) = _ := (ad_cc _).trans (congrArg ofRealHom.mapMatrix (k ▸ (p.ex h).1.ad_eq (ex_inv _) y))
  have s := congrArg ofRealHom.mapMatrix (show (ad D.L ℝ y)ᵀ * qf D.L y = -(qf D.L y * ad D.L ℝ y) by
    rw [qf]
    linear_combination (norm := noncomm_ring) killingFormMatrix D.L ℝ * ad_mul_involution_eq_neg h.1 - killingFormMatrix D.L ℝ * involution_mul_ad_eq_neg h.1 - transpose_ad_mul_killingMatrix (L := D.L) y * tht D.L y)
  have t : ofRealHom.mapMatrix (ad D.L ℝ y) = D.aC y := (ad_cc y).symm
  have t' : ofRealHom.mapMatrix (ad D.L ℝ y)ᵀ = (D.aC y)ᴴ := by rw [← t]; ext i j; simp
  simp only [map_mul, map_one, map_neg, t, t'] at e q a s
  generalize ofRealHom.mapMatrix (exp (ad D.L ℝ Y)) = G at *
  generalize ofRealHom.mapMatrix (exp (-ad D.L ℝ Y)) = G' at *
  generalize ofRealHom.mapMatrix (qf D.L y) = Q at *
  have e' := mul_eq_one_comm.1 e
  have i := c_idem h
  have c : D.pm (ph D.L y b) = G * D.pm y * G' := by
    simp only [LieLatticeDatum.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a]
    congr 2
    linear_combination (norm := noncomm_ring) G * D.aC y * e' * D.aC y * G'
  have r : (D.pm y)ᴴ * Q = Q * D.pm y := by
    have : (D.aC y)ᴴ ^ 2 * Q = Q * D.aC y ^ 2 := by linear_combination (norm := noncomm_ring) (D.aC y)ᴴ * s - s * D.aC y
    simp [LieLatticeDatum.pm, sub_mul, mul_sub, add_mul, s, this]
  rw [c]
  generalize D.pm y = P at *
  intro z
  obtain ⟨u, d, z⟩ := exists_mulVec_eq_zero_iff.2 z
  have z1 := c_blk q e' i r (u := u) (by
    rw [show G * P * G' * P = G * P * G' * (G * P * G' * P + (1 - G * P * G') * (1 - P)) by
      linear_combination (norm := noncomm_ring) G * P * e' * P * G' * (1 - 2 * P) + G * i * G' * (1 - 2 * P), ← mulVec_mulVec, z,
      mulVec_zero])
  have z2 := c_blk q e' (P := 1 - P) (by linear_combination (norm := noncomm_ring) i) (by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, r]; noncomm_ring) (u := u) (by
    rw [add_mulVec, ← mulVec_mulVec, z1, mulVec_zero, zero_add] at z
    rwa [mul_sub G, sub_mul, mul_one, e])
  rw [sub_mulVec, z1, one_mulVec, sub_zero] at z2
  exact d z2
theorem c_co (h : y ∈ pts D.L) (m : b ∈ bl D.L y) : D.co y (ph D.L y b) = Lie.xi D.L y b := by
  have a := (projPlus_eq_self_of_eigen_I (c_tr h m)).1
  have c := (c_app (D := D) (y := ph D.L y b) ((ad_self _).trans (zero_smul ℂ _).symm)).1
  have x := projMinus_eq_self_of_eigen_neg_I (c_xi m.1)
  rw [LieLatticeDatum.co, ← mulVec_smul, show I • _ = (D.pm (ph D.L y b) * D.pm y + (1 - D.pm (ph D.L y b)) * (1 - D.pm y)) *ᵥ Lie.xi D.L y b from ?_,
    mulVec_mulVec, nonsing_inv_mul _ (c_det h m).isUnit, one_mulVec]
  rw [mulVec_sub, mulVec_add, mulVec_smul, c] at a
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), x, one_mulVec, sub_self, mulVec_zero]
  linear_combination (norm := module) -I • a - I_mul_I • D.pm (ph D.L y b) *ᵥ Lie.xi D.L y b
theorem convexBall_relative_mem_nhds (h : y ∈ pts D.L) (m : b ∈ bl D.L y) : {x | MemCartanComplement D.L y x → x ∈ bl D.L y} ∈ 𝓝 b := by
  refine Filter.mem_of_superset ((isCompact_sphere (0 : CoordVector D.n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (qf D.L y * (1 - ad D.L ℝ x)) *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (m.2.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))) fun x a p => ⟨p, .of_dotProduct_mulVec_pos ?_ fun v d => ?_⟩
  · change (qf D.L y * (1 - ad D.L ℝ x))ᵀ = _
    rw [transpose_mul, show (qf D.L y)ᵀ = qf D.L y from (cartanForm_posDef h).1, transpose_sub, transpose_one, sub_mul, p.sym h, mul_sub, one_mul, mul_one]
  · have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
    have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem c_re (y b : CoordVector D.n ℝ) : (fun i => (Lie.xi D.L y b i).re) = b := funext fun i => by simp [Lie.xi, cc]
theorem c_Tr (h : y ∈ D.X) (m : b ∈ bl D.L y) : D.Tr (Lie.xi D.L y b) y (ph D.L y b) :=
  ⟨(c_dom h).le ((dom_eq (c_pts h)).1.ge ⟨b, m, rfl⟩), by rw [c_e2 (c_xi m.1)]; exact (projPlus_eq_self_of_eigen_I (c_tr (c_pts h) m)).2⟩
theorem coe_holds : Lie.DomainChartAgreement := fun _ _ h => ⟨c_dom h, Submodule.ext fun _ => c_pp'.trans (mem_cartanComplement_iff (c_pts h)).symm, fun _ m =>
  ⟨c_co (c_pts h) ((c_ball (c_pts h)).le m), c_Tr h ((c_ball (c_pts h)).le m)⟩⟩

end ShimuraZilberPink.L
