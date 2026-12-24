/- Reading edition
Relates complexified real matrices, conjugation and exponentials of adjoint maps, proves
positivity of the complexified metric, and derives membership in the framework from
eigenvalue torsion or integral congruence conditions.
-/

import P.PureShimura.M.ModularFunctionBoundStatements
import P.PureShimura.M.MatrixExponentialEigenTools
import P.PureShimura.C.CartanInvolutionSl2Decomposition
import P.PureShimura.E.ExponentialAdjointAutomorphisms
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.I.InjectivityOfPowersCongruentToOne

set_option autoImplicit false
noncomputable section
namespace PureShimura2.WellFormed
open Matrix Complex PureShimura2.L
open NormedSpace (exp)
open W (FrameworkConditions realSquareMatrix)
open SubdataAndModularForms (QuadraticFieldExtensionBound domainSeparation hPolar)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
open scoped ComplexOrder

section
variable {n : ℕ} {L : LieLattice2 n} {y : Vec2 n ℝ} {g : SquareMatrix n ℝ}
theorem hInvBound {R : Type} [CommRing R] {g g' : SquareMatrix n R} (h : harm L g) (e : g * g' = 1) (u v : Vec2 n R) :
    (g *ᵥ u) ⬝ᵥ killingMatrix2 L R *ᵥ g *ᵥ v = u ⬝ᵥ killingMatrix2 L R *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.killingMatrix2 e]
abbrev hcLe2 : SquareMatrix n ℝ →+* SquareMatrix n ℂ := ofRealHom.mapMatrix
theorem complexify_injective : Function.Injective (hcLe2 (n := n)) := Matrix.map_injective ofReal_injective
theorem conjTranspose_complexify2 (A : SquareMatrix n ℝ) : (hcLe2 A)ᴴ = hcLe2 Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
theorem map_conj_complexify (A : SquareMatrix n ℝ) : (hcLe2 A).map (starRingEnd ℂ) = hcLe2 A := Matrix.ext fun _ _ => conj_ofReal _
theorem star_mulVec2 (A : SquareMatrix n ℂ) (v : Vec2 n ℂ) : star (A *ᵥ v) = A.map (starRingEnd ℂ) *ᵥ star v := by
  ext i; simp [mulVec, dotProduct]
theorem map_conj_ad (x : Vec2 n ℂ) : (ad L ℂ x).map (starRingEnd ℂ) = ad L ℂ (star x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem real_ceiling_bound {x : Vec2 n ℂ} (h : star x = x) : ∃ a, x = permutationTags a := ⟨fun i => (x i).re, funext fun i => (conj_eq_iff_re.1 (congrFun h i)).symm⟩
theorem complexify_exp_ad (a : Vec2 n ℝ) : hcLe2 (exp (ad L ℝ a)) = exp (ad L ℂ (permutationTags a)) := by
  rw [ad_complexify]; exact matrix_exp_map ofRealHom continuous_ofReal _
theorem preservesLie_complexify (h : harm L g) : harm L (hcLe2 g) := fun x => by
  have e : ∀ a, hcLe2 g * ad L ℂ (permutationTags a) = ad L ℂ (hcLe2 g *ᵥ permutationTags a) * hcLe2 g := fun a => by
    rw [show hcLe2 g *ᵥ permutationTags a = _ from (complexify_mulVec2 g a).symm, ad_complexify, ad_complexify]
    exact (map_mul hcLe2 _ _).symm.trans ((congrArg hcLe2 (h a)).trans (map_mul hcLe2 _ _))
  have : x = permutationTags (fun i => (x i).re) + I • permutationTags fun i => (x i).im := funext fun i => by simp [permutationTags, mul_comm I]
  rw [this, mulVec_add, mulVec_smul, ad_add, ad_add, ad_smul, ad_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem conj_mulVec_star_ad (h : harm L g) (a b : Vec2 n ℂ) : hcLe2 g *ᵥ star (ad L ℂ a *ᵥ b) = ad L ℂ (hcLe2 g *ᵥ star a) *ᵥ hcLe2 g *ᵥ star b := by
  rw [star_mulVec2, map_conj_ad, (preservesLie_complexify h).monoElt]
theorem mulVec_star_mulVec_star_of_involution (e : g * g = 1) (v : Vec2 n ℂ) : hcLe2 g *ᵥ star (hcLe2 g *ᵥ star v) = v := by
  rw [star_mulVec2, map_conj_complexify, star_star, mulVec_mulVec, ← map_mul, e, map_one, one_mulVec]
theorem conj_exp_ad_commute (h : harm L g) {w : Vec2 n ℂ} (e : hcLe2 g *ᵥ star w = w) :
    hcLe2 g * (exp (ad L ℂ w)).map (starRingEnd ℂ) = exp (ad L ℂ w) * hcLe2 g := by
  rw [matrix_exp_map _ continuous_conj, map_conj_ad]
  exact exp_semiconj2 (by rw [preservesLie_complexify h, e])
variable (h : y ∈ periodPoints2 L)
include h
theorem posDef_of_form : (hcLe2 (extendModuli L y)).PosDef := by
  obtain ⟨P, P', -, e, q, -⟩ := exists_simultaneous_diagonalization4 (hodgeMetric_posDef2 h) (T := 1) (by simp)
  rw [q, map_mul, ← conjTranspose_complexify2]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ((IsUnit.of_mul_eq_one_right P e).map hcLe2))
theorem exists_fixed_exp_ad_eigenvalue {c : SquareMatrix n ℂ} (a : harm L c) (d : extendedDegree c) {ψ : ℂ → ℂ} (p : ∀ a ∈ consistentBlockSum c, ∀ b ∈ consistentBlockSum c, ψ (a * b) = ψ a + ψ b) (m : harm L g)
    (e : g * g = 1) (t : ∀ a ∈ consistentBlockSum c, ∃ b, ψ b = star (ψ a) ∧ ∀ v, c *ᵥ v = a • v → c *ᵥ hcLe2 g *ᵥ star v = b • hcLe2 g *ᵥ star v) :
    ∃ Z, hcLe2 g *ᵥ star Z = Z ∧ ∀ a v, c *ᵥ v = a • v → exp (ad L ℂ Z) *ᵥ v = Complex.exp (ψ a) • v := by
  obtain ⟨δ, q⟩ := exists_matrix_apply_eigenvalue c ψ
  obtain ⟨Z, rfl⟩ := exists_ad_of_derivation h (δ := δ) (d _ _ (fun u v => by rw [mulVec_add, ad_add])
    (fun u v => by rw [ad_add]; noncomm_ring) fun s hs x ex => d.ext fun b hb v ev => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, q _ _ ex, q _ _ ev, q (s * b) _ (by
        rw [a.monoElt, ex, ev, ad_smul, smul_mulVec, mulVec_smul, mul_smul]), p s hs b hb, ad_smul, smul_mulVec, mulVec_smul]
      module)
  refine ⟨Z, ad_injective h (mulVec_injective (funext fun v => ?_)), fun s v ev => exp_mulVec_of_eigenvector (q s v ev)⟩
  rw [← mulVec_star_mulVec_star_of_involution e v, ← conj_mulVec_star_ad m]
  refine d (fun v => hcLe2 g *ᵥ star (ad L ℂ Z *ᵥ v)) (fun v => ad L ℂ Z *ᵥ hcLe2 g *ᵥ star v) (fun u v => by
    rw [mulVec_add, star_add, mulVec_add]) (fun u v => by rw [star_add, mulVec_add, mulVec_add]) (fun s hs v ev => ?_) _
  obtain ⟨b, hbEq, hbPreserves⟩ := t s hs
  rw [q _ _ ev, q _ _ (hbPreserves v ev), hbEq, star_smul, mulVec_smul]
theorem exists_real_exp_of_fixed {Z₀ : Vec2 n ℂ} (t : hcLe2 (twistMatrix L y) *ᵥ star Z₀ = Z₀) (f : exp (ad L ℂ Z₀) *ᵥ permutationTags y = permutationTags y) :
    ∃ x, exp (ad L ℂ Z₀) = hcLe2 (exp (ad L ℝ x)) := by
  have m := isAut_involution h.1
  have H : ∀ Z, hcLe2 (twistMatrix L y) *ᵥ star Z = Z → star Z ⬝ᵥ hcLe2 (extendModuli L y) *ᵥ Z = -(Z ⬝ᵥ killingMatrix2 L ℂ *ᵥ Z) := fun Z e => by
    rw [extendModuli, ← involution_transpose_killing h, map_neg, map_mul, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
      show hcLe2 (twistMatrix L y)ᵀ = (hcLe2 (twistMatrix L y))ᵀ from rfl, vecMul_transpose, e, killing_complexify]
    rfl
  obtain ⟨Z, ⟨hOneLeZ2, hFixedEq3, hTwistEq⟩, hMin6⟩ := (is_compact_of_pos_def_form_bound (posDef_of_form h) (-(Z₀ ⬝ᵥ killingMatrix2 L ℂ *ᵥ Z₀)).re (S := {Z | hcLe2 (twistMatrix L y) *ᵥ star Z = Z ∧
      exp (ad L ℂ Z) = exp (ad L ℂ Z₀) ∧ Z ⬝ᵥ killingMatrix2 L ℂ *ᵥ Z = Z₀ ⬝ᵥ killingMatrix2 L ℂ *ᵥ Z₀})
    ((isClosed_eq (continuous_const.matrix_mulVec continuous_star) continuous_id).inter ((isClosed_eq
      (continuous_exp2.comp (adLinear L ℂ).continuous_of_finiteDimensional) continuous_const).inter (isClosed_eq
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)) continuous_const)))
    fun Z z => by rw [H Z z.1, z.2.2]).exists_isMinOn ⟨Z₀, t, rfl, rfl⟩ (f := fun Z => (permutationTags y ⬝ᵥ killingMatrix2 L ℂ *ᵥ Z).re)
    (continuous_re.comp (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id))).continuousOn
  obtain ⟨w, hw⟩ : ∃ w, w = ad L ℂ Z *ᵥ permutationTags y := ⟨_, rfl⟩
  have hStarWFixed : hcLe2 (twistMatrix L y) *ᵥ star w = w := by
    rw [hw, conj_mulVec_star_ad m, hOneLeZ2, show star (permutationTags y) = permutationTags y from funext fun _ => conj_ofReal _,
      show hcLe2 _ *ᵥ permutationTags y = _ from (complexify_mulVec2 _ y).symm, involution_mulVec_self]
  have hExpAdZFixesW : exp (ad L ℂ Z) *ᵥ w = w := by
    rw [hw, (exp_ad_intertwines_ad Z).monoElt, exp_mulVec_of_eigenvector (a := 0) (by rw [ad_mulVec_self, zero_smul]), hFixedEq3, f, Complex.exp_zero, one_smul]
  have := linear_comm_eq_zero_of_exp_minimum (ad L ℂ w) 0 1 ⟨⟨fun M => (permutationTags y ⬝ᵥ killingMatrix2 L ℂ *ᵥ M *ᵥ Z).re, fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, add_re]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_re, RingHom.id_apply]⟩ fun s => by
    rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← coe_smul, ← ad_smul]
    have i := exp_mul_exp_neg (ad L ℂ ((s : ℂ) • w))
    have a := exp_ad_intertwines_ad (L := L) ((s : ℂ) • w)
    refine (congrArg (fun v => (permutationTags y ⬝ᵥ killingMatrix2 L ℂ *ᵥ v).re) (one_mulVec Z)).trans_le (hMin6 ⟨?_, ?_, (hInvBound a i _ _).trans hTwistEq⟩)
    · rw [star_mulVec2, mulVec_mulVec, conj_exp_ad_commute m (by rw [star_smul, mulVec_smul, hStarWFixed]; simp), ← mulVec_mulVec, hOneLeZ2]
    · rw [← mul_one (exp (ad L ℂ (_ *ᵥ Z))), ← i, ← mul_assoc, ← exp_semiconj2 (a Z), ← exp_semiconj2 (g := exp (ad L ℂ Z))
        (A := ad L ℂ ((s : ℂ) • w)) (by rw [exp_ad_intertwines_ad Z, mulVec_smul, hExpAdZFixesW]), mul_assoc, i, mul_one, hFixedEq3]
  have hwZero : w = 0 := by_contra fun o => by
    have p := (pos_iff.1 ((posDef_of_form h).dotProduct_mulVec_pos o)).1
    change (permutationTags y ⬝ᵥ killingMatrix2 L ℂ *ᵥ _ *ᵥ Z).re = 0 at this
    rw [mul_one, mul_zero, add_zero, ad_mul_vec_antisymm, mulVec_neg, dotProduct_neg, ← killing_ad_mulVec_left, ← hw] at this
    rw [H w hStarWFixed, neg_re, this] at p
    simp at p
  have hZFixed : hcLe2 (twistMatrix L y) *ᵥ Z = Z := by
    have : hcLe2 (ad L ℝ y) *ᵥ Z = 0 := by rw [show hcLe2 _ = _ from (ad_complexify y).symm, ad_mul_vec_antisymm, ← hw, hwZero, neg_zero]
    simp only [twistMatrix, two_smul, sq, map_add, map_mul, map_one, add_mulVec, one_mulVec, ← mulVec_mulVec, this, mulVec_zero, add_zero]
  obtain ⟨x, rfl⟩ := real_ceiling_bound (x := Z) (by have := mulVec_star_mulVec_star_of_involution (involution_mul_self h.1) (star Z); rwa [star_star, hZFixed, hOneLeZ2, eq_comm] at this)
  exact ⟨x, hFixedEq3.symm.trans (complexify_exp_ad x).symm⟩
end

variable {D : Datum2} (gp : QuadraticFieldExtensionBound) {x x' : Vec2 D.n ℝ} {g : SquareMatrix D.n ℝ}
theorem point2 (h : x ∈ D.X) : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h
theorem domainPair_eq_neg (x v : Vec2 D.n ℝ) : hPolar D x v = -(v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ twistMatrix D.L x *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem eq_zero_of_domainPair_nonpos (h : x ∈ D.X) {v : Vec2 D.n ℝ} (l : hPolar D x v ≤ 0) : v = 0 :=
  by_contra fun o => ((hodgeMetric_posDef2 (point2 h)).dotProduct_mulVec_pos o).not_ge l
theorem familySize_mul {g' : SquareMatrix D.n ℝ} (a : hasFamilySizeWithAdvice D g) (b : hasFamilySizeWithAdvice D g') : hasFamilySizeWithAdvice D (g * g') :=
  ⟨⟨det_mul g g' ▸ a.1.1.mul b.1.1, harm.mul a.1.2 b.1.2⟩, fun y m => mulVec_mulVec y g g' ▸ a.2 _ (b.2 _ m)⟩
theorem involution_exp_ad_mulVec (h : x ∈ D.X) {v : Vec2 D.n ℝ} (p : v ∈ D.pp x) : twistMatrix D.L x *ᵥ exp (ad D.L ℝ v) *ᵥ x = exp (-ad D.L ℝ v) *ᵥ x := by
  obtain ⟨w, rfl⟩ := p
  rw [mulVecLin_apply, mulVec_mulVec, exp_semiconj2 (((isOdd_ad_self (point2 h) w).lower_left_trace_eq_zero (point2 h)).trans (neg_mul _ _).symm), ← mulVec_mulVec, involution_mulVec_self]
include gp
theorem involution_mem (h : x ∈ D.X) : hasFamilySizeWithAdvice D (twistMatrix D.L x) := ⟨⟨isUnit_det_of_right_inverse (involution_mul_self (point2 h).1), isAut_involution (point2 h).1⟩, fun z m => by
  obtain ⟨v, p, rfl, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 z m
  rw [involution_exp_ad_mulVec h p, ← ad_neg]; exact exp_ad_mem_hermitianDomain _ h⟩
theorem perm_apply_eq_of_fixes_torsion (h : x ∈ D.X) (h' : x' ∈ D.X) (e : twistMatrix D.L x *ᵥ x' = x') : x' = x := by
  obtain ⟨_, ⟨w, rfl⟩, q, u⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  rw [q, cellsFromWires ((u _ (involution_mem gp h) e involution_mulVec_self).symm.trans (isOdd_ad_self (point2 h) w)), ad_zero, NormedSpace.exp_zero, one_mulVec]
theorem mid (h : x ∈ D.X) (h' : x' ∈ D.X) : ∃ v, x' = exp (ad D.L ℝ v) *ᵥ exp (ad D.L ℝ v) *ᵥ x ∧
    hPolar D x (exp (ad D.L ℝ v) *ᵥ x) = -(x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x') := by
  obtain ⟨v, p, q, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  have e : x' = exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ x := by
    rw [mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_add, ← add_smul, q]; norm_num
  refine ⟨_, e, ?_⟩
  rw [domainPair_eq_neg, involution_exp_ad_mulVec h (Submodule.smul_mem _ _ p), ← hInvBound (exp_ad_intertwines_ad ((2⁻¹ : ℝ) • v)) (exp_mul_exp_neg _), ← e, mulVec_mulVec x, exp_mul_exp_neg,
    one_mulVec, killing_symm]
theorem sector_and_auxiliary_inputs (h : x ∈ D.X) (h' : x' ∈ D.X) (l : (x - x') ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (x - x') ≤ 0) : x = x' := by
  obtain ⟨v, e, q⟩ := mid gp h h'
  have k := hInvBound (exp_ad_intertwines_ad (L := D.L) v) (exp_mul_exp_neg _)
  have k1_2 := k x x
  have hm : exp (ad D.L ℝ v) *ᵥ x ∈ D.X := exp_ad_mem_hermitianDomain v h
  generalize hm' : exp (ad D.L ℝ v) *ᵥ x = m at *
  have hFixY5 := k m m
  have hPairSelf := hInvBound (isAut_involution (point2 h).1) (involution_mul_self (point2 h).1) m m
  rw [← e] at hFixY5
  rw [domainPair_eq_neg] at q
  have := perm_apply_eq_of_fixes_torsion gp h hm (sub_eq_zero.1 (eq_zero_of_domainPair_nonpos h (by
    simp only [domainPair_eq_neg, mulVec_sub, sub_dotProduct, dotProduct_sub, encoding_of_combined_input (point2 h)] at l ⊢
    linarith [killing_symm (L := D.L) x x', killing_symm (L := D.L) m (twistMatrix D.L x *ᵥ m)])))
  rw [e, this, hm', this]

theorem norm2 {P : Set (SquareMatrix D.n ℝ)} (cl : IsClosed P) (powAct : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (a : hasFamilySizeWithAdvice D g) (hInvFamily2 : hasFamilySizeWithAdvice D g⁻¹)
    (m : g ∈ P) : ∃ c ∈ P, ∃ c', hasFamilySizeWithAdvice D c ∧ c * c' = 1 ∧ (c ∈ FrameworkConditions D → g ∈ FrameworkConditions D) ∧
      c * (twistMatrix D.L D.y₀ * c' * twistMatrix D.L D.y₀) = twistMatrix D.L D.y₀ * c' * twistMatrix D.L D.y₀ * c := by
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨g1, g2, hGroupPair, -, hComp11⟩ := gp D
  obtain ⟨hComp11, -, hExistsV, -⟩ := hComp11 _ h
  obtain ⟨v, -, q, -⟩ := hExistsV _ (a.2 _ h)
  obtain ⟨k, hk⟩ : ∃ k, k = exp (-ad D.L ℝ v) * g := ⟨_, rfl⟩
  have hExpAdVMulK : exp (ad D.L ℝ v) * k = g := by rw [hk, ← mul_assoc, exp_mul_exp_neg, one_mul]
  have k1_2 : hasFamilySizeWithAdvice D k := hk ▸ familySize_mul (ad_neg (L := D.L) v ▸ exp_ad_preserves_domain D _) a
  have hFixY5 : k *ᵥ D.y₀ = D.y₀ := by rw [hk, ← mulVec_mulVec, q, mulVec_mulVec, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec]
  let l : SquareMatrix D.n ℝ →ₗ[ℝ] ℝ := ⟨⟨fun M => -(D.y₀ ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ M *ᵥ D.y₀), fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, neg_add]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_neg, RingHom.id_apply]⟩
  have hContinuousQuadratic : Continuous (domainSeparation D D.y₀) := (continuous_sub_right _).dotProduct (continuous_const.matrix_mulVec (continuous_sub_right _))
  obtain ⟨R, hR⟩ := (hCompact2 (hodgeMetric_posDef2 D.mem) (l g) (S := {u | hPolar D D.y₀ u ≤ l g}) (isClosed_le (continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id)) continuous_const) fun _ => id).bddAbove_image hContinuousQuadratic.continuousOn
  obtain ⟨R', hR'⟩ := (hComp11 R).bddAbove_image (f := fun u => domainSeparation D D.y₀ (u *ᵥ u *ᵥ D.y₀))
    (hContinuousQuadratic.comp (continuous_id.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))).continuousOn
  have hContinuousLMulK : Continuous fun s => l (s * k) := l.continuous_of_finiteDimensional.comp (continuous_mul_const k)
  obtain ⟨s, ⟨s1, s2, hLenLe3⟩, hMin6⟩ := ((hComp11 R').of_isClosed_subset (t := {s | s ∈ FrameworkConditions D ∧ s * k ∈ P ∧ l (s * k) ≤ l g})
    (g1.inter ((cl.preimage (continuous_mul_const k)).inter (isClosed_le hContinuousLMulK continuous_const))) fun s ⟨s1, _, hLenLe3⟩ => ⟨s1, by
      obtain ⟨u, e, q⟩ := mid gp h ((hGroupPair s s1).1.2 _ h)
      change -(_ ⬝ᵥ _ *ᵥ _ *ᵥ _) ≤ _ at hLenLe3
      rw [← mulVec_mulVec D.y₀ s, hFixY5, ← q] at hLenLe3
      rw [e]; exact hR' ⟨_, ⟨g2 u, hR ⟨_, hLenLe3, rfl⟩⟩, rfl⟩⟩).exists_isMinOn ⟨_, g2 v, hExpAdVMulK.symm ▸ m, hExpAdVMulK.symm ▸ le_rfl⟩ hContinuousLMulK.continuousOn
  obtain ⟨r1, r2, -⟩ := hGroupPair s s1
  have c1 := familySize_mul r1 k1_2
  have c2 := familySize_mul (familySize_mul hInvFamily2 (exp_ad_preserves_domain D v)) (hGroupPair _ r2).1
  have hProductEqOne : s * k * (g⁻¹ * exp (ad D.L ℝ v) * s⁻¹) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ r1.1.1, mul_assoc, hExpAdVMulK, nonsing_inv_mul _ a.1.1])
  refine ⟨_, s2, _, c1, hProductEqOne, fun o => ?_, ?_⟩
  · rw [← hExpAdVMulK, ← nonsing_inv_mul_cancel_left s k r1.1.1]
    exact (hGroupPair _ (g2 v)).2.2 _ ((hGroupPair _ r2).2.2 _ o)
  have cr : ∀ w, l (ad D.L ℝ w * (s * k) + s * k * -ad D.L ℝ w) = 0 := fun w => linear_comm_eq_zero_of_exp_minimum _ _ _ l fun t => by
    rw [smul_neg, ← ad_smul]
    have p := powAct _ s2 _ _ (exp_mul_exp_neg (ad D.L ℝ (t • w)))
    rw [← ad_neg, mul_assoc, mul_assoc, exp_semiconj2 (k1_2.1.2 _), ← mul_assoc, ← mul_assoc] at p ⊢
    exact (le_total _ (l g)).elim (fun o => hMin6 ⟨(hGroupPair _ ((hGroupPair _ (g2 _)).2.2 _ s1)).2.2 _ (g2 _), p, o⟩) hLenLe3.trans
  clear * - cr c1 c2 hProductEqOne gp h
  generalize s * k = c, g⁻¹ * exp (ad D.L ℝ v) * s⁻¹ = c' at *
  have t1 := involution_mem gp h
  have t2 := involution_mul_self D.mem.1
  have hMulRevEqOne := mul_eq_one_comm.1 hProductEqOne
  have z : ad D.L ℝ D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = 0 := eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun w => by
    have e : -(D.y₀ ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (ad D.L ℝ w * c + c * -ad D.L ℝ w) *ᵥ D.y₀) = 0 := cr w
    have e1 := hInvBound c1.1.2 hProductEqOne (c' *ᵥ D.y₀) (ad D.L ℝ w *ᵥ D.y₀)
    have e2 := killing_ad_mulVec_left (L := D.L) D.y₀ w (c *ᵥ D.y₀ + c' *ᵥ D.y₀)
    rw [mulVec_mulVec D.y₀ c c', hProductEqOne, one_mulVec, killing_symm (c' *ᵥ _)] at e1
    rw [ad_mul_vec_antisymm, neg_dotProduct, mulVec_add (killingMatrix2 _ _), dotProduct_add, killing_ad_mulVec_left w D.y₀ (c *ᵥ _)] at e2
    rw [mul_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_neg, dotProduct_add,
      dotProduct_neg] at e
    rw [dotProduct_comm]; linarith)
  have hOneLeZ2 : twistMatrix D.L D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = c *ᵥ D.y₀ + c' *ᵥ D.y₀ := by
    rw [twistMatrix, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero, one_mulVec]
  have hFixedEq3 := sector_and_auxiliary_inputs gp (c1.2 _ h) (t1.2 _ (c2.2 _ h)) (by
    have e : 0 ≤ hPolar D D.y₀ (c *ᵥ D.y₀ - twistMatrix D.L D.y₀ *ᵥ c' *ᵥ D.y₀) := (hodgeMetric_posDef2 D.mem).posSemidef.dotProduct_mulVec_nonneg _
    rw [mulVec_add] at hOneLeZ2
    rwa [domainPair_eq_neg, mulVec_sub (twistMatrix _ _), encoding_of_combined_input D.mem, sub_eq_sub_iff_add_eq_add.2 hOneLeZ2, neg_nonneg] at e)
  have hTwistEq := congrArg (twistMatrix D.L) hFixedEq3
  rw [harm.twistMatrix c1.1.2 hProductEqOne, harm.twistMatrix t1.1.2 t2, harm.twistMatrix c2.1.2 hMulRevEqOne] at hTwistEq
  linear_combination (norm := noncomm_ring) hTwistEq * twistMatrix D.L D.y₀ + twistMatrix D.L D.y₀ * c' * twistMatrix D.L D.y₀ * c * t2

theorem fixed_of_congr_three (T : Subgroup ℂˣ) (hT : ∀ u ∈ T, ∀ d, 0 < d → u ^ d = 1 → u = 1) {P : Set (SquareMatrix D.n ℝ)} (cl : IsClosed P)
    (powAct : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (ev : ∀ c ∈ P, ∀ a ∈ consistentBlockSum (hcLe2 c), ∃ u ∈ T, ↑u = a) (a : hasFamilySizeWithAdvice D g)
    (hInvFamily2 : hasFamilySizeWithAdvice D g⁻¹) (m : g ∈ P) : g ∈ FrameworkConditions D := by
  obtain ⟨c, m, c', r, i, o, k⟩ := norm2 gp cl powAct a hInvFamily2 m
  have t1 := isAut_involution D.mem.1
  have t2 := involution_mul_self D.mem.1
  obtain ⟨n1, d⟩ := eigen_star_and_extendedDegree (posDef_of_form D.mem) (c := hcLe2 c) (c' := hcLe2 (twistMatrix D.L D.y₀ * c' * twistMatrix D.L D.y₀)) (by
    rw [conjTranspose_complexify2, ← map_mul, ← map_mul, extendModuli]
    congr 1
    linear_combination (norm := noncomm_ring) killingMatrix2 D.L ℝ * t2 * c' * twistMatrix D.L D.y₀ + cᵀ * killingMatrix2 D.L ℝ * i * twistMatrix D.L D.y₀ -
      harm.killingMatrix2 r.1.2 i * c' * twistMatrix D.L D.y₀) (by rw [← map_mul, k, map_mul _ _ c])
  obtain ⟨φ, hφ⟩ := exists_log_hom_on_finite T hT (eigenvalues_finite (hcLe2 c)) (ev c m)
  have z : ∀ a ∈ consistentBlockSum (hcLe2 c), a ≠ 0 := fun a ha => (hφ a ha).1 ▸ exp_ne_zero _
  have hLogNormMul : ∀ a ∈ consistentBlockSum (hcLe2 c), ∀ b ∈ consistentBlockSum (hcLe2 c), (Real.log ‖a * b‖ : ℂ) = Real.log ‖a‖ + Real.log ‖b‖ := fun a ha b hb => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (z a ha)) (norm_ne_zero_iff.2 (z b hb)), ofReal_add]
  have st : ∀ (a : ℂ) v, hcLe2 c *ᵥ v = a • v → hcLe2 c *ᵥ star v = star a • star v := fun a v e => by
    rw [← star_smul, ← e, star_mulVec2, map_conj_complexify]
  obtain ⟨A, a1, a2⟩ := exists_fixed_exp_ad_eigenvalue D.mem (preservesLie_complexify r.1.2) d (ψ := fun a => Real.log ‖a‖) hLogNormMul (g := 1) (fun x => by simp) (mul_one _) fun a _ =>
    ⟨star a, by rw [norm_star]; exact (conj_ofReal _).symm, fun v e => by rw [map_one, one_mulVec, st a v e]⟩
  obtain ⟨Z, hOneLeZ2, hFixedEq3⟩ := exists_fixed_exp_ad_eigenvalue D.mem (preservesLie_complexify r.1.2) d (ψ := fun a => φ a - Real.log ‖a‖) (fun a ha b hb => by
    rw [(hφ a ha).2.2 b hb, hLogNormMul a ha b hb]; ring) t1 t2 fun a ha => ⟨a⁻¹, by
      have : Real.log ‖a‖ = (φ a).re := by rw [← Real.log_exp (φ a).re, ← norm_exp, (hφ a ha).1]
      rw [(hφ a ha).2.1, norm_inv, Real.log_inv, this]
      apply Complex.ext <;> simp, fun v e => by
      have := congrArg (hcLe2 (c * twistMatrix D.L D.y₀) *ᵥ ·) (n1 _ _ (st a v e))
      simp only [mulVec_mulVec, ← map_mul, star_star, mulVec_smul] at this ⊢
      rw [show c * twistMatrix D.L D.y₀ * (twistMatrix D.L D.y₀ * c' * twistMatrix D.L D.y₀) = twistMatrix D.L D.y₀ by
        linear_combination (norm := noncomm_ring) c * t2 * c' * twistMatrix D.L D.y₀ + i * twistMatrix D.L D.y₀] at this
      rw [this, inv_smul_smul₀ (z a ha)]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨A, rfl⟩ := real_ceiling_bound a1
  have e : hcLe2 c = hcLe2 (exp (ad D.L ℝ A)) * exp (ad D.L ℂ Z) := d.ext fun a ha v ev => by
    rw [← mulVec_mulVec, hFixedEq3 a v ev, mulVec_smul, complexify_exp_ad, a2 a v ev, smul_smul, ← Complex.exp_add, sub_add_cancel, (hφ a ha).1, ev]
  have e' : exp (ad D.L ℂ Z) = hcLe2 (exp (-ad D.L ℝ A) * c) := by
    rw [map_mul, e, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 (exp_mul_exp_neg (ad D.L ℝ A)), map_one, one_mul]
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have cm := conj_exp_ad_commute t1 hOneLeZ2
  rw [e', map_conj_complexify, ← map_mul, ← map_mul] at cm
  obtain ⟨x, hx⟩ := exists_real_exp_of_fixed D.mem hOneLeZ2 (e' ▸ (complexify_mulVec2 _ _).symm.trans (congrArg permutationTags (perm_apply_eq_of_fixes_torsion gp h
    ((familySize_mul (ad_neg (L := D.L) A ▸ exp_ad_preserves_domain D _) r).2 _ h) (by rw [mulVec_mulVec, complexify_injective cm, ← mulVec_mulVec, involution_mulVec_self]))))
  rw [hx, ← map_mul] at e
  exact o (complexify_injective e ▸ ((gp D).2.2.1 _ ((gp D).2.1 A)).2.2 _ ((gp D).2.1 x))

theorem mem_framework_of_integral_congruence {α : SquareMatrix D.n ℚ} {q : ℕ} (i : D.EquivariantBasisChanges D α) (c : q.Coprime 3) (h : IsIntegral ℤ (((q : ℚ) / 3) • (α - 1))) :
    realSquareMatrix α ∈ FrameworkConditions D := by
  obtain ⟨p, p1, p2⟩ := h
  have hOneAddThreeMulNeZero : ∀ b : ℂ, IsIntegral ℤ b → 1 + 3 * b ≠ 0 := fun b hb => by
    simpa using (scaleFactor5.PowerInjectivity.isUnit_natCast_add_three_mul 1 (by norm_num) b hb).ne_zero
  have hThreeIntegral : IsIntegral ℤ (3 : ℂ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 3)
  let T : Subgroup ℂˣ := {
    carrier := {u | ∃ a b : ℂ, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ u * (1 + 3 * b) = 1 + 3 * a}
    one_mem' := ⟨0, 0, isIntegral_zero, isIntegral_zero, one_mul _⟩
    mul_mem' := fun {u v} ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨_, _, (ha.add ha').add (hThreeIntegral.mul (ha.mul ha')),
      (hb.add hb').add (hThreeIntegral.mul (hb.mul hb')), by
        rw [Units.val_mul]; linear_combination (v * (1 + 3 * b')) * e + (1 + 3 * a) * e'⟩
    inv_mem' := fun ⟨a, b, ha, hb, e⟩ => ⟨b, a, hb, ha, by rw [← e, Units.inv_mul_cancel_left]⟩ }
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q ^ 2 = 1 + 3 * m := ⟨q ^ 2 / 3, by
    have := (Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd).1 c
    have : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have : q ^ 2 % 3 = 1 := by rcases this with h | h <;> simp [Nat.pow_mod, h]
    omega⟩
  have hm' : (q : ℂ) ^ 2 = 1 + 3 * m := by exact_mod_cast hm
  have r : hasFamilySizeWithAdvice D (realSquareMatrix α) := ⟨⟨by
    have : α.det ≠ 0 := ((isUnit_iff_isUnit_det α).1 (linearIndependent_rows_iff_isUnit.1 (by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      exact i.1.symm.trans (rank_eq_finrank_span_row α)))).ne_zero
    exact IsUnit.mk0 _ fun z => this (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det α).trans z)), realMatrix_mul_ad_eq_ad_mul i.2.2⟩, i.2.2.2⟩
  refine fixed_of_congr_three gp T (fun u ⟨a, b, ha, hb, e⟩ d d0 o => ?_) (P := {c | Polynomial.aeval (((q : ℝ) / 3) • (c - 1)) p = 0})
    (isClosed_eq (p.continuous_aeval.comp ((continuous_sub_right 1).const_smul ((q : ℝ) / 3))) continuous_const)
    (fun c (hc : _ = _) u u' e => ?_) (fun c (hc : _ = _) a ⟨v, z, e⟩ => ?_) r (EntrywiseAnalyticAt.P.inv_of_admissible r) ?_
  · obtain rfl := scaleFactor5.PowerInjectivity.affine_pow_injective d d0 a b ha hb (by rw [← e, mul_pow, ← Units.val_pow_eq_pow_val, o, Units.val_one, one_mul])
    exact Units.ext (mul_right_cancel₀ (hOneAddThreeMulNeZero a ha) (e.trans (one_mul _).symm))
  · have e' := mul_eq_one_comm.1 e
    let f : SquareMatrix D.n ℝ →+* SquareMatrix D.n ℝ := ⟨⟨⟨fun A => u * A * u', by rw [mul_one, e]⟩, fun A B => by
      linear_combination (norm := noncomm_ring) -u * A * e' * B * u'⟩, by simp, fun A B => by noncomm_ring⟩
    have := Polynomial.aeval_algHom_apply f.toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) ?_) this
    change _ = u * _ * u'
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, e]
  · have := Polynomial.aeval_algHom_apply (hcLe2 (n := D.n)).toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    have e2 := aeval_mulVec_of_eigenvector (c := hcLe2 (((q : ℝ) / 3) • (c - 1))) (a := q / 3 * (a - 1)) (v := v) (by
      rw [show hcLe2 (((q : ℝ) / 3) • (c - 1)) = ((q : ℂ) / 3) • hcLe2 (c - 1) from Matrix.ext fun _ _ => by simp, map_sub, map_one,
        smul_mulVec, sub_mulVec, one_mulVec, e, mul_smul, sub_smul, one_smul]) p
    have b : IsIntegral ℤ ((q : ℂ) / 3 * (a - 1)) := ⟨p, p1, (smul_eq_zero.1 (e2.symm.trans
      ((congrArg (· *ᵥ v) this).trans (zero_mulVec v)))).resolve_right z⟩
    have b' := (isIntegral_natCast (R := ℤ) (B := ℂ) m).add ((isIntegral_natCast q).mul b)
    have hMulOneAddThree : a * (1 + 3 * m) = 1 + 3 * (m + q * (q / 3 * (a - 1))) := by linear_combination (1 - a) * hm'
    exact ⟨Units.mk0 a (left_ne_zero_of_mul (hMulOneAddThree ▸ hOneAddThreeMulNeZero _ b')), ⟨_, _, b', isIntegral_natCast m, hMulOneAddThree⟩, rfl⟩
  · have := Polynomial.aeval_algHom_apply (Rat.castHom ℝ).mapMatrix.toIntAlgHom (((q : ℚ) / 3) • (α - 1)) p
    rw [(Polynomial.aeval_def _ p).trans p2, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) (Matrix.ext fun i j => ?_)) this
    by_cases h : i = j <;> simp [realSquareMatrix, h]

theorem period_setup_exists : SubdataAndModularForms.CongruenceZariskiDensity := fun _ _ _ i c h _ _ w => w _ (mem_framework_of_integral_congruence gp i c h)
theorem inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists ∧ SubdataAndModularForms.BoundedThetaSetupExists := ⟨fun _ _ _ _ => mem_framework_of_integral_congruence gp, fun D α q _ _ i c h => mem_framework_of_integral_congruence gp i c (by
  choose k hk using h
  have := (Algebra.IsIntegral.isIntegral (R := ℤ) (of fun i j => ((α - 1) i j / 3).num * k i j : SquareMatrix D.n ℤ)).map
    (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
  convert this using 1
  ext i j
  have e := Rat.mul_den_eq_num ((α - 1) i j / 3)
  have e' : (q : ℚ) = _ * _ := (congrArg Nat.cast (hk i j)).trans (Nat.cast_mul _ _)
  change _ * _ = ((_ * _ : ℤ) : ℚ)
  push_cast
  rw [← e]
  linear_combination (α - 1) i j / 3 * e')⟩
end PureShimura2.WellFormed
