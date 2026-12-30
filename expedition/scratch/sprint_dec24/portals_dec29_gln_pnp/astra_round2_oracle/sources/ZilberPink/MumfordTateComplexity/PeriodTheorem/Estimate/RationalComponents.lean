import ZilberPink.MumfordTateComplexity.PeriodTheorem.LinearFormsAsTraces

set_option autoImplicit false
noncomputable section
namespace MumfordTateComplexity
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem tr_pos {Q P x : Matrix ι ι ℝ} (hQ : Q.PosDef) (hP : P.PosDef) (hx : x ≠ 0) : 0 < (xᵀ * Q * x * P).trace := by
  have := (hP.transpose.kronecker hQ).dotProduct_mulVec_pos (x := x.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc] at this

omit [DecidableEq ι] in
theorem map_mul_qr (f : ℝ →ₗ[ℚ] ℚ) (Y : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) :
    (Y * qr x).map f = Y.map f * x ∧ (qr x * Y).map f = x * Y.map f := by
  have : ∀ (q : ℚ) r, f (q * r) = q * f r := fun q r => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  constructor <;> ext i j <;> simp only [mul_apply, map_apply, qr, map_sum, mul_comm (Y _ _), this, mul_comm (f _)]

theorem mem_rsp_iff_forall_map_mem (U : Submodule ℚ (Matrix ι ι ℚ)) (Y : Matrix ι ι ℝ) :
    Y ∈ matrixRealSpan (U : Set (Matrix ι ι ℚ)) ↔ ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f ∈ U := by
  have e : ∀ (f : ℝ →ₗ[ℚ] ℚ) B, f (qr B * Y).trace = (B * Y.map f).trace := fun f B => by
    rw [← (map_mul_qr f Y B).2]
    simp [Matrix.trace]
  rw [mem_rsp_iff_trace_eq_zero]
  exact ⟨fun h f => (perp_perp U).le fun B hB => by rw [trace_mul_comm, ← e, h B hB, map_zero],
    fun h B hB => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => (e f B).trans (hB _ (h f))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem ext_map {Y Z : Matrix ι ι ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f = Z.map f) : Y = Z :=
  Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f =>
    (map_sub f _ _).trans (sub_eq_zero.2 (congrFun (congrFun (h f) i) j)))

theorem mul_mem_rsp (C : Subalgebra ℚ (Matrix ι ι ℚ)) {Y Z : Matrix ι ι ℝ} (hY : Y ∈ matrixRealSpan (C : Set (Matrix ι ι ℚ)))
    (hZ : Z ∈ matrixRealSpan (C : Set (Matrix ι ι ℚ))) : Y * Z ∈ matrixRealSpan (C : Set (Matrix ι ι ℚ)) := by
  have := Submodule.mul_mem_mul hY hZ
  rw [matrixRealSpan, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, C.mul_mem ha hb, qr_mul a b⟩

theorem Pol.form {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : Pol E J) :
    Jᵀ * qr (zq E) = -(qr (zq E) * J) ∧ (Jᵀ * qr (zq E)).PosDef := by
  have e : ∀ x y, om E (J *ᵥ x) y = x ⬝ᵥ (Jᵀ * qr (zq E)) *ᵥ y := fun x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, om]
    congr 2
  have s : (Jᵀ * qr (zq E))ᵀ = Jᵀ * qr (zq E) := by
    ext i j
    have := h.sym (Pi.single j 1) (Pi.single i 1)
    rw [e, e] at this
    simp only [mulVec_single_one, single_dotProduct, one_mul] at this
    exact this
  refine ⟨?_, .of_dotProduct_mulVec_pos s fun x hx => (h.pos x hx).trans_eq (e x x)⟩
  rw [← s, transpose_mul, transpose_transpose, show (qr (zq E))ᵀ = qr (zq Eᵀ) from rfl, h.skew, intMatrixToRat_neg,
    show qr (-zq E) = -qr (zq E) from map_neg qR (zq E), neg_mul]

abbrev ev (J : Matrix ι ι ℝ) : Subalgebra ℚ (Matrix ι ι ℚ) :=
  Algebra.adjoin ℚ (Set.range fun f : ℝ →ₗ[ℚ] ℚ => J.map f)

theorem mem_ev (J : Matrix ι ι ℝ) : J ∈ matrixRealSpan (ev J : Set (Matrix ι ι ℚ)) :=
  (mem_rsp_iff_forall_map_mem (Subalgebra.toSubmodule (ev J)) J).2 fun f => Algebra.subset_adjoin ⟨f, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem qr_mem {U : Set (Matrix ι ι ℚ)} {x} (h : x ∈ U) : qr x ∈ matrixRealSpan U := Submodule.subset_span ⟨x, h, rfl⟩

theorem en_eq_tran_ev_zero (J : Matrix ι ι ℝ) : RationalEndomorphisms J = bracketTransporter (ev J) {0} := by
  refine Set.ext fun x => ⟨fun h y hy => sub_eq_zero.2 (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_),
    fun h => ext_map fun f => ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact (map_mul_qr f J x).2.symm.trans ((congrArg (Matrix.map · f) h).symm.trans (map_mul_qr f J x).1)
  · rw [(map_mul_qr f J x).1, (map_mul_qr f J x).2]
    exact (sub_eq_zero.1 (h _ (Algebra.subset_adjoin ⟨f, rfl⟩))).symm

theorem nondeg_ev_of_pol {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (pol : Pol E J) : Nondeg (ev J : Set (Matrix ι ι ℚ)) := by
  intro x hx h
  obtain ⟨p1, p2⟩ := pol.form
  obtain ⟨y, hy, e⟩ : ∃ y ∈ ev J, xᵀ * zq E = zq E * y := by
    clear h
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨_, neg_mem (Algebra.subset_adjoin hx), ?_⟩
      obtain ⟨f, rfl⟩ := hx
      have := congrArg (Matrix.map · f) p1
      beta_reduce at this ⊢
      rw [(map_mul_qr f _ _).1, Matrix.map_neg _ (map_neg f), (map_mul_qr f _ _).2] at this
      exact this.trans (mul_neg _ _).symm
    | algebraMap r => exact ⟨_, algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, add_mem hc hd, by rw [transpose_add, add_mul, mul_add, p, q]⟩
    | mul a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, mul_mem hd hc, by rw [transpose_mul, mul_assoc, p, ← mul_assoc, q, mul_assoc]⟩
  have t := (mem_rsp_iff_trace_eq_zero (Subalgebra.toSubmodule (ev J)) _).1 (mul_mem_rsp _ (mem_ev J) (mul_mem_rsp _ (qr_mem hy) (mem_ev J))) x h
  have e' : (qr x)ᵀ * qr (zq E) = qr (zq E) * qr y := (qr_mul _ _).symm.trans ((congrArg qr e).trans (qr_mul _ _))
  have e2 : (qr x)ᵀ * (Jᵀ * qr (zq E)) = -(Jᵀ * qr (zq E) * (J * (qr y * J))) := by
    rw [p1, mul_neg, ← mul_assoc, e', neg_mul, mul_assoc _ J, ← mul_assoc J, pol.sq, neg_one_mul, mul_neg,
      neg_neg, mul_assoc]
  by_contra x0
  have := tr_pos p2 p2.inv fun h : qr x = 0 => x0 (qr_inj (h.trans qR.map_zero.symm))
  rw [e2, trace_mul_comm, neg_mul, mul_neg, mul_assoc _ _ (qr x), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 p2.isUnit), trace_neg, trace_mul_comm, t, neg_zero] at this
  exact this.false

def vL : Matrix ι ι ℝ →ₗ[ℝ] ι × ι → ℝ := ⟨⟨vc, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem through_ev (J : Matrix ι ι ℝ) : (matrixRealSpan (ev J : Set (Matrix ι ι ℚ))).map vL ∈
    Through (bd J) (zv (vc (2 • (1 : Matrix ι ι ℤ)))) := by
  refine ⟨Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_), ?_, _, qr_mem ?_, (intVecCast_vc_eq_vc_cast _).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, z, e0, hz⟩ := clear_den y
    refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
      ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (qr_mem hy)), vc z, ?_⟩)
    rw [intVecCast_vc_eq_vc_cast, ← hz]
    ext p
    change (e : ℝ) * (y p.1 p.2 : ℝ) = ((e * y p.1 p.2 : ℚ) : ℝ)
    simp
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, mul_mem_rsp _ (mem_ev J) hx, (bd_vc J x).symm⟩
  · rw [two_smul, intMatrixToRat_add, intMatrixToRat_one]
    exact add_mem (one_mem _) (one_mem _)

theorem least_ev (J : Matrix ι ι ℝ) {W} (h : W ∈ Through (bd J) (zv (vc (2 • (1 : Matrix ι ι ℤ))))) :
    (matrixRealSpan (ev J : Set (Matrix ι ι ℚ))).map vL ≤ W := by
  obtain ⟨w1, w2, w3⟩ := h
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (Matrix ι ι ℚ), ∀ y, y ∈ U ↔ vc (qr y) ∈ W :=
    ⟨((W.comap vL).restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix, fun _ => Iff.rfl⟩
  have r : W ≤ (matrixRealSpan (U : Set (Matrix ι ι ℚ))).map vL := w1.trans (Submodule.span_le.2 (by
    rintro _ ⟨h, a, rfl⟩
    have e : zv a = _ := intVecCast_vc_eq_vc_cast (of fun i j => a (i, j))
    exact ⟨_, qr_mem ((hU _).2 (e ▸ h)), e.symm⟩))
  have k : ∀ c ∈ ev J, ∀ y ∈ U, c * y ∈ U := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      intro y hy
      obtain ⟨Y, h1, h2⟩ := r (w2 _ ((hU y).1 hy))
      rw [bd_vc] at h2
      obtain rfl : Y = J * qr y := Matrix.ext fun i j => congrFun h2 (i, j)
      exact (map_mul_qr f J y).1 ▸ (mem_rsp_iff_forall_map_mem U _).1 h1 f
    | algebraMap r => exact fun y hy => Algebra.smul_def r y ▸ U.smul_mem r hy
    | add a b _ _ p q => exact fun y hy => add_mul a b y ▸ add_mem (p y hy) (q y hy)
    | mul a b _ _ p q => exact fun y hy => mul_assoc a b y ▸ p _ (q y hy)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [intVecCast_vc_eq_vc_cast] at w3
  have := k y hy _ ((hU _).2 w3)
  rw [two_smul, intMatrixToRat_add, intMatrixToRat_one, ← two_smul ℚ, Matrix.mul_smul, mul_one] at this
  exact (hU y).1 ((U.smul_mem_iff two_ne_zero).1 this)

theorem e2 : E2 := fun _ _ _ _ J pol => ⟨ev J, fun _ hx => hx (lieSubalgebraOfSubalgebra ℚ _ (ev J)) (mem_ev J), en_eq_tran_ev_zero J,
  nondeg_ev_of_pol pol, _, ⟨through_ev J, fun _ => least_ev J⟩, fun x => ⟨fun ⟨y, h, e⟩ =>
    (Matrix.ext fun i j => congrFun e (i, j) : y = x) ▸ h, fun h => ⟨x, h, rfl⟩⟩⟩

end MumfordTateComplexity
