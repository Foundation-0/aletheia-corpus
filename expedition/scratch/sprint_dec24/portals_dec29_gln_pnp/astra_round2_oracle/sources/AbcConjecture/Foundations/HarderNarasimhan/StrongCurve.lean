module

public import AbcConjecture.Foundations.HarderNarasimhan.HarderNarasimhanCurves
public import AbcConjecture.Foundations.HarderNarasimhan.FiberContinuity
import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve.Approximants

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev StrongCurve₂ (M : FiniteLengthSystem.{0} K) := CurveFiltration (Lev.frob K p) M
def hC (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M) : StrongCurve₂ p M :=
  haveI : Nonempty (StrongCurve₂ p M) := ⟨0⟩
  limUnder atTop fun f => ((Lev.frob K p).Q f)⁻¹ • (levData (Lev.frob K p) N z f).hn.toStrongCurve (Lev.frob K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → FiberFiltration M)
omit [Infinite K] in
private theorem tendsto_frobenius_roundedLabel (v : OnePoint K) : Tendsto (StrongCurve.lab (Lev.frob K p) · (z v)) atTop (𝓝 (z v)) :=
  StrongCurve.tendsto_levelRoundedLabel _ (Fact.out : p.Prime).one_lt _
theorem tendsto_hC : Tendsto (fun f => ((Lev.frob K p).Q f)⁻¹ •
    (levData (Lev.frob K p) N z f).hn.toStrongCurve (Lev.frob K p) f) atTop (𝓝 (hC p N z)) :=
  haveI := Fil.complete (L := Cv (Lev.frob K p) M)
  haveI : Nonempty (StrongCurve₂ p M) := ⟨0⟩
  (HarderNarasimhan.StrongCurve.cauchySeq_of_isHarderNarasimhan (StrongCurve.isHarderNarasimhan_approximant _ N z) fun v _ => tendsto_frobenius_roundedLabel p z v).tendsto_limUnder
theorem hC_fib (s : OnePoint K) : (hC p N z).fib s = hInf p N z s := by
  have lip := Fil.mapVal_lip (Cv.ev (Λ := Lev.frob K p) (M := M) s) (Cv.val_ev s) (Cv.top_ev s)
  exact tendsto_nhds_unique (((lip.continuous.tendsto _).comp (tendsto_hC p N z)).congr fun f =>
    StrongCurve.app_fib _ N z f s) (tendsto_hLev p N z s)
theorem isHarderNarasimhan_strongCurve : CurveFiltration.IsHarderNarasimhan₂ N z (hC p N z) :=
  HarderNarasimhan.StrongCurve.isHarderNarasimhan_of_tendsto (StrongCurve.isHarderNarasimhan_approximant _ N z) (fun v _ => tendsto_frobenius_roundedLabel p z v) (tendsto_hC p N z)
theorem nrm_hC (s : OnePoint K) : nrm (hC p N z) = nrm (hInf p N z s) := by rw [← hC_fib, CurveFiltration.nrm_fib]
theorem hC_pair [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    hC p {a, b} z = CurveFiltration.cst _ (z a ⊞₂ z b) :=
  CurveFiltration.ext_fib _ _ fun s => by rw [hC_fib, hInf_pair p z s h, CurveFiltration.cst_fib]
theorem two_nodes {a b : OnePoint K} (h : a ≠ b) (x y : FiberFiltration M) {ξ : StrongCurve₂ p M} (hξ : ξ.HasFiniteCurveDegree) :
    CurveFiltration.con a x ξ + CurveFiltration.con b y ξ - ξ.dg ≤ ip ξ (CurveFiltration.cst _ (x ⊞₂ y)) := by
  classical
  have := (isHarderNarasimhan_strongCurve p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [hC_pair p _ h, CurveFiltration.Deg, Finset.sum_pair h] at this
  simpa only [ite_true, h.symm, ite_false] using this
theorem hC_hom {M' : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom M'.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := M') (φ.app Unit A) = FiniteLengthSystem.lg A) :
    hC p N (fun v => FiniteLengthSystem.mapFiltration₂ φ hφ (z v)) = (hC p N z).hom φ hφ :=
  CurveFiltration.ext_fib _ _ fun s => by rw [hC_fib, hInf_hom, CurveFiltration.hom_fib, hC_fib]
theorem hC_keep {n n' : FiberFiltration M} (hn : Fil.Opp n n') (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) (a : OnePoint K → ℝ≥0) :
    hC p N (fun v => z v ⊞₂ a v • n) = hC p N z ⊞₂ CurveFiltration.cst _ ((∑ v ∈ N, a v) • n) := by
  set m := (∑ v ∈ N, a v) • n
  have const : ∀ s s', ip (hInf p N z s) m = ip (hInf p N z s') m := fun s s' => by
    have sum := hInf_nrm p N (fun v => z v ⊞₂ a v • n) s s'
    rw [hInf_keep p N z s hn hk, hInf_keep p N z s' hn hk] at sum
    have := nrm_box_sq (hInf p N z s) m
    rw [sum, nrm_box_sq, hInf_nrm p N z s s'] at this
    linarith
  refine CurveFiltration.ext_fib _ _ fun s => ?_
  have generic := (hC p N z).tendsto_inner_fiber_cofinite (CurveFiltration.cst _ m)
  simp only [hC_fib, CurveFiltration.cst_fib, const _ s] at generic
  rw [CurveFiltration.fib_box, hC_fib, hC_fib, CurveFiltration.cst_fib, hInf_keep p N z s hn hk]
  rw [hC_fib, CurveFiltration.cst_fib]
  exact (tendsto_nhds_unique tendsto_const_nhds generic).le

theorem strongCurve_contact_bound (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : StrongCurve₂ p M) : ip (hC p N z) η / ξ ≤ CurveFiltration.con s (ξ⁻¹ • hInf p N z s) η :=
  StrongCurve.contact_bound_of_tendsto _ N z (tendsto_hC p N z) h2 hs (tendsto_hLev p N z s) hξ h0 η
private theorem contact_bound_card_sub_two (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (η : StrongCurve₂ p M) :
    ip (hC p N z) η / ((N.card - 2 : ℕ) : ℝ≥0) ≤ CurveFiltration.con s (((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • hInf p N z s) η :=
  strongCurve_contact_bound p N z (by omega) hs _ (by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two])
    (Nat.cast_ne_zero.2 (by omega)) η
theorem dist_degen_hC {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') :
    dist ((hC p N z).degen d) (hC p N fun v => d.fil (z v)) ^ 2 ≤
      nrm (hC p N fun v => d.fil (z v)) ^ 2 - nrm (hC p N z) ^ 2 := by
  have H := isHarderNarasimhan_strongCurve p N z
  obtain ⟨fin, deg⟩ := CurveFiltration.Deg_degen N z d H.fin
  have strong := (isHarderNarasimhan_strongCurve p N fun v => d.fil (z v)).strong fin
  rw [(CurveFiltration.inner_le_inner_degeneration _ (hC p N z) d).2] at strong
  linarith [H.eq]
private theorem le_inner_degeneration_fiber {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : nrm (hC p N z) ^ 2 - (N.card - 2) * (nrm (hC p N z) *
      (nrm (hC p N fun v => d.fil (z v)) - nrm (hC p N z))) ≤
        ip (d.fil (hInf p N z s)) (((hC p N z).degen d).fib s) := by
  classical
  have H := isHarderNarasimhan_strongCurve p N z
  have ct := contact_bound_card_sub_two p N z h3 hs (hC p N z)
  set κ : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hκ : (κ : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two]
  have pos : (0 : ℝ) < κ := NNReal.coe_pos.2 (Nat.cast_pos.2 (by omega))
  obtain ⟨fin, deg⟩ := CurveFiltration.Deg_degen (insert s N) (Function.update z s (κ⁻¹ • hInf p N z s)) d H.fin
  have off : ∀ v ∈ N, Function.update z s (κ⁻¹ • hInf p N z s) v = z v := fun v hv =>
    Function.update_of_ne (ne_of_mem_of_not_mem hv hs) _ _
  rw [HarderNarasimhan.StrongCurve.Deg_insert hs off, HarderNarasimhan.StrongCurve.Deg_insert hs fun v hv => congrArg d.fil (off v hv), Function.update_self,
    H.eq] at deg
  have le := ((isHarderNarasimhan_strongCurve p N fun v => d.fil (z v)).le _ fin).trans ((le_abs_self _).trans (abs_coneInner_le ..))
  have fib := ((hC p N z).degen d).con_le_fib s (d.fil (κ⁻¹ • hInf p N z s))
  rw [(CurveFiltration.inner_le_inner_degeneration _ (hC p N z) d).2] at le
  rw [d.fil_smul, coneInner_smul_left, NNReal.coe_inv, ← div_eq_inv_mul, ← d.fil_smul] at fib
  rw [coneInner_self] at ct
  rw [← hκ, ← div_le_div_iff_of_pos_right pos, sub_div, mul_div_cancel_left₀ _ pos.ne']
  linarith
theorem dist_degen_hInf {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := nrm (hInf p N z s)
    let S' := nrm (hInf p N (fun v => d.fil (z v)) s)
    dist (d.fil (hInf p N z s)) (hInf p N (fun v => d.fil (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have key := le_inner_degeneration_fiber p N z d h3 hs
  have curve := dist_degen_hC p N z d
  rw [nrm_hC p N z s, nrm_hC p N _ s] at key curve
  refine (dist_triangle _ (((hC p N z).degen d).fib s) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [dist_sq_eq, d.nrm_fil, CurveFiltration.nrm_fib, (CurveFiltration.inner_le_inner_degeneration _ (hC p N z) d).2, nrm_hC p N z s]
    linarith
  · rw [← hC_fib]
    exact (pow_le_pow_left₀ dist_nonneg (CurveFiltration.dist_fib_le ..) 2).trans curve
theorem degen_hInf {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : nrm (hInf p N (fun v => d.fil (z v)) s) ≤ nrm (hInf p N z s)) :
    d.fil (hInf p N z s) = hInf p N (fun v => d.fil (z v)) s := by
  have h₁ := dist_degen_hInf p N z d h3 hs
  have h₂ := le_antisymm h (hInf_degen p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁
end AbcFoundations.JetTheory
