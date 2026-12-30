import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

section FibreMaximum

variable {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
  {S : Set (Tot g d e)} {Γ : Subgroup (Sp g)} {g' : ℕ}

private def fibreValues (X : Per S Γ g') (φ : SymmetricCoordinateSpace g' → ℝ) (w : d → ℂ) : Set ℝ :=
  {x | ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = x}

private def fibreMax (X : Per S Γ g') (φ : SymmetricCoordinateSpace g' → ℝ) (w : d → ℂ) : ℝ :=
  sSup (fibreValues X φ w)

omit [Fintype d] [Fintype e] in
private theorem invariant_on_cover (X : Per S Γ g') {φ : SymmetricCoordinateSpace g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v)
    {γ : Sp g} (hγ : γ ∈ Γ) {p : Tot g d e} (hp : p ∈ S) :
    φ (X.pr (actV γ p.2.1)) = φ (X.pr p.2.1) := by
  have h1 : X.pr (actV γ p.2.1) = actV (X.π ⟨γ, hγ⟩) (X.pr p.2.1) := X.equi ⟨γ, hγ⟩ p hp
  rw [h1]
  exact hφ _ _ (X.an p hp).2

private theorem fibreValues_local (hS : IsCov h S Γ) (X : Per S Γ g') {φ : SymmetricCoordinateSpace g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v)
    {w0 : d → ℂ} (hw0 : MvPolynomial.eval w0 h ≠ 0) :
    ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → Fib g e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w0 r) ∧ ∀ w ∈ ball w0 r, (w, σ w) ∈ S) ∧
      ∀ w ∈ ball w0 r, fibreValues X φ w = (fun σ => φ (X.pr (σ w).1)) '' 𝓑 := by
  obtain ⟨r, hr, 𝓑, hfin, hB, hcov⟩ := hS.loc w0 hw0
  refine ⟨r, hr, 𝓑, hfin, hB, fun w hw => ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, hq'⟩ := hcov (w, q) hq hw
    refine ⟨σ, hσ, ?_⟩
    have hq'' : q = actF γ (σ w) := hq'
    rw [hq'']
    exact (invariant_on_cover X hφ hγ (p := (w, σ w)) ((hB σ hσ).2 w hw)).symm
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ w, (hB σ hσ).2 w hw, rfl⟩

private theorem fibreMax_spec (c2b : C2b) (hS : IsCov h S Γ) (hne : S.Nonempty) (X : Per S Γ g')
    {φ : SymmetricCoordinateSpace g' → ℝ} (hφ : ∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) :
    fibreMax X φ w ∈ fibreValues X φ w ∧ ∀ x ∈ fibreValues X φ w, x ≤ fibreMax X φ w := by
  obtain ⟨r, hr, 𝓑, hfin, -, hval⟩ := fibreValues_local hS X hφ hw
  have hfinV : (fibreValues X φ w).Finite := by
    rw [hval w (mem_ball_self hr)]
    exact hfin.image _
  obtain ⟨q, hq⟩ := c2b g d e h S Γ hS hne w hw
  have hneV : (fibreValues X φ w).Nonempty := ⟨_, q, hq, rfl⟩
  exact ⟨hneV.csSup_mem hfinV, fun x hx => le_csSup hfinV.bddAbove hx⟩

omit [Fintype d] in
private theorem line_zeros_finite {w : d → ℂ} (w' : d → ℂ) (hw : MvPolynomial.eval w h ≠ 0) :
    ∃ Z : Finset ℂ, ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0 := by
  classical
  have key : ∀ (t : ℂ) (p : MvPolynomial d ℂ),
      (MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i))
        p).eval t = MvPolynomial.eval (w + t • (w' - w)) p := by
    intro t p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp_all
    | mul_X p i hp => simp_all
  obtain ⟨P, hPdef⟩ : ∃ P : Polynomial ℂ, P =
      MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i)) h :=
    ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    intro hP
    have h0 : P.eval 0 = MvPolynomial.eval w h := by
      rw [hPdef, key, zero_smul, add_zero]
    rw [hP, Polynomial.eval_zero] at h0
    exact hw h0.symm
  refine ⟨P.roots.toFinset, fun t => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hPdef, key]

private theorem line_local (c2b : C2b) (hS : IsCov h S Γ) (hne : S.Nonempty) (X : Per S Γ g')
    {φ : SymmetricCoordinateSpace g' → ℝ} (hpsh : Psh φ) (hφ : ∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v)
    (w w' : d → ℂ) {t0 : ℂ} (ht0 : MvPolynomial.eval (w + t0 • (w' - w)) h ≠ 0) :
    ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
      (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ lap f t ∧
        f t ≤ fibreMax X φ (w + t • (w' - w))) ∧
      ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = fibreMax X φ (w + t • (w' - w)) := by
  set v := w' - w with hv
  obtain ⟨r', hr', 𝓑, hfin, hB, hV⟩ := fibreValues_local hS X hφ ht0
  have hpos : (0 : ℝ) < ‖v‖ + 1 := by positivity
  have hball : ∀ t ∈ ball t0 (r' / (‖v‖ + 1)), w + t • v ∈ ball (w + t0 • v) r' := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [lt_div_iff₀ hpos] at ht
    have : w + t • v - (w + t0 • v) = (t - t0) • v := by rw [sub_smul]; abel
    rw [this, norm_smul]
    nlinarith [norm_nonneg (t - t0), norm_nonneg v]
  refine ⟨r' / (‖v‖ + 1), div_pos hr' hpos,
    (fun σ t => φ (X.pr (σ (w + t • v)).1)) '' 𝓑, hfin.image _, ?_, ?_⟩
  · rintro f ⟨σ, hσ, rfl⟩ t ht
    have hmemS : (w + t • v, σ (w + t • v)) ∈ S := (hB σ hσ).2 _ (hball t ht)
    have hpr := X.an _ hmemS
    have hline : AnalyticAt ℂ (fun s : ℂ => w + s • v) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hσa : AnalyticAt ℂ σ (w + t • v) := (hB σ hσ).1 _ (hball t ht)
    have hτ : AnalyticAt ℂ (fun s : ℂ => X.pr (σ (w + s • v)).1) t :=
      AnalyticAt.comp (g := X.pr) (f := fun s : ℂ => (σ (w + s • v)).1) hpr.1
        (AnalyticAt.comp (g := Prod.fst) (f := fun s : ℂ => σ (w + s • v)) analyticAt_fst
          (AnalyticAt.comp (g := σ) (f := fun s : ℂ => w + s • v) hσa hline))
    refine ⟨?_, hpsh.sub _ t hτ hpr.2, ?_⟩
    · exact AnalyticAt.comp (g := φ) (f := fun s : ℂ => X.pr (σ (w + s • v)).1) (hpsh.an _ hpr.2)
        (hτ.restrictScalars (𝕜 := ℝ))
    · have hw : MvPolynomial.eval (w + t • v) h ≠ 0 := (hS.mem _ hmemS).1
      exact (fibreMax_spec c2b hS hne X hφ hw).2 _ ⟨_, hmemS, rfl⟩
  · intro t ht
    have h0 := (fibreMax_spec c2b hS hne X hφ ht0).1
    rw [hV _ (mem_ball_self hr')] at h0
    obtain ⟨σ0, hσ0, -⟩ := h0
    have hw : MvPolynomial.eval (w + t • v) h ≠ 0 :=
      (hS.mem _ ((hB σ0 hσ0).2 _ (hball t ht))).1
    have hm := (fibreMax_spec c2b hS hne X hφ hw).1
    rw [hV _ (hball t ht)] at hm
    obtain ⟨σ, hσ, hσe⟩ := hm
    exact ⟨_, ⟨σ, hσ, rfl⟩, hσe⟩

private theorem disc_bound (k4c : K4c) (hS : IsCov h S Γ) (X : Per S Γ g') {φ : SymmetricCoordinateSpace g' → ℝ}
    (hpsh : Psh φ) (hφ : ∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v) (F : ℂ → d → ℂ)
    (hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ Real.exp (-(2 * Real.pi)) →
      ∀ x ∈ fibreValues X φ (F z), x ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := by
  classical
  set f : ℂ → d → ℂ := fun u => F (cexp (2 * Real.pi * I * u)) with hfdef
  have hnorm : ∀ u : ℂ, ‖cexp (2 * Real.pi * I * u)‖ = Real.exp (-(2 * Real.pi * u.im)) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hin : ∀ u ∈ UpperHalfPlaneSet₃, 0 < ‖cexp (2 * Real.pi * I * u)‖ ∧ ‖cexp (2 * Real.pi * I * u)‖ < 1 := by
    intro u hu
    have hu' : 0 < u.im := hu
    rw [hnorm]
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    have := Real.pi_pos
    nlinarith
  have hopen : IsOpen UpperHalfPlaneSet₃ := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ f UpperHalfPlaneSet₃ := by
    intro u hu
    obtain ⟨h0, h1⟩ := hin u hu
    have hexp : DifferentiableAt ℂ (fun u : ℂ => cexp (2 * Real.pi * I * u)) u :=
      ((differentiableAt_id.const_mul (2 * Real.pi * I)).cexp)
    exact ((hF _ h0 h1).1.comp u hexp).differentiableWithinAt
  have hfan : AnalyticOnNhd ℂ f UpperHalfPlaneSet₃ := hdiff.analyticOnNhd hopen
  have hfne : ∀ u ∈ UpperHalfPlaneSet₃, MvPolynomial.eval (f u) h ≠ 0 := fun u hu =>
    (hF _ (hin u hu).1 (hin u hu).2).2
  obtain ⟨C, hC⟩ := k4c g d e h S Γ hS g' X φ hpsh hφ f hfan hfne
  refine ⟨|C|, abs_nonneg C, fun z hz0 hz1 x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hx
  have hpi := Real.pi_pos
  have hz : z ≠ 0 := norm_pos_iff.mp hz0
  have hlog : Real.log ‖z‖ ≤ -(2 * Real.pi) := (Real.log_le_iff_le_exp hz0).mpr hz1
  set u : ℂ := ⟨Complex.arg z / (2 * Real.pi), -Real.log ‖z‖ / (2 * Real.pi)⟩ with hu
  have hue : cexp (2 * Real.pi * I * u) = z := by
    have : 2 * Real.pi * I * u = Complex.log z := by
      apply Complex.ext
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_re]
        field_simp
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_im]
        field_simp
    rw [this, Complex.exp_log hz]
  have hfu : f u = F z := by simp only [hfdef, hue]
  have hre : |u.re| ≤ 1 := by
    have ha := Complex.abs_arg_le_pi z
    simp only [hu]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_one (by positivity)]
    linarith
  have him : 1 ≤ u.im := by
    simp only [hu]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb := hC u hre him q (by rw [hfu]; exact hq)
  have hl : 0 ≤ Real.log u.im := Real.log_nonneg him
  have hui : u.im = -Real.log ‖z‖ / (2 * Real.pi) := rfl
  rw [hui] at hb hl
  calc φ (X.pr q.1) ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := hb
    _ ≤ |C| + |C| * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) :=
      add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hl)

private theorem eventually_const_mul_log_le_mul (C k : ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ L in atTop, M ≤ L ∧ C + C * Real.log ((L + k) / (2 * Real.pi)) ≤ ε * L := by
  have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc : 0 < ε / (2 * (|C| + 1)) := by positivity
  have hlog := Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [hlog, eventually_ge_atTop M, eventually_ge_atTop (2 * |C| / ε),
    eventually_ge_atTop (|k| / (2 * Real.pi - 1)), eventually_ge_atTop (2 * Real.pi + |k|)]
    with L hL hM hC hk1 hk2
  refine ⟨hM, ?_⟩
  have hk := le_abs_self k
  have hk' := neg_abs_le k
  have hLpos : 0 < L := by linarith [abs_nonneg k]
  have hy1 : 1 ≤ (L + k) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hk1' : |k| ≤ L * (2 * Real.pi - 1) := (div_le_iff₀ (by linarith)).mp hk1
  have hyL : (L + k) / (2 * Real.pi) ≤ L := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hl0 : 0 ≤ Real.log ((L + k) / (2 * Real.pi)) := Real.log_nonneg hy1
  have hlL : Real.log ((L + k) / (2 * Real.pi)) ≤ Real.log L := Real.log_le_log (by linarith) hyL
  have hL' : Real.log L ≤ ε / (2 * (|C| + 1)) * L := by
    have := le_abs_self (Real.log L)
    simp only [Real.norm_eq_abs, id, abs_of_pos hLpos] at hL
    linarith
  have hC' : 2 * |C| ≤ ε * L := by
    have := (div_le_iff₀ hε).mp hC; linarith
  have hfrac : |C| * (ε / (2 * (|C| + 1)) * L) ≤ ε * L / 2 := by
    have h1 : |C| / (|C| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : |C| * (ε / (2 * (|C| + 1)) * L) = |C| / (|C| + 1) * (ε * L / 2) := by
      field_simp
    rw [h2]; exact mul_le_of_le_one_left (by positivity) h1
  calc C + C * Real.log ((L + k) / (2 * Real.pi))
      ≤ |C| + |C| * Real.log ((L + k) / (2 * Real.pi)) :=
        add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hl0)
    _ ≤ |C| + |C| * (ε / (2 * (|C| + 1)) * L) := by
        gcongr; exact hlL.trans hL'
    _ ≤ ε * L := by linarith

private theorem line_puncture (c2b : C2b) (k4c : K4c) (hS : IsCov h S Γ) (hne : S.Nonempty)
    (X : Per S Γ g') {φ : SymmetricCoordinateSpace g' → ℝ} (hpsh : Psh φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (hZ : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {a : ℂ} {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] a, fibreMax X φ (w + t • (w' - w)) ≤ ε * -Real.log ‖t - a‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (Z.erase a).finite_toSet.isClosed.isOpen_compl a (by simp)
  have hoff : ∀ t : ℂ, t ≠ a → dist t a < r →
      MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t hta hdist h0
    have := hball (mem_ball.mpr hdist)
    exact this (by simpa [Finset.mem_erase, hta] using (hZ t).2 h0)
  set F : ℂ → d → ℂ := fun z => w + (a + (r : ℂ) * z) • (w' - w) with hFdef
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z hz0 hz1
    refine ⟨by fun_prop, hoff _ ?_ ?_⟩
    · intro he
      have : (r : ℂ) * z = 0 := by linear_combination he
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hr.ne' (by exact_mod_cast h1)
      · exact hz0.ne' (by simp [h1])
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
      nlinarith
  obtain ⟨C, -, hC⟩ := disc_bound k4c hS X hpsh hφ F hF
  have hlim : Tendsto (fun t : ℂ => -Real.log ‖t - a‖) (𝓝[≠] a) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a))
  filter_upwards [hlim.eventually (eventually_const_mul_log_le_mul C (Real.log r) hε (2 * Real.pi - Real.log r)),
    self_mem_nhdsWithin] with t ⟨hM, hbound⟩ hta
  have hta' : t - a ≠ 0 := sub_ne_zero.mpr hta
  have hn : 0 < ‖t - a‖ := norm_pos_iff.mpr hta'
  set z : ℂ := (t - a) / (r : ℂ) with hzdef
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hFz : F z = w + t • (w' - w) := by
    simp only [hFdef, hzdef]; congr 2; field_simp; ring
  have hzn : ‖z‖ = ‖t - a‖ / r := by
    rw [hzdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hz0 : 0 < ‖z‖ := by rw [hzn]; positivity
  have hlz : -Real.log ‖z‖ = -Real.log ‖t - a‖ + Real.log r := by
    rw [hzn, Real.log_div hn.ne' hr.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp hz0]; linarith
  have hz1 : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hwne := (hF z hz0 hz1).2
  rw [hFz] at hwne
  have hmem := (fibreMax_spec c2b hS hne X hφ hwne).1
  rw [← hFz] at hmem
  have := hC z hz0 hzs _ hmem
  rw [hFz, hlz] at this
  linarith

private theorem line_infinity (c2b : C2b) (k4c : K4c) (hS : IsCov h S Γ) (hne : S.Nonempty)
    (X : Per S Γ g') {φ : SymmetricCoordinateSpace g' → ℝ} (hpsh : Psh φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (hZ : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Bornology.cobounded ℂ, fibreMax X φ (w + t • (w' - w)) ≤ ε * Real.log ‖t‖ := by
  obtain ⟨R, hR, hRZ⟩ := (Z.finite_toSet.isBounded).exists_pos_norm_lt
  have hoff : ∀ t : ℂ, R < ‖t‖ → MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t ht h0
    exact absurd (hRZ t ((hZ t).2 h0)) (not_lt.mpr ht.le)
  set F : ℂ → d → ℂ := fun z => w + ((R : ℂ) / z) • (w' - w) with hFdef
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z hz0 hz1
    have hz : z ≠ 0 := norm_pos_iff.mp hz0
    refine ⟨?_, hoff _ ?_⟩
    · exact (((differentiableAt_const _).div differentiableAt_id hz).smul_const _).const_add _
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, lt_div_iff₀ hz0]
      nlinarith
  obtain ⟨C, -, hC⟩ := disc_bound k4c hS X hpsh hφ F hF
  have hlim : Tendsto (fun t : ℂ => Real.log ‖t‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop
  filter_upwards [hlim.eventually (eventually_const_mul_log_le_mul C (-Real.log R) hε (2 * Real.pi + Real.log R)),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with t ⟨hM, hbound⟩ ht1
  have hn : 0 < ‖t‖ := by linarith
  have ht0 : t ≠ 0 := norm_pos_iff.mp hn
  set z : ℂ := (R : ℂ) / t with hzdef
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hFz : F z = w + t • (w' - w) := by
    simp only [hFdef, hzdef]; congr 2; field_simp
  have hzn : ‖z‖ = R / ‖t‖ := by
    rw [hzdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hz0 : 0 < ‖z‖ := by rw [hzn]; positivity
  have hlz : -Real.log ‖z‖ = Real.log ‖t‖ + -Real.log R := by
    rw [hzn, Real.log_div hR.ne' hn.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp hz0]; linarith
  have hz1 : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hwne := (hF z hz0 hz1).2
  rw [hFz] at hwne
  have hmem := (fibreMax_spec c2b hS hne X hφ hwne).1
  rw [← hFz] at hmem
  have := hC z hz0 hzs _ hmem
  rw [hFz, hlz] at this
  linarith

private theorem fibreMax_eq (c2b : C2b) (k2 : K2) (k4c : K4c) (hS : IsCov h S Γ)
    (hne : S.Nonempty) (X : Per S Γ g') {φ : SymmetricCoordinateSpace g' → ℝ} (hpsh : Psh φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ HS g', φ (actV (X.π γ) v) = φ v) {w w' : d → ℂ}
    (hw : MvPolynomial.eval w h ≠ 0) (hw' : MvPolynomial.eval w' h ≠ 0) :
    fibreMax X φ w = fibreMax X φ w' := by
  obtain ⟨Z, hZ⟩ := line_zeros_finite w' hw
  have key := k2 Z (fun t => fibreMax X φ (w + t • (w' - w)))
    (fun t0 ht0 => line_local c2b hS hne X hpsh hφ w w' (mt (hZ t0).2 ht0))
    (fun _ _ _ hε => line_puncture c2b k4c hS hne X hpsh hφ w w' Z hZ hε)
    (fun ε hε => line_infinity c2b k4c hS hne X hpsh hφ w w' Z hZ hε)
    0 (fun h0 => hw (by simpa using (hZ 0).1 h0)) 1 (fun h1 => hw' (by simpa using (hZ 1).1 h1))
  simpa using key

end FibreMaximum

theorem fibreMaximumConstantImplication_holds : FibreMaximumConstantImplication := by
  intro c2b k2 k4c g d e _ _ h S Γ hS hne g' X φ hpsh hφ
  by_cases hex : ∃ w0, MvPolynomial.eval w0 h ≠ 0
  · obtain ⟨w0, hw0⟩ := hex
    refine ⟨fibreMax X φ w0, fun w hw => ?_⟩
    obtain ⟨⟨q, hq, hqv⟩, -⟩ := fibreMax_spec c2b hS hne X hφ hw
    exact ⟨q, hq, hqv.trans (fibreMax_eq c2b k2 k4c hS hne X hpsh hφ hw hw0)⟩
  · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ hex⟩

end SiegelZilberPink.AxSchanuelOnArc
