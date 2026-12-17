/- Reading edition
Defines translated slash values for abelian nilpotent families, proves multiplicativity of
exponentials, equivariance under automorphisms, a displacement witness structure, and
analytic dependence on chart parameters.
-/

import P.PureShimura.C.ChartTranslationJacobianIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
open Matrix Complex Filter Topology Metric PureShimura2.L PureShimura2.EntrywiseAnalyticAt.Y PureShimura2.Z.Lattice5
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra mul_mem12 isAutomorphismMatrix_inv vector_mem_analyticAt_iff)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance certificateBoxes blockMinGram)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain integral_automorph_props)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
variable {D : Datum2} {ψ : Vec2 D.n ℝ → ℂ} {k : ℕ} {x : Vec2 D.n ℝ} {Z Z' n : Vec2 D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (Vec2 D.n ℂ)}

variable (ψ k x Z) in
def val : ℂ := ψ (chosenPoint x (D.e2 Z)) / D.idx5 (D.e2 Z) x ^ k
variable (x Z) in
def withinBounds : Prop := ∃ y, movesTo D (D.e2 Z) x y
variable (𝒲) in
def Ab : Prop := ∀ Z ∈ 𝒲, ∀ Z' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z ∧
  ∀ Z'' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z'' = 0
theorem Ab.isAut_unipotent_real (h : Ab 𝒲) (m : Z ∈ 𝒲) : isAutomorphismMatrix D (D.e2 Z) := (domain_automorphism_properties3 D).1 _ ((pow_three' _).trans ((h Z m Z m).2 Z m))
theorem Ab.add (h : Ab 𝒲) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' := by
  have h1 := (h Z m Z m).2 Z' m'
  have h2 := (h Z m Z' m').2 Z' m'
  have h3 := (h Z' m' Z m).1
  rw [Datum2.e2, Datum2.e2, Datum2.e2, ad_add]
  generalize ad D.L ℂ Z = A at h1 h2 h3 ⊢
  generalize ad D.L ℂ Z' = B at h1 h2 h3 ⊢
  simp only [sq, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h1, h2, h3, zero_mul, smul_zero]
  module
theorem withinBounds_zero (hx : x ∈ D.X) : withinBounds x 0 := ⟨x, by rw [e2_zero3]; exact N.ComplexStructureProjections.movesTo_one_self hx⟩
variable (ψ k P c n) in
structure PeriodicExpGrowthBound : Prop where
  ok : ∀ x ∈ D.X, ∀ ζ : ℂ, 0 ≤ ζ.im → withinBounds x (ζ • n)
  remaining_condition : ∀ x ∈ D.X, ∀ m : ℤ, val ψ k x (((P * m : ℝ) : ℂ) • n) = ψ x
  auxiliary_comparison : ∀ x ∈ D.X, ∀ S, (∀ s : ℝ, ‖val ψ k x ((s : ℂ) • n)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t → ‖val ψ k x ((I * t) • n)‖ ≤ Real.exp (c * t) * S
theorem PeriodicExpGrowthBound.mono (d : PeriodicExpGrowthBound ψ k n P c) {c' : ℝ} (l : c ≤ c') : PeriodicExpGrowthBound ψ k n P c' := ⟨d.ok, d.remaining_condition, fun x hx S h t t0 =>
  (d.auxiliary_comparison x hx S h t t0).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right l t0))
    ((norm_nonneg _).trans (h 0)))⟩
theorem I_mul_ofReal_im (t : ℝ) : (I * t).im = t := by rw [I_mul_im, ofReal_re]
variable (cn : ProjectiveThetaImageInvariance)
include cn
theorem spliceComm (h : Ab 𝒲) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) (o : withinBounds x Z) (o' : withinBounds (chosenPoint x (D.e2 Z)) Z') :
    withinBounds x (Z' + Z) ∧ val ψ k x (Z' + Z) = val ψ k (chosenPoint x (D.e2 Z)) Z' / D.idx5 (D.e2 Z) x ^ k := by
  have t := (rational_action_mul domain_automorphism_properties3 hx (h.isAut_unipotent_real m) (movesTo_movedPoint o) (h.isAut_unipotent_real m')).1 (movesTo_movedPoint o')
  exact ⟨⟨_, by rw [h.add m' m]; exact t⟩, by rw [val, val, h.add m' m, chosenPoint_eq domain_automorphism_properties3 hx (mul_mem12 (h.isAut_unipotent_real m') (h.isAut_unipotent_real m)) t,
    ((cn D).1 _ (h.isAut_unipotent_real m) x hx _ (movesTo_movedPoint o)).2.1, mul_pow, div_div]⟩
theorem exists_integral_conjugate {γ : IntGL D.n} (g : IsAut2 D.L D.y₀ γ) (l : ∀ y ∈ D.X, ψ (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * ψ y) (hx : x ∈ D.X)
    (hAdmissible68 : isAutomorphismMatrix D (D.e2 Z)) (o : withinBounds x Z) : withinBounds (act2 γ x) (domainActionMatrix D γ *ᵥ Z) ∧
      val ψ k (act2 γ x) (domainActionMatrix D γ *ᵥ Z) = val ψ k x Z * D.idx5 (domainActionMatrix D γ) x ^ k := by
  have idealUnit := domain_automorphism_properties3
  have a := integral_automorph_props g
  have e0 := exp_conj_eq a.1 (mul_nonsing_inv _ a.1.1) Z
  have aG : isAutomorphismMatrix D (D.e2 (domainActionMatrix D γ *ᵥ Z)) := by rw [e0]; exact mul_mem12 a.1 (mul_mem12 hAdmissible68 (isAutomorphismMatrix_inv a.1 (mul_nonsing_inv _ a.1.1)))
  have e1 : D.e2 (domainActionMatrix D γ *ᵥ Z) * domainActionMatrix D γ = domainActionMatrix D γ * D.e2 Z := by rw [e0, mul_assoc, mul_assoc, nonsing_inv_mul _ a.1.1, mul_one]
  have t := movesTo_movedPoint o
  have s := a.2.2 x hx
  have t2 := (rational_action_mul idealUnit hx a.1 s aG).2 (by rw [e1]; exact (rational_action_mul idealUnit hx hAdmissible68 t a.1).1 (a.2.2 _ t.1) :
    movesTo D _ x (act2 γ (chosenPoint x (D.e2 Z))))
  have hCnSpec := (cn D).1 _ hAdmissible68 x hx _ t
  have e := congrArg (· ^ k) ((((cn D).1 _ a.1 x hx _ s).2.1 _).symm.trans ((congrArg (D.idx5 · x) e1).trans (hCnSpec.2.1 _)))
  simp only [mul_pow] at e
  refine ⟨⟨_, t2⟩, ?_⟩
  rw [val, val, chosenPoint_eq idealUnit s.1 aG t2, l _ t.1, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ ((cn D).1 _ aG _ s.1 _ t2).1)
    (pow_ne_zero _ hCnSpec.1)]
  linear_combination (-ψ (chosenPoint x (D.e2 Z))) * e
theorem PeriodicExpGrowthBound.conj (d : PeriodicExpGrowthBound ψ k n P c) (h : Ab 𝒲) (m : n ∈ 𝒲) {γ : IntGL D.n} (g : IsAut2 D.L D.y₀ γ)
    (l : ∀ y ∈ D.X, ψ (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * ψ y) : PeriodicExpGrowthBound ψ k (domainActionMatrix D γ *ᵥ n) P c := by
  have q := fun x hx (ζ : ℂ) z => exists_integral_conjugate cn g l hx (h.isAut_unipotent_real (𝒲.smul_mem ζ m)) (d.ok x hx ζ z)
  simp only [mulVec_smul] at q
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := g.2.ge hy
  · exact fun ζ z => (q x hx ζ z).1
  · exact fun m => by rw [(q x hx _ (ofReal_im _).ge).2, d.remaining_condition x hx, l x hx, mul_comm]
  intro S b t t0
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (integral_automorph_props g).1 x hx _ ((integral_automorph_props g).2.2 x hx)).1)
  rw [(q x hx _ (t0.trans_eq (I_mul_ofReal_im t).symm)).2, norm_mul, ← le_div_iff₀ j, mul_div_assoc]
  exact d.auxiliary_comparison x hx _ (fun s => (le_div_iff₀ j).2 (by rw [← norm_mul, ← (q x hx _ (ofReal_im _).ge).2]; exact b s)) t t0
theorem val_analyticAt_chart_parameters (hψ : D.IsHolomorphicAtIdentity ψ) (c : ThetaCoordinateChange D) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E → Vec2 D.n ℂ}
    {p : E} (hAnalytic2 : AnalyticAt ℂ F p) (ga : ∀ q, isAutomorphismMatrix D (D.e2 (F q))) {v : Fin c.N → ℂ} (hWitness : v ∈ c.Ω) (o : withinBounds (c.pt v) (F p)) :
    AnalyticAt ℂ (fun q : E × (Fin c.N → ℂ) => val ψ k (c.pt q.2) (F q.1)) (p, v) := by
  have idealUnit := domain_automorphism_properties3
  have hIdealUnit : ∀ u, isAutomorphismMatrix D (D.e2 (c.B *ᵥ u)) := fun u => (idealUnit D).1 _ (((idealUnit D).2.2 _ base_point_mem_domain).2.1 _ (by rw [mulVec_mulVec, c.op.2.2.2.2]))
  have hTransportIff : ∀ q : E × (Fin c.N → ℂ), q.2 ∈ c.Ω → ∀ y, movesTo D (D.e2 (F q.1)) (c.pt q.2) y ↔
      movesTo D (D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2)) D.y₀ y := fun q hu y => by
    have tr := (((bounded_frobenius_prime_holds D).1 _ base_point_mem_domain).2 _ (c.bij.1 _ hu).1).2.1
    rw [FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c hu] at tr
    exact rational_action_mul idealUnit base_point_mem_domain (hIdealUnit _) tr (ga _)
  have aG : BoundedEntries (analyticAtSubalgebra (p, v)) fun q : E × (Fin c.N → ℂ) => D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2) :=
    (HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 (AnalyticAt.comp (f := Prod.fst) (x := (p, v)) hAnalytic2 analyticAt_fst))).mul
      (HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 (AnalyticAt.comp (f := Prod.snd) (x := (p, v)) (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends c.B.mulVecLin v) analyticAt_snd)))
  have t := (hTransportIff (p, v) hWitness _).1 (movesTo_movedPoint o)
  obtain ⟨m1, -, hm1Spec⟩ := sigma_equivariant idealUnit hbMem base_point_mem_domain aG (fun q => mul_mem12 (ga _) (hIdealUnit _)) t
  refine ((analyticAt_comp_holomorphic hψ (m1.mono fun q h => h.1) hm1Spec).div (AnalyticAt.pow (matrixPointMap_mem_subalgebra aG D.y₀) k)
    (pow_ne_zero _ ((cn D).1 _ (mul_mem12 (ga _) (hIdealUnit _)) _ base_point_mem_domain _ t).1)).congr ?_
  filter_upwards [m1, (continuous_snd.tendsto (p, v)).eventually (c.op.1.eventually_mem hWitness)] with q a b
  rw [val, chosenPoint_eq idealUnit (c.bij.1 _ b).1 (ga _) ((hTransportIff q b _).2 a), matrixPointMap_eq_det_lift _ (c.pt q.2), FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c b]
  rfl

end PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
