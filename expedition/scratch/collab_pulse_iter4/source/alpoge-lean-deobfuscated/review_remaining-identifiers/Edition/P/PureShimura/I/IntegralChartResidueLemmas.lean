/- Reading edition
Develops residue and unit-valuation lemmas for theta-coordinate charts and bounded frame
covers, showing homogeneous polynomial divisibility by p matches absence of unit residues,
and that p-power divisibility is detected pointwise.
-/

import P.PureShimura.R.ReductiveStructureReductionStatements
import P.PureShimura.E.EtaleSubringsAndAdicLifting

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura2.AdicBranch.IsAdStable
open Matrix MvPolynomial normProduct IsLocalRing
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} {D : Datum2} (C : D.ThetaFamilyData) (w : Place2 p)

abbrev thetaRatio (y : Vec2 D.n ℝ) (i j : Fin (C.r 3)) : ℂ := C.θ 3 y j / C.θ 3 y i
def U (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : Vec2 D.n ℝ) : Prop := ∃ i, LocalAlgebraicChart w C i y ∧ w.V.valuation (aeval (thetaRatio C y i) h) = 1
def CoordinateFamily (y : Vec2 D.n ℝ) (v : Fin (C.r 3) → ℂ) : Prop := y ∈ D.X ∧ Siegel2.NonzeroScalarProportional v (C.θ 3 y)
variable {C w}
theorem valuation_eq_one_iff_residue_ne_zero2 (z : w.V) : w.V.valuation z = 1 ↔ residue w.V z ≠ 0 :=
  (w.V.valuation_eq_one_iff z).symm.trans (residue_ne_zero_iff_isUnit z).symm
theorem residue_eq_zero_iff10 (z : w.V) : w.V.valuation z < 1 ↔ residue w.V z = 0 :=
  (w.V.valuation_lt_one_iff z).symm.trans (residue_eq_zero_iff z).symm
theorem residue_prime_eq_zero : residue w.V p = 0 := (residue_eq_zero_iff10 _).1 w.lt
theorem unit_residue_iff_of_chart {y : Vec2 D.n ℝ} {i : Fin (C.r 3)} (c : LocalAlgebraicChart w C i y) {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) :
    U C w h y ↔ w.V.valuation (aeval (thetaRatio C y i) h) = 1 := by
  refine ⟨fun ⟨i', c', e⟩ => ?_, fun e => ⟨i, c, e⟩⟩
  have a : thetaRatio C y i = fun j => thetaRatio C y i i' * thetaRatio C y i' j := funext fun j => by
    have := c'.2.1
    simp only [thetaRatio]; field_simp
  have b : w.V.valuation (thetaRatio C y i i') = 1 := (w.V.valuation_eq_one_iff ⟨_, c.2.2.1 i'⟩).1
    (IsUnit.of_mul_eq_one ⟨_, c'.2.2.1 i⟩ (Subtype.ext ((congrFun a i).symm.trans (div_self c.2.1))))
  rw [a, aeval_smul_of_isHomogeneous16 hh, map_mul, map_pow, b, e, one_pow, one_mul]
theorem of_U {y : Vec2 D.n ℝ} {i : Fin (C.r 3)} (u : U C w (X i) y) : LocalAlgebraicChart w C i y := by
  obtain ⟨i', ⟨hy, n, m, T, hT, t⟩, e⟩ := u
  rw [aeval_X] at e
  have a : ∀ j, w.V.valuation (thetaRatio C y i j) = w.V.valuation (thetaRatio C y i' j) := fun j => by
    rw [← div_one (w.V.valuation (thetaRatio C y i' j)), ← e, ← map_div₀, div_div_div_cancel_right₀ n]
  refine ⟨hy, fun z => ?_, fun j => ?_, T, hT, fun j hj => (a j).trans (t j hj)⟩
  · simp [thetaRatio, z] at e
  · rw [← w.V.valuation_le_one_iff, a, w.V.valuation_le_one_iff]; exact m j
theorem hSndNondegenerate {y : Vec2 D.n ℝ} {i : Fin (C.r 3)} (c : LocalAlgebraicChart w C i y) : U C w (X i) y := ⟨i, c, by simp [thetaRatio, c.2.1]⟩
theorem subFamily_refl {y : Vec2 D.n ℝ} (c : inSomeLocalChart w C y) : SubFamily w C 3 0 y y := c.imp fun _ c => ⟨c, c, fun _ _ _ => by simp⟩
theorem CoordinateFamily.of_dist_le2 {y : Vec2 D.n ℝ} {i : Fin (C.r 3)} (h : y ∈ D.X) (n : C.θ 3 y i ≠ 0) : CoordinateFamily C y (thetaRatio C y i) :=
  ⟨h, _, n, funext fun _ => (mul_div_cancel₀ _ n).symm⟩
theorem CoordinateFamily.scaleChain {y : Vec2 D.n ℝ} {v v'} {c : ℂ} (h : CoordinateFamily C y v) (e : ∀ j, v j = c * v' j) : CoordinateFamily C y v' := by
  obtain ⟨h, t, n, q⟩ := h
  have q' : C.θ 3 y = (t * c) • v' := funext fun j => by simp [q, e, mul_assoc]
  exact ⟨h, t * c, fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y h (by rw [q', z, zero_smul]), q'⟩
theorem CoordinateFamily.level2 {y y' : Vec2 D.n ℝ} {v} (h : CoordinateFamily C y v) (h' : CoordinateFamily C y' v) : ∃ γ ∈ D.level2 3, y' = act2 γ y := by
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨h', t', n', q'⟩ := h'
  exact ((C.base 3 three_pos dvd_rfl).1.sep y h y' h').1 ⟨t' / t, div_ne_zero n' n, by rw [q, q', smul_smul, div_mul_cancel₀ _ n]⟩
theorem CoordinateFamily.act2 {y : Vec2 D.n ℝ} {v} (h : CoordinateFamily C y v) {γ} (g : γ ∈ D.level2 3) : CoordinateFamily C (act2 γ y) v := by
  have m := (C.wf _ _ _ _ ((C.one y h.1 _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)).2.1
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨t', n', q'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h _ m).2 ⟨γ, g, rfl⟩
  exact ⟨m, t' * t, mul_ne_zero n' n, by rw [q', q, smul_smul]⟩
theorem CoordinateFamily.exists_matching_of_wittFamily {y y' : Vec2 D.n ℝ} {v v'} (h : CoordinateFamily C y v) (h' : CoordinateFamily C y' v') {τ : ℂ ≃+* ℂ} (z : τ (C.ζ 3) = C.ζ 3)
    (e : ∀ j, τ (v j) = v' j) : ∃ u, C.GaloisCompatibleData τ y y' u := by
  obtain ⟨a, b⟩ := C.ex 3 τ three_pos dvd_rfl z
  obtain ⟨y₁, u, m, c⟩ := a y h.1
  obtain ⟨-, h₁, t₁⟩ := b y y₁ u m c
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨γ, g, rfl⟩ := (CoordinateFamily.scaleChain (C := C) (c := τ t) ⟨h₁, t₁⟩ fun j => by simp [q, e]).level2 h'
  exact ⟨_, C.mul _ _ _ _ _ _ _ m ((C.one y₁ h₁ _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)⟩
theorem CoordinateFamily.isBetweenAt_of_affine {y : Vec2 D.n ℝ} {v} (h : CoordinateFamily C y v) (i j) : thetaRatio C y i j = v j / v i := by
  obtain ⟨-, t, n, q⟩ := h
  simp [thetaRatio, q, mul_div_mul_left _ _ n]
variable {s : GradedPairingData} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem chart_point_properties {g : GlobalChartModel C s K N} {x : g.R →+* ℂ} {y : Vec2 D.n ℝ} {E} (o : g.On2 x y E) :
    y ∈ D.X ∧ C.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = thetaRatio C y g.i j := by
  obtain ⟨hy, -, e, -⟩ := g.fr x y E o
  have n : C.θ 3 y g.i ≠ 0 := fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y hy (funext fun j => by
    rw [← e, z, mul_zero]; rfl)
  exact ⟨hy, n, fun j => eq_div_of_mul_eq n (e j)⟩
theorem wittFamily_of_on {g : GlobalChartModel C s K N} {x : g.R →+* ℂ} {y : Vec2 D.n ℝ} {E} (o : g.On2 x y E) : CoordinateFamily C y fun j => x (g.f j) :=
  (funext (chart_point_properties o).2.2).symm ▸ CoordinateFamily.of_dist_le2 (chart_point_properties o).1 (chart_point_properties o).2.1
theorem local_chart_of_integral_point {g : GlobalChartModel C s K N} {x : g.R →+* w.V} {y : Vec2 D.n ℝ} {E} (o : g.On2 (w.V.subtype.comp x) y E) : LocalAlgebraicChart w C g.i y := by
  obtain ⟨hy, n, e⟩ := chart_point_properties o
  obtain ⟨T, hT, t⟩ := g.ratIndicator
  exact ⟨hy, n, fun j => (congrArg (· ∈ w.V) (e j)).mp (x (g.f j)).2, T, hT, fun j hj =>
    (congrArg w.V.valuation (e j)).symm.trans ((w.V.valuation_eq_one_iff _).1 ((t j hj).map x))⟩
variable [hp : Fact p.Prime]
abbrev modP (p : ℕ) (R : Type) [CommRing R] : R →+* R ⧸ Ideal.span {(p : R)} := Ideal.Quotient.mk _
omit hp in
theorem modP_eq_zero_iff {R : Type} [CommRing R] {r : R} : modP p R r = 0 ↔ (p : R) ∣ r :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
def modPMap (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (x : R →+* S) : R ⧸ Ideal.span {(p : R)} →+* S ⧸ Ideal.span {(p : S)} :=
  Ideal.Quotient.lift _ ((modP p S).comp x) fun r hr => modP_eq_zero_iff.2 (by simpa using map_dvd x (Ideal.mem_span_singleton.1 hr))
theorem val {a : GaussianRayAgreement w C s 3} {i f} (c : ThetaRatioCoordinates a i f) {x y E} (o : a.On2 x y E) (h : MvPolynomial (Fin (C.r 3)) ℤ) :
    (x (aeval f h) : ℂ) = aeval (thetaRatio C y i) h :=
  (map_aeval_intPolynomial (w.V.subtype.comp x) f h).trans (congrArg (aeval · h) (funext (c x y E o).2))
def PullsBackSolutions (c a : GaussianRayAgreement w C s 3) (η : a.R →+* c.R) : Prop := ∀ x y E, c.On2 x y E → ∃ E', a.On2 (x.comp η) y E'
def LiftsSolutions (a : GaussianRayAgreement w C s 3) (g : GlobalChartModel C s K N) (j : g.R →+* a.R) : Prop :=
  ∀ x y E, a.On2 x y E → ∃ E', g.On2 (w.V.subtype.comp (x.comp j)) y E'
theorem LiftsSolutions.projective_chart_result_of_embedding {a : GaussianRayAgreement w C s 3} {g : GlobalChartModel C s K N} {j : g.R →+* a.R} (h : LiftsSolutions a g j) : ThetaRatioCoordinates a g.i fun l => j (g.f l) :=
  fun x y E o => (h x y E o).elim fun _ o => ⟨local_chart_of_integral_point o, (chart_point_properties o).2.2⟩
theorem PullsBackSolutions.projective_chart_result_of_embedding {c a : GaussianRayAgreement w C s 3} {η} (h : PullsBackSolutions c a η) {i f} (k : ThetaRatioCoordinates a i f) : ThetaRatioCoordinates c i fun l => η (f l) :=
  fun x y E o => (h x y E o).elim fun _ o => k _ _ _ o
theorem hCompact2 {a : GaussianRayAgreement w C s 3} {i f} (c : ThetaRatioCoordinates a i f) {x y E} (o : a.On2 x y E) : CoordinateFamily C y fun j => x (f j) :=
  (funext (c x y E o).2).symm ▸ CoordinateFamily.of_dist_le2 (c x y E o).1.1 (c x y E o).1.2.1
structure HasBoundedFrameCover (𝒢 : Set (GlobalChartModel C s K N)) (𝔱 : RationalSubspace D.n) (𝒜 : Set (GaussianRayAgreement w C s 3)) : Prop where
  all : ∀ a ∈ 𝒜, ∀ x, ∃ y E, a.On2 x y E
  dom : ∀ a ∈ 𝒜, IsDomain (a.R ⧸ Ideal.span {(p : a.R)})
  projective_chart_result_of_embedding : ∀ a ∈ 𝒜, ∃ i f, ThetaRatioCoordinates a i f
  eta : ∀ a ∈ 𝒜, ∀ i f, ThetaRatioCoordinates a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => modP p a.R (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => modP p a.R (f j)))).subtype.Etale
  fin : ∃ 𝓕 ⊆ 𝒜, 𝓕.Finite ∧ ∀ y, inSomeLocalChart w C y → ∃ a ∈ 𝓕, ∃ x E, a.On2 x y E
  hGlb : ∀ y, inSomeLocalChart w C y → ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ j x E, LiftsSolutions a g j ∧ a.On2 x y E
  paired_common_condition_proof : ∀ k h h', h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y, U C w h y) → (∃ y, U C w h' y) → ∃ y, U C w (h * h') y
  red : ∀ y y' i, LocalAlgebraicChart w C i y → LocalAlgebraicChart w C i y' → (∀ j, w.V.valuation (thetaRatio C y i j - thetaRatio C y' i j) < 1) → SubFamily w C 3 0 y y'
  meet : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ∀ x x' y E E', a.On2 x y E → b.On2 x' y E' → ∃ c ∈ 𝒜, ∃ η η', PullsBackSolutions c a η ∧ PullsBackSolutions c b η'
  ord : ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ ι φ δ j, LiftsSolutions a g ι ∧ Lift a φ ∧ IsBoundedIsogeny D D (p ^ j) δ ∧ (∀ t ∈ 𝔱, δ *ᵥ t = t) ∧
    ∀ x y E, a.On2 x y E → ∃ γ ∈ D.level2 3, ∃ E', a.On2 (x.comp φ) (translateWitt δ (act2 γ y)) E'
  exists_int_lift_of_reduction : ∀ a ∈ 𝒜, ∀ x : a.R →+* ResidueField w.V, ∃ x' : a.R →+* w.V, (residue w.V).comp x' = x
variable {𝒢 : Set (GlobalChartModel C s K N)} {𝔱 : RationalSubspace D.n} {𝒜 : Set (GaussianRayAgreement w C s 3)} (A : HasBoundedFrameCover 𝒢 𝔱 𝒜) {a : GaussianRayAgreement w C s 3} (ha : a ∈ 𝒜)
include A ha
theorem HasBoundedFrameCover.growthBound_scale {r : a.R} (n : ¬ (p : a.R) ∣ r) : ∃ x y E, a.On2 x y E ∧ w.V.valuation (x r) = 1 := by
  haveI := A.dom a ha
  haveI := residueField_isAlgClosed9 w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), residue_prime_eq_zero])
  obtain ⟨f, e, -⟩ := a.intervalProjection2
  obtain ⟨ψ, h⟩ := point2 e (ResidueField w.V) (mt modP_eq_zero_iff.1 n)
  obtain ⟨x, hx⟩ := A.exists_int_lift_of_reduction a ha (ψ.comp (modP p a.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  exact ⟨x, y, E, o, (valuation_eq_one_iff_residue_ne_zero2 _).2 (DFunLike.congr_fun hx r ▸ h)⟩
variable {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R} (c : ThetaRatioCoordinates a i f)
include c
theorem HasBoundedFrameCover.reduction_eq_one : modP p a.R (f i) = 1 := by
  rw [← sub_eq_zero, ← map_one (modP p a.R), ← map_sub, modP_eq_zero_iff]
  by_contra n
  obtain ⟨x, y, E, o, e⟩ := A.growthBound_scale ha n
  have : x (f i) = 1 := Subtype.ext (((c x y E o).2 i).trans (div_self (c x y E o).1.2.1))
  simp [this] at e
theorem HasBoundedFrameCover.sub2 {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : ¬ ∃ y, U C w h y) : (p : a.R) ∣ aeval f h := by_contra fun m => by
  obtain ⟨x, y, E, o, e⟩ := A.growthBound_scale ha m
  exact n ⟨y, i, (c x y E o).1, val c o h ▸ e⟩
theorem HasBoundedFrameCover.defectIdeal {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) : (p : a.R) ∣ aeval f h ↔ ¬ ∃ y, U C w h y := by
  refine ⟨fun d ⟨y₀, u₀⟩ => ?_, A.sub2 ha c⟩
  obtain ⟨𝓕, hSympForm, hFSpec, hIntCast⟩ := A.fin
  let J := fun (b : GaussianRayAgreement w C s 3) (h : MvPolynomial (Fin (C.r 3)) ℤ) => ∃ i f, ThetaRatioCoordinates b i f ∧ (p : b.R) ∣ aeval f h
  have key : ∀ b ∈ 𝒜, J b h ∨ ∃ k h, IsHomogeneous h k ∧ J b h ∧ ∃ y, U C w h y := fun b hb => by
    refine or_iff_not_imp_right.2 fun n => ?_
    obtain ⟨i', f', c'⟩ := A.projective_chart_result_of_embedding b hb
    haveI := A.dom a ha
    haveI := A.dom b hb
    obtain ⟨_, e, -⟩ := a.intervalProjection2
    obtain ⟨_, e', -⟩ := b.intervalProjection2
    refine ⟨i', f', c', modP_eq_zero_iff.1 ((map_aeval_intPolynomial _ _ _).trans (dim e e' (isAlgebraic_of_etale_unit_closure (A.eta a ha i f c)) (A.reduction_eq_one ha c) (fun k P hP z => ?_) hh
      ((map_aeval_intPolynomial _ _ _).symm.trans (modP_eq_zero_iff.2 d))))⟩
    exact (map_aeval_intPolynomial _ _ _).symm.trans (modP_eq_zero_iff.2 (A.sub2 ha c fun u => n ⟨k, P, hP, ⟨i', f', c', modP_eq_zero_iff.1 ((map_aeval_intPolynomial _ _ _).trans z)⟩, u⟩))
  have : ∃ k h, IsHomogeneous h k ∧ (∀ b ∈ 𝓕, J b h) ∧ ∃ y, U C w h y := by
    clear hIntCast
    induction 𝓕, hFSpec using Set.Finite.induction_on with
    | empty => exact ⟨k, h, hh, fun _ => False.elim, y₀, u₀⟩
    | @insert b 𝓕 _ _ ih =>
      obtain ⟨k₁, h₁, a₁, b₁, y₁, i₁, c₁, u₁⟩ := ih ((Set.subset_insert _ _).trans hSympForm)
      obtain ⟨k₂, h₂, a₂, b₂, y₂, i₂, c₂, hCTwo⟩ := (key b (hSympForm (Set.mem_insert _ _))).elim (fun j => ⟨k, h, hh, j, y₀, u₀⟩) id
      have t₁ := a₁.mul (isHomogeneous_X_pow (R := ℤ) i₁ k₂)
      have t₂ := (isHomogeneous_X_pow (R := ℤ) i₂ k₁).mul a₂
      refine ⟨_, _, t₁.mul t₂, fun b' hb' => ?_, A.paired_common_condition_proof _ _ _ t₁ t₂ ⟨y₁, i₁, c₁, by simp [thetaRatio, c₁.2.1, u₁]⟩
        ⟨y₂, i₂, c₂, by simp [thetaRatio, c₂.2.1, hCTwo]⟩⟩
      rcases hb' with rfl | hb'
      · obtain ⟨i, f, c, d⟩ := b₂
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_left _).mul_left _⟩
      · obtain ⟨i, f, c, d⟩ := b₁ b' hb'
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_right _).mul_right _⟩
  obtain ⟨k, h, hh, j, y, u⟩ := this
  obtain ⟨b, hb, x, E, o⟩ := hIntCast y (u.imp fun _ => And.left)
  obtain ⟨i, f, c, r, d⟩ := j b hb
  have := (unit_residue_iff_of_chart (c x y E o).1 hh).1 u
  rw [← val c o, valuation_eq_one_iff_residue_ne_zero2, d, map_mul, map_natCast, map_mul, residue_prime_eq_zero, zero_mul] at this
  exact this rfl
theorem HasBoundedFrameCover.perm_apply_eq_of_fixes_torsion {x y E} (o : a.On2 x y E) (σ : w.V →+* w.V) (n : ∀ z : w.V, w.V.valuation (z - σ z : ℂ) < 1)
    (e : ∀ j, σ (x (f j)) = x (f j)) : σ.comp x = x := by
  obtain ⟨y', E', o'⟩ := A.all a ha (σ.comp x)
  obtain ⟨γ, g, q⟩ := (hCompact2 c o').level2 (v := fun j => σ (x (f j))) (by simpa only [e] using hCompact2 c o)
  refine ((a.additional_joint_input_proof x y E o y).1 (subFamily_refl (a.fr x y E o).1)).unique ⟨⟨E' * γ⁻¹.1.map (Int.castRingHom ℂ),
    ((a.fr _ _ _ o').2.2 _ _).2 ⟨γ, g, q, ?_⟩⟩, fun _ => n _⟩ ⟨⟨E, o⟩, fun _ => by simp⟩
  show E' * γ⁻¹.1.map (Int.castRingHom ℂ) * γ.1.map (Int.castRingHom ℂ) = E'
  rw [Matrix.mul_assoc, ← Matrix.map_mul, γ.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
omit c
theorem HasBoundedFrameCover.pow_dvd_of_all_points (k : ℕ) {r : a.R} (h : ∀ x : a.R →+* w.V, (p : w.V) ^ k ∣ x r) : (p : a.R) ^ k ∣ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ := ih fun x => (pow_dvd_pow _ k.le_succ).trans (h x)
    refine pow_succ (p : a.R) k ▸ mul_dvd_mul_left _ (by_contra fun n => ?_)
    obtain ⟨x, -, -, -, e⟩ := A.growthBound_scale ha n
    have := h x
    rw [map_mul, map_pow, map_natCast, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at this
    obtain ⟨z, q⟩ := this
    rw [valuation_eq_one_iff_residue_ne_zero2, q, map_mul, residue_prime_eq_zero, zero_mul] at e
    exact e rfl
theorem HasBoundedFrameCover.intervalProjection2 {b : GaussianRayAgreement w C s 3} (hb : b ∈ 𝒜) {η} (h : PullsBackSolutions b a η) : (modPMap p η).Etale := by
  obtain ⟨i, f, c⟩ := A.projective_chart_result_of_embedding a ha
  refine etale_of_injective_closure _ (etale_of_unit_adjoin (A.eta a ha i f c)) (etale_of_unit_adjoin (A.eta b hb i _ (h.projective_chart_result_of_embedding c))) fun P e => ?_
  obtain ⟨k, Q, hh, t⟩ := hom i P
  rw [← t _ _ (A.reduction_eq_one ha c), ← map_aeval_intPolynomial] at e ⊢
  exact modP_eq_zero_iff.2 ((A.defectIdeal ha c hh).2 ((A.defectIdeal hb (h.projective_chart_result_of_embedding c) hh).1 (map_aeval_intPolynomial η f Q ▸ modP_eq_zero_iff.1 e)))
theorem HasBoundedFrameCover.stabilizer_proj_eq_of_cond_indep {b : GaussianRayAgreement w C s 3} (hb : b ∈ 𝒜) : ∃ c ∈ 𝒜, ∃ η η', PullsBackSolutions c a η ∧ PullsBackSolutions c b η' := by
  obtain ⟨i, f, c⟩ := A.projective_chart_result_of_embedding a ha
  obtain ⟨i', f', c'⟩ := A.projective_chart_result_of_embedding b hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := residueField_isAlgClosed9 w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), residue_prime_eq_zero])
  let k := AlgebraicClosure (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
  obtain ⟨ψ, hDvdReflect⟩ : ∃ ψ : (a.R ⧸ Ideal.span {(p : a.R)}) →+* k, Function.Injective ψ := ⟨(algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).comp
    (algebraMap _ _), fun _ _ h => IsFractionRing.injective (a.R ⧸ Ideal.span {(p : a.R)}) (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
      ((algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).injective h)⟩
  have key : ∀ n (h : MvPolynomial _ ℤ), h.IsHomogeneous n →
      (aeval (fun j => modP p b.R (f' j)) h = 0 ↔ aeval (fun j => ψ (modP p a.R (f j))) h = 0) := fun n h hh => by
    rw [← map_aeval_intPolynomial, ← map_aeval_intPolynomial ψ, ← map_aeval_intPolynomial, map_eq_zero_iff _ hDvdReflect, modP_eq_zero_iff, modP_eq_zero_iff, A.defectIdeal ha c hh, A.defectIdeal hb c' hh]
  have n : ψ (modP p a.R (f i')) ≠ 0 := by simpa [A.reduction_eq_one hb c'] using key 1 _ (isHomogeneous_X ℤ i')
  obtain ⟨ψ', e⟩ := ext (isAlgebraic_of_etale_unit_closure (A.eta b hb i' f' c')) (fun j => (ψ (modP p a.R (f i')))⁻¹ * ψ (modP p a.R (f j))) fun P => by
    obtain ⟨k, h, hh, t⟩ := hom i' P
    rw [← t _ _ (A.reduction_eq_one hb c'), ← t _ (fun j => (ψ (modP p a.R (f i')))⁻¹ * ψ (modP p a.R (f j))) (inv_mul_cancel₀ n), aeval_smul_of_isHomogeneous16 hh,
      key k h hh, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero n))]
  obtain ⟨_, intervalProjection2, -⟩ := a.intervalProjection2
  obtain ⟨_, et', -⟩ := b.intervalProjection2
  obtain ⟨χ, χ', r⟩ := exists_compatible_char_points intervalProjection2 et' ψ ψ' (ResidueField w.V)
  obtain ⟨x, hx⟩ := A.exists_int_lift_of_reduction a ha (χ.comp (modP p a.R))
  obtain ⟨x', hx'⟩ := A.exists_int_lift_of_reduction b hb (χ'.comp (modP p b.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  obtain ⟨y', E', o'⟩ := A.all b hb x'
  have r' : ∀ l, residue w.V (x (f l)) = residue w.V (x (f i')) * residue w.V (x' (f' l)) := fun l =>
    (DFunLike.congr_fun hx _).trans ((r _ _ _ (by rw [e, mul_inv_cancel_left₀ n])).trans
      (congrArg₂ _ (DFunLike.congr_fun hx _).symm (DFunLike.congr_fun hx' _).symm))
  have n' : residue w.V (x (f i')) ≠ 0 := left_ne_zero_of_mul (r' i ▸ (DFunLike.congr_fun hx (f i)).trans_ne (by
    rw [RingHom.comp_apply, A.reduction_eq_one ha c, map_one]; exact one_ne_zero))
  have ch : LocalAlgebraicChart w C i' y := of_U ⟨i, (c x y E o).1, by rw [← val c o, aeval_X]; exact (valuation_eq_one_iff_residue_ne_zero2 _).2 n'⟩
  obtain ⟨x'', ⟨⟨E'', hE⟩, -⟩, -⟩ := (b.additional_joint_input_proof x' y' E' o' y).1 (A.red y' y i' (c' x' y' E' o').1 ch fun j => by
    have := (residue_eq_zero_iff10 (x' (f' j) - ⟨_, ch.2.2.1 j⟩)).2 (by
      rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ n' ?_
      rw [← r', ← map_mul]
      refine congrArg _ (Subtype.ext ?_)
      have := ch.2.1
      rw [MulMemClass.coe_mul, (c x y E o).2, (c x y E o).2]; field_simp)
    rwa [AddSubgroupClass.coe_sub, (c' x' y' E' o').2] at this)
  exact A.meet a ha b hb x x'' y E E'' o hE
theorem HasBoundedFrameCover.modularAction (levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction) {b : GaussianRayAgreement w C s 3} (hb : b ∈ 𝒜) {i f i' f'} (c : ThetaRatioCoordinates a i f) (c' : ThetaRatioCoordinates b i' f') {W k : Type}
    [CommRing W] [Field k] [IsAlgClosed k] (hAdicComplete2 : IsAdicComplete (Ideal.span {(p : W)}) W) (e : (W ⧸ Ideal.span {(p : W)}) ≃+* k)
    (x : a.R →+* W) (hDvdReflect : ∀ r, (p : W) ∣ x r → (p : a.R) ∣ r) :
    ∃ x' : b.R →+* W, (∀ r, (p : W) ∣ x' r → (p : b.R) ∣ r) ∧ ∀ l, x (f l) = x (f i') * x' (f' l) := by
  obtain ⟨d, hd, η, η', v, v'⟩ := A.stabilizer_proj_eq_of_cond_indep ha hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := A.dom d hd
  obtain ⟨ψ, q, jk⟩ := matrix_ext_of_dot_mul_vec (A.intervalProjection2 ha hd v) (e.toRingHom.comp (modPMap p x)) (e.injective.comp ((injective_iff_map_eq_zero _).2 fun r h => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact modP_eq_zero_iff.2 (hDvdReflect r (modP_eq_zero_iff.1 h))))
  have q' : ∀ r, modP p W (x r) = e.symm (ψ (modP p d.R (η r))) := fun r => e.eq_symm_apply.2 (DFunLike.congr_fun q (modP p a.R r)).symm
  obtain ⟨φ, intervalProjection2, hPhi⟩ := a.intervalProjection2
  obtain ⟨ζ, ⟨hTraceBounds, hTopGram⟩, -⟩ := levelSubgroupEtaleReduction_holds p _ d.R (fun i => η (a.t i)) ⟨d.eq_one_of_pow_eq_one_of_reduction, d.torsion_bound_of_projection_inputs⟩ ⟨_, etale_comp4 intervalProjection2 (A.intervalProjection2 ha hd v), fun i => congrArg _ (hPhi i)⟩
    W _ hAdicComplete2 (Ideal.mem_span_singleton_self _) ((e.symm.toRingHom.comp ψ).comp (modP p d.R)) (fun i => x (a.t i)) fun i => q' _
  obtain rfl : ζ.comp η = x := (levelSubgroupEtaleReduction_holds p _ a.R a.t ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ a.intervalProjection2 W _ hAdicComplete2 (Ideal.mem_span_singleton_self _) ((modP p W).comp x)
    (fun i => x (a.t i)) fun _ => rfl).unique ⟨RingHom.ext fun r => (DFunLike.congr_fun hTraceBounds (η r)).trans (q' r).symm, hTopGram⟩ ⟨rfl, fun _ => rfl⟩
  refine ⟨ζ.comp η', fun r h => modP_eq_zero_iff.1 (injective_of_etale_domain (A.intervalProjection2 hb hd v') (jk (e.symm.injective ?_))), fun l => ?_⟩
  · rw [map_zero, map_zero, map_zero]
    exact (DFunLike.congr_fun hTraceBounds (η' r)).symm.trans (modP_eq_zero_iff.2 h)
  · refine (congrArg ζ (sub_eq_zero.1 ((composeLeft.1 d.torsion_bound_of_projection_inputs).1 _ fun n => A.pow_dvd_of_all_points hd n fun ξ => ?_))).trans (map_mul _ _ _)
    obtain ⟨y, E, o⟩ := A.all d hd ξ
    have := (v'.projective_chart_result_of_embedding c' ξ y E o).1.2.1
    rw [sub_zero, map_sub, map_mul, show ξ (η (f l)) = ξ (η (f i')) * ξ (η' (f' l)) from Subtype.ext (by
      rw [MulMemClass.coe_mul, (v.projective_chart_result_of_embedding c ξ y E o).2, (v.projective_chart_result_of_embedding c ξ y E o).2, (v'.projective_chart_result_of_embedding c' ξ y E o).2]; field_simp), sub_self]
    exact dvd_zero _
omit A ha hp in
theorem translate_one3 (y : Vec2 D.n ℝ) : translateWitt (D := D) (D' := D) 1 y = y := by
  rw [translateWitt, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
omit A ha in
theorem uniform_flag_bound_of_step (levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction) (e : LatticeModel.Environment D C p)
    (exists_int_lift_of_reduction : ∀ a ∈ e.𝒜 3, ∀ x : a.R →+* ResidueField e.w.V, ∃ x' : a.R →+* e.w.V, (residue e.w.V).comp x' = x) :
    HasBoundedFrameCover e.𝒢 e.𝔱 (e.𝒜 3) := by
  have hOver : ∀ {c a : GaussianRayAgreement e.w C e.s 3} {η g}, Over c a η g 1 → PullsBackSolutions c a η := fun h x y E o =>
    let ⟨_, E', _, o', _⟩ := h.2.2.2 x y E o; ⟨E', translate_one3 y ▸ o'⟩
  have un : ∀ {h y}, UniformResiduesBelowDepth e.w C (map (algebraMap ℤ _) h) y ↔ U C e.w h y := fun {h y} =>
    exists_congr fun i => and_congr_right fun _ => by rw [aeval_map_algebraMap]
  have ws : ∀ {h}, (∃ y, U C e.w h y) → ∃ y ∈ D.subspaceSlice ⊤ D.y₀, UniformResiduesBelowDepth e.w C (map (algebraMap ℤ _) h) y := fun ⟨y, u⟩ =>
    ⟨y, ⟨u.elim fun _ c => c.1.1, (Pi.basisFun ℝ _).sum_repr (y - D.y₀) ▸ sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by simp [countable_algebraicClosure_rat, Pi.single_apply, apply_ite]⟩)⟩, un.2 u⟩
  have hCover : ∀ y, inSomeLocalChart e.w C y → ∃ a ∈ e.𝒜 3, ∃ g ∈ e.𝒢, ∃ j x E, LiftsSolutions a g j ∧ a.On2 x y E := fun y h => by
    obtain ⟨g, hg, x, E, o, m⟩ := e.local_spec_transfer.2.2.2.cast_val_of_dvd p hp.out e.fix.1 e.w y h
    obtain ⟨a, ha, j, x', q, -, -, on⟩ := e.approxData.hGlb g hg (x.codRestrict e.w.V m) y E o
    exact ⟨a, ha, g, hg, j, x', E, fun x y E o => ⟨E, (on x y E).1 o⟩, (on x' y E).2 (q.symm ▸ o)⟩
  refine ⟨e.approxData.all, fun a h => (e.approxData.phi _ a h).1, fun a h => (e.approxData.fn _ a h).imp fun _ => Exists.imp fun _ => And.left,
    e.approxData.eta _, e.approxData.fin 1 (Nat.coprime_one_left p), hCover, fun k h h' a b c d => ?_,
    fun y y' i a b c => (e.exists_iterated_contraction.red y y').2 ⟨i, a, b, c⟩, fun a ha b hb x x' y E E' o o' => ?_, ?_, exists_int_lift_of_reduction⟩
  · obtain ⟨_, α, -, -, -, -, u⟩ := e.exists_iterated_contraction.dense.1 k _ _ (a.map _) (b.map _) (ws c) (ws d)
    exact ⟨_, un.1 (by rwa [_root_.map_mul])⟩
  · obtain ⟨c, hc, η, η', _, _, _, v, v', -⟩ := e.approxData.meet _ a ha b hb x x' y E E' o o'
    exact ⟨c, hc, η, η', hOver v, hOver v'⟩
  obtain ⟨k, h, -, ⟨i, ch, -⟩, -⟩ := e.exists_iterated_contraction.hLiftCongr.2
  obtain ⟨a, ha, g, hg, j, x, E, hAGj, on⟩ := hCover D.y₀ ⟨i, ch⟩
  haveI := (e.approxData.phi _ a ha).1
  haveI : CharP (a.R ⧸ Ideal.span {(p : a.R)}) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (modP p a.R), modP_eq_zero_iff])
  obtain ⟨φ, ⟨q, -⟩, -⟩ := levelSubgroupEtaleReduction_holds p _ a.R a.t ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ a.intervalProjection2 a.R _ a.torsion_bound_of_projection_inputs (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => a.t i ^ p) fun i => by simp [frobenius_def]
  have hLift : Lift a φ := fun f => Ideal.Quotient.eq.1 (by simpa [frobenius_def] using DFunLike.congr_fun q f)
  have h1 : D.Hom D 1 := ⟨fun x => by simp, fun y hy => (congrArg (· ∈ D.X) (translate_one3 y)).mpr hy⟩
  have hk : IsBoundedIsogeny D D 1 1 := by
    refine ⟨one_pos, h1, 1, h1, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp
  obtain ⟨b, hb, η, c, x', φ', v, -, -, l', fl⟩ := e.approxData.can _ a ha φ x _ E hLift on
    (e.approxData.hs _ a ha φ 1 1 x E hLift (Nat.coprime_one_left p) hk ((translate_one3 _).symm ▸ on))
  obtain ⟨⟨n, hn⟩, t, -⟩ := e.exists_iterated_contraction.bounded_equiv_of_indep_specialization
  refine ⟨b, hb, g, hg, η.comp j, φ', e.δ, n, fun x y E o => (hOver v x y E o).elim fun _ => hAGj _ _ _, l', hn, t, fun x y E o => ?_⟩
  obtain ⟨γ, hγ, -, _, E', -, o', -⟩ := e.approxData.ord b hb φ' l' fl x y E o
  have : translateWitt (D := D) (D' := D) (e.δ * queryKey γ.1) y = translateWitt (D := D) (D' := D) e.δ (act2 γ y) := by
    rw [translateWitt, translateWitt, act2, mulVec_mulVec]
    congr 1
    ext i j
    simp [mul_apply]
  exact ⟨γ, hγ, E', this ▸ o'⟩

end PureShimura2.AdicBranch.IsAdStable
