/- Reading edition
Relates degree-bounded definable sets to closed sets, shows stability under adding
equations, proves orbit invariance of form zero sets, and assembles the component bound
statement.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.SpecialPoints.O.OptimalSubvarietyPullbackTransfer
import P.SpecialSubvarieties.T.TopLevelAssemblyLemmas
import P.SpecialSubvarieties.F.FrameTransportUnderAutomorphisms
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.OptimalityTransfer
open Set MvPolynomial Siegel4.Top
open Siegel4.uniformThetaSelfBound (closed_iff_separating)
open GrowthBounds (CoordDual IsCutOutByThetaEquations)
open GrowthBounds.U (Sub OptimalWithin2 logT)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open Siegel2
variable {g M b b' : ℕ} {Y : Set (CoordinateFamily g)}
theorem coordDual_mono {κ : Type} {P : MvPolynomial κ ℂ} (l : b ≤ b') (h : CoordDual univ b P) : CoordDual univ b' P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem cut_out_mono2 (l : b ≤ b') (h : IsCutOutByThetaEquations univ M b Y) : IsCutOutByThetaEquations univ M b' Y := h.imp fun _ k => ⟨fun P m => coordDual_mono l (k.1 P m), k.2⟩
theorem definable_inter_zero (h : IsCutOutByThetaEquations univ M b Y) {Θ} (t : CoordDual univ b Θ) : IsCutOutByThetaEquations univ M b {σ ∈ Y | eval (thetaConstantAtLevel M σ) Θ = 0} := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨insert Θ 𝒢, forall_mem_insert.2 ⟨t, a⟩, Set.ext fun σ => ⟨fun m => ⟨m.1.1, forall_mem_insert.2 ⟨m.2, m.1.2⟩⟩,
    fun m => ⟨⟨m.1, fun P u => m.2 P (.inr u)⟩, m.2 Θ (.inl rfl)⟩⟩⟩
theorem closed_of_definable (h : IsCutOutByThetaEquations univ M b Y) : Closed2 (thetaForms M) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (thetaConstantAtLevel M τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem definable_of_closed (no : F.NoetherianClosedSystem (siegelProof g) (thetaForms M)) (h : Closed2 (thetaForms M) Y) : ∃ b, IsCutOutByThetaEquations univ M b Y := by
  obtain ⟨s, k⟩ := closed_iff_separating.1 h
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, IsCutOutByThetaEquations univ M b Z) ∧ Y ⊆ Z} ⟨siegelProof g, ⟨0, ∅, by simp, by simp⟩, s⟩
    fun Z z => z.1.elim fun _ => closed_of_definable
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, P, p, q, rfl⟩, v, w⟩ := k σ ((closed_iff_separating.1 (closed_of_definable c)).1 u) n
  exact v (m ⟨⟨_, definable_inter_zero (cut_out_mono2 (le_max_left b e) c) ⟨⟨e, le_max_right b e, p⟩, q⟩⟩, fun x y => ⟨l y, w x y⟩⟩ (sep_subset _ _) u).2
theorem subset_orbit2 (routing_lower_bound : GramDeterminantBounds) (E : Set (CoordinateFamily g)) : E ⊆ orbitSet (diagonal_equalizer_stable g M) E := fun x u => ⟨1, one_mem _, x, u, (action_one routing_lower_bound x).symm⟩

theorem derive_level_vanishing_bound (f : GrowthBounds.IsTrivialOn) (alg : LieDomainAlgebraicityAndIrreducibility) : IterationCountBound := fun g M a C S V L _ le unmatched_card_bound_of_mixing s c l o => by
  obtain ⟨-, hMaxEq, hSample, hPeriod, hPeriodAlt⟩ := f.hNSucc _ _ _ (f.hFieldInput _ _ _ _ _ (f.bounded8 g M _ L.1)).1
  have d : dim (thetaForms M) S < g ^ 2 + 2 := by
    obtain ⟨τ, t⟩ := s.2.1
    have u := (closed_iff_separating.1 s.1).1
    obtain ⟨-, -, 𝔰, a, b, e⟩ := (f.hStabilizer g τ).2.2.2 (u t)
    obtain ⟨n, w, -⟩ := (f.hStabilizer g τ).2.1 𝔰 a
    refine ((hPeriod _ _ (u.trans ((b.symm.trans w).le.trans (subset_orbit2 f.hLTwo _)))).trans_eq (((alg g M _ L.1).1 𝔰 τ n).2.trans e)).trans_lt
      (Nat.div_lt_of_lt_mul ?_)
    nlinarith [Nat.le_mul_self g]
  obtain ⟨t1, t2, hOpt⟩ := finite_and_card_bound_of_rank_lt (O := fun Z => {W | OptimalWithin2 M Z W}) (T := fun Y => {W | OptimalWithin2 M V W ∧ W ⊆ Y}) (P := fun Y => Sub M Y ∧ Y ⊆ S)
    (levelPred := IsCutOutByThetaEquations univ M) (r := dim (thetaForms M)) (a := a) le cut_out_mono2 unmatched_card_bound_of_mixing (fun b Y u p y => (em (Y ⊆ V)).imp (fun v W w => ⟨w.1.1, w.2, fun W' i j k => w.1.2.2 W' i j (k.trans v)⟩)
      fun v => by
        obtain ⟨Θ, t, ⟨σ, m, n⟩, z⟩ := o.2 Y p.1 p.2 v
        have k := definable_inter_zero y (coordDual_mono u t)
        refine ⟨_, k, fun W w => have i := w.2.1.trans (sep_subset _ _)
          ⟨⟨w.1, i.trans p.2⟩, (hPeriodAlt W w.1).2 Y p.1 ⟨i, fun j => n (w.2.1 (j m)).2⟩⟩, fun W w => ?_⟩
        obtain ⟨q, e⟩ := hMaxEq _ (closed_of_definable k)
        obtain ⟨Z, i, j⟩ := (hSample _ q fun _ h => h.1.1.1).2 W w.1.1 fun x h => e.le ⟨w.2 h, z x ⟨w.2 h, w.1.2.1 h⟩⟩
        exact mem_biUnion (show OptimalWithin2 M _ Z from ⟨i.1.1, i.1.2, fun W' r s t => absurd (i.2 ⟨r, t⟩ s.1) s.2⟩) ⟨w.1, j⟩)
    _ a S le_rfl ⟨s, subset_rfl⟩ c d
  have e : {W | OptimalWithin2 M V W} ⊆ {W | OptimalWithin2 M V W ∧ W ⊆ S} := fun W w => ⟨w, w.2.1.trans l⟩
  exact ⟨t1.subset e, (ncard_le_ncard e t1).trans t2, fun W w => cut_out_mono2 (Nat.le_self_pow (by simp) _) (hOpt W (e w))⟩

theorem exists_subalgebra_eq_orbit_domain (f : GrowthBounds.IsTrivialOn) (locUnif : LocalUniformization) (hTransfer47 : LocalFinitenessAndTranslateLifting) (L : logT g M) {𝔥 : Lie g} {τ} (h : IsAdmissibleExtension 𝔥 τ) (t1 : IsSpecialSet (diagonal_equalizer_stable g M) Y)
    (t2 : Y ⊆ orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥)) : ∃ 𝔨 ≤ 𝔥, (domain2 𝔨).Nonempty ∧ Y = orbitSet (diagonal_equalizer_stable g M) (domain2 𝔨) := by
  have routing_lower_bound := f.hLTwo
  obtain ⟨hSub, hBound, -, ad, -⟩ := (f.hStabilizer g τ).2.1 𝔥 h
  obtain ⟨𝔨, x, hxMem, rfl⟩ := ((f.reduction_spec g M _ L.1).1 Y).1 t1
  obtain ⟨s, s1, s2⟩ := ((hTransfer47 g 𝔥 τ hSub).2 (diagonal_equalizer_stable g M)).2 𝔨 x ((f.hStabilizer g x).2.1 𝔨 hxMem).1 (hBound ▸ (subset_orbit2 routing_lower_bound _).trans t2)
  obtain ⟨c1, -, c2⟩ := f.hRouting2 g _ ((routing_lower_bound g).2.1 s⁻¹).1
  obtain ⟨kPrime, c⟩ := c1 𝔨
  obtain ⟨-, -, hScaled, hTagCap, -⟩ := (c2 𝔨 kPrime c).2.2 x hxMem.1
  obtain ⟨-, hFirstCard, -, hCostLe, -⟩ := (f.hStabilizer g _).2.1 kPrime (hScaled hxMem)
  rw [← hFirstCard, ← _root_.funext ((routing_lower_bound g).1 (s⁻¹).1)] at hTagCap
  rw [← hBound] at s2
  have hInfDomainEq : domain2 (kPrime ⊓ 𝔥) = domain2 kPrime := (domain_mono2 inf_le_left).antisymm fun y u => by
    obtain ⟨m1, hLe⟩ := (locUnif g).2.2.2.2 y u.1
    refine domain_mono2 (le_inf (hLe _ ((hCostLe y).1 u).2.2) (hLe _ ((ad y).1 ?_).2.2)) ((((f.hStabilizer g y).2.1 _ m1).2.2.2.1 y).2 m1)
    obtain ⟨z, hOneLeZ2, rfl⟩ := hTagCap.superset u
    obtain ⟨z', hZPrimeMem, rfl⟩ := s2 hOneLeZ2
    rwa [action_inv_action routing_lower_bound s hZPrimeMem.1]
  refine ⟨kPrime ⊓ 𝔥, inf_le_right, hInfDomainEq.symm ▸ ⟨_, (hCostLe _).2 (hScaled hxMem)⟩, hInfDomainEq.symm ▸ Subset.antisymm
    (fun _ ⟨t, t1, y, theta_mem_projective_cone, e⟩ => ⟨t * s, mul_mem t1 s1, _, hTagCap.subset ⟨y, theta_mem_projective_cone, rfl⟩, by
      rw [← action_mul routing_lower_bound _ _ theta_mem_projective_cone.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, theta_mem_projective_cone, e⟩ => ?_⟩
  obtain ⟨z, hOneLeZ2, rfl⟩ := hTagCap.superset theta_mem_projective_cone
  exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, hOneLeZ2, e.trans (action_mul routing_lower_bound _ _ hOneLeZ2.1).symm⟩
end

open PureShimura2
open Siegel2 (diagonal_equalizer_stable thetaForms)
theorem gammaOrbit_frameZeroSet {D : Datum2} {Λ : Subgroup (IntGL D.n)} (hIsAutOfLam : ∀ γ ∈ Λ, IsAut2 D.L D.y₀ γ) {k f} (h : IsForm2 D.L D.y₀ Λ k f) :
    orbitSet Λ (frameZeroSet D f) = frameZeroSet D f := by
  have o : ∀ y : Vec2 D.n ℝ, act2 1 y = y := fun y => by simp [act2]
  refine Subset.antisymm ?_ fun y m => ⟨1, one_mem _, y, m, (o y).symm⟩
  rintro _ ⟨γ, l, y, m, rfl⟩
  refine ⟨(hIsAutOfLam γ l).2.le ⟨y, m.1, rfl⟩, fun B b => (h.inv _ (inv_mem l) _ B b).symm.trans (m.2 _ ?_)⟩
  have := HermitianTransfer.FrameTransport.frame_of_aut (hIsAutOfLam _ (inv_mem l)) b
  rwa [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, o] at this

theorem component_bounds_assembly (f : GrowthBounds.IsTrivialOn) (l1 : Siegel2.coefficientNorm2) (locUnif : Siegel2.LocalUniformization) (hTransfer47 : Siegel2.LocalFinitenessAndTranslateLifting) (lv : PureShimura2.F.CanonicalHeights2) (periodPoints2 : HermitianTransfer.DomainPointsHaveHermitianLifts) (lie_slices_compatibility : HermitianTransfer.LieSlicesAndActionCompatibility) : ComponentBoundsAssembly := by
  intro D g m c τ M Λ a w F hIgnore L lam hStepDo wl hWeights off unmatched_card_bound_of_mixing
  have routing_lower_bound := f.hLTwo
  have hHeight := f.bounded8 g M _ L.1
  have no := (f.hFieldInput _ _ _ _ _ hHeight).1
  have s0 := (f.hDyadicTheta _ _ _ _ _ _ _ _ _ hHeight (f.hSiegelLift g M _ L.1 L.2)).1
  have inv := (f.hSecondAux2 g M _ L.1).2.2.2.2.2.1
  obtain ⟨x1, hx1, -⟩ := lie_slices_compatibility _ _ _ _ _ c D.mem
  have hComp := hIgnore _ (mem_connectedComponentIn D.mem)
  have on : ∀ σ ∈ Siegel2.domain2 c.logHeight2, ∃ x ∈ D.X, τ x = σ := fun σ h =>
    let ⟨x, u, o⟩ := periodPoints2 _ _ _ _ _ c D.mem σ h; ⟨x, u, (l1 g).2.1 (hIgnore x u).1.1 h.1 ((hIgnore x u).2.trans o.2.symm)⟩
  have hIsAutOfLam : ∀ γ ∈ Λ, IsAut2 D.L D.y₀ γ := fun γ h => let ⟨_, _, t⟩ := (lam.1 γ).1 h; (((lv D 3).1 γ).1 t.1).1
  have hActInvariant : ∀ γ ∈ Λ, ∀ x ∈ D.X, act2 γ x ∈ D.X := fun γ h x u => (hIsAutOfLam γ h).2.le ⟨x, u, rfl⟩
  have key : ∀ E ⊆ D.X, restrictedPreimage D.X τ (Siegel2.orbitSet (diagonal_equalizer_stable g M) (τ '' E)) = orbitSet Λ E := fun E h => Set.ext fun x => by
    constructor
    · rintro ⟨u, δ, d, _, ⟨y, v, rfl⟩, e⟩
      obtain ⟨γ, t⟩ := lam.2 δ d y (h v) x u e
      have l := (lam.1 γ).2 ⟨δ, d, t⟩
      exact ⟨γ, l, y, v, HermitianTransfer.B.affine_representation_injective c ((hIgnore x u).2.symm.trans ((congrArg Siegel2.hcLe2 (e.trans (t.2 y (h v)).symm)).trans
        (hIgnore _ (hActInvariant γ l y (h v))).2))⟩
    · rintro ⟨γ, l, y, v, rfl⟩
      obtain ⟨δ, d, t⟩ := (lam.1 γ).1 l
      exact ⟨hActInvariant γ l y (h v), δ, d, _, ⟨y, v, rfl⟩, t.2 y (h v)⟩
  have im : ∀ 𝔨 ≤ c.logHeight2, ∀ U, (∀ σ x, c.Corresponds σ x → (σ ∈ Siegel2.domain2 𝔨 ↔ x ∈ domain2 D.L D.y₀ U)) → τ '' domain2 D.L D.y₀ U = Siegel2.domain2 𝔨 :=
    fun 𝔨 l U k => Subset.antisymm (image_subset_iff.2 fun x u => (k _ x (hIgnore x u.1)).2 u) fun σ u => by
      obtain ⟨x, v, rfl⟩ := on σ (domain_mono2 l u)
      exact ⟨x, (k _ x (hIgnore x v)).1 u, rfl⟩
  have hS : Siegel2.IsSpecialSet (diagonal_equalizer_stable g M) (Siegel2.orbitSet (diagonal_equalizer_stable g M) (Siegel2.domain2 c.logHeight2)) := ⟨_, ⟨_, hComp.1⟩, rfl⟩
  have hTauMem : ∀ x ∈ D.X, τ x ∈ Siegel2.orbitSet (diagonal_equalizer_stable g M) (Siegel2.domain2 c.logHeight2) := fun x u => subset_orbit2 routing_lower_bound _ (hIgnore x u).1
  have sp : ∀ Y, IsSpecialSet D.L D.y₀ Λ Y ↔ ∃ T, Siegel2.IsSpecialSet (diagonal_equalizer_stable g M) T ∧ T ⊆ Siegel2.orbitSet (diagonal_equalizer_stable g M) (Siegel2.domain2 c.logHeight2) ∧ Y = restrictedPreimage D.X τ T := by
    refine fun Y => ⟨fun ⟨U, s, n, e⟩ => ?_, fun ⟨T, t1, t2, e⟩ => ?_⟩
    · obtain ⟨𝔨, l, k⟩ := x1 U s
      have i := im 𝔨 l U k
      exact ⟨_, ⟨𝔨, i ▸ n.image τ, rfl⟩, fun _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, domain_mono2 l v, e⟩,
        e.trans ((key _ (sep_subset _ _)).symm.trans (congrArg (fun E => restrictedPreimage D.X τ (Siegel2.orbitSet (diagonal_equalizer_stable g M) E)) i))⟩
    · obtain ⟨𝔨, l, n, rfl⟩ := exists_subalgebra_eq_orbit_domain f locUnif hTransfer47 L (HermitianTransfer.B.scaleFilter locUnif hComp) t1 t2
      obtain ⟨U, s, k⟩ := hx1 𝔨 l n
      rw [← im 𝔨 l U k] at n e
      exact ⟨U, s, n.of_image, e.trans (key _ (sep_subset _ _))⟩
  have le : ∀ Z Z', Siegel2.Closed2 (thetaForms M) Z → Siegel2.Closed2 (thetaForms M) Z' → Z ⊆ Siegel2.orbitSet (diagonal_equalizer_stable g M) (Siegel2.domain2 c.logHeight2) →
      restrictedPreimage D.X τ Z ⊆ restrictedPreimage D.X τ Z' → Z ⊆ Z' := fun Z Z' z z' u v σ h => by
    obtain ⟨s, s1, y, theta_mem_projective_cone, rfl⟩ := u h
    obtain ⟨x, t, rfl⟩ := on y theta_mem_projective_cone
    exact (inv Z' z').subset ⟨s, s1, _, (v ⟨t, (inv Z z).subset ⟨s⁻¹, inv_mem s1, _, h, (action_inv_action routing_lower_bound s theta_mem_projective_cone.1).symm⟩⟩).2, rfl⟩
  have cS := closed_iff_separating.1 (s0.1 _ hS).1
  generalize Siegel2.orbitSet (diagonal_equalizer_stable g M) (Siegel2.domain2 c.logHeight2) = S at *
  have mk : ∀ T : Set (Frame2 D.L D.y₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm2 D.L D.y₀ Λ k f) →
      Siegel2.Closed2 (thetaForms M) {σ ∈ S | ∀ f ∈ T, σ ∈ Siegel2.orbitSet (diagonal_equalizer_stable g M) (τ '' frameZeroSet D f)} ∧
      restrictedPreimage D.X τ {σ ∈ S | ∀ f ∈ T, σ ∈ Siegel2.orbitSet (diagonal_equalizer_stable g M) (τ '' frameZeroSet D f)} =
        {J ∈ hermitianDomain2 D.L D.y₀ | ∀ f ∈ T, ∀ B, IsAdaptedFrame2 D.L D.y₀ J B → f B = 0} := fun T t => by
    have z : ∀ f ∈ T, restrictedPreimage D.X τ (Siegel2.orbitSet (diagonal_equalizer_stable g M) (τ '' frameZeroSet D f)) = frameZeroSet D f := fun f u => (t f u).elim fun _ k =>
      (key _ (sep_subset _ _)).trans (gammaOrbit_frameZeroSet hIsAutOfLam k)
    refine ⟨closed_iff_separating.2 ⟨(sep_subset _ _).trans cS.1, fun σ u n => ?_⟩, Set.ext fun x => and_congr_right fun u =>
      ⟨fun v f i => ((z f i).le ⟨u, v.2 f i⟩).2, fun v => ⟨hTauMem x u, fun f i => ((z f i).ge ⟨u, v f i⟩).2⟩⟩⟩
    by_cases s : σ ∈ S
    · obtain ⟨f, i, j⟩ := not_forall₂.1 fun v => n ⟨s, v⟩
      obtain ⟨k, q⟩ := t f i
      exact ((closed_iff_separating.1 (off k f q).1).2 σ u j).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y (r.2 f i)⟩
    · exact (cS.2 σ u s).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y r.1⟩
  rintro V ⟨T₀, t₀, e₀⟩
  refine ⟨(definable_of_closed no (mk T₀ t₀).1).elim fun b k => ⟨_, (congrArg (CutOutInWeight2 D.L D.y₀ Λ (w b)) ((mk T₀ t₀).2.trans e₀.symm)).mp (hWeights b _ k)⟩,
    fun δ ⟨T, t, e⟩ => ?_⟩
  clear e₀
  obtain ⟨v1, v2⟩ := mk T fun f u => (t f u).imp fun _ k => k.2
  obtain ⟨f1, f2, hUnmatched⟩ := unmatched_card_bound_of_mixing δ _ (sep_subset _ _) ⟨v1, fun Y y s n => by
    obtain ⟨f, i, j⟩ := not_forall₂.1 fun v : ∀ f ∈ T, Y ⊆ Siegel2.orbitSet (diagonal_equalizer_stable g M) (τ '' frameZeroSet D f) => n fun σ u => ⟨s u, fun f i => v f i u⟩
    obtain ⟨k, l, q⟩ := t f i
    exact ((off k f q).2 Y y s j).imp fun Θ v => ⟨coordDual_mono (hStepDo l) v.1, v.2.1, fun σ u => v.2.2 σ ⟨u.1, u.2.2 f i⟩⟩⟩
  have i := first_joint_of_inputs (X := D.X) (τ := τ) (approxClosure := Closed2 D.L D.y₀ Λ) (closedPred := Siegel2.Closed2 (thetaForms M)) (S := S) (fun Z z => (definable_of_closed no z).elim fun b k => (hWeights b Z k).imp fun _ u =>
    ⟨fun f i => (u.1 f i).imp fun _ k => k.2, u.2⟩) (fun Y ⟨T, t, e⟩ => ⟨_, (mk T t).1, sep_subset _ _, (mk T t).2.trans e.symm⟩)
    le no.empty no.union sp hS (fun T t => (s0.1 T t).1) s0.2 (f.hNSucc _ _ _ no).2.2.2.1 v1 (sep_subset _ _)
  rw [v2, ← e] at i
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans (wl _))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, hWeights _ W (hUnmatched W u), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩

end PureShimuraBounds2.B.OptimalityTransfer
