import ZilberPink.Modular.MainTheorems.Tower
import ZilberPink.Modular.ModularTorusCounting.DescentLemmas
import ZilberPink.Modular.ModularTorusCounting.LowerDescent
import ZilberPink.Modular.PointCounting.MaximalCounterexample
import ZilberPink.Siegel.PointCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelZilberPink.Count.D

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.MixedModularTorusCount ZilberPinkModular.MixedModularTorusCount.DescUses ZilberPinkModular.MixedModularTorusCount.DescLower

def HasArcFromIntegralDatum (M : Model) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ d₀ : M.ι → ℤ, M.Gd m d₀ p ∧ SiegelZilberPink.Count.Germ (M.Rl m) d₀ p

def Run (M : Model) (S : Seq M.K 0) (g : Chc M) : Prop :=
  EventuallyForAllInSeq S (fun m x => M.Gd m (g m x) x.1 ∧ ¬ HasArcFromIntegralDatum M m x.1)

structure ModelRelationsCompatible (M : Model) : Prop where
  R_zero : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.Rl m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.Gd m d ζ → M.Gd m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (cZ d') (M.R l m ζ) = 0) → M.Gd m d' ζ

structure WeakFrameProperties {M : Model} (Fr : Frm M) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (Fr.emb m) (S m : Set (X M.K 0))
  base : Base T (Fr.ModelFrameCoordinatePoints S)
  gen_inF : ∀ i, InF T (Fr.ModelFrameCoordinatePoints S) (Fr.f i)
  gen_zero : ∀ i, EventuallyForAllInSeq (Fr.ModelFrameCoordinatePoints S) (fun m x => Fr.f i m x = 0)
  gen_poly : ∀ e, ∃ i, ∀ m x, Fr.f i m x = MvPolynomial.eval (Fr.gOf m x) (Pm e m)
  g_at : ∀ m, ∀ x ∈ S m, Fr.gOf m (Fr.emb m x) = cZ (g m x)
  z_at : ∀ m, ∀ x ∈ S m, Fr.zeta m (Fr.emb m x) = x.1
  indexMap_injective : Function.Injective Fr.eg
  g_aff : ∀ m x (e : M.ι), Fr.gOf m x e = (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (Fr.eg e)
  zeta_aff : ∃ C : ℝ, ∀ᶠ m in Hy, ∃ (ζ0 : Fin M.K → ℂ) (Lz : X Fr.Nt Fr.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, Fr.zeta m x = ζ0 + Lz x) ∧ ∀ x, ‖Lz x‖ ≤ T m ^ C * ‖x‖
  E_eq : ∀ m x, x.2 = fun i => ∑ j, ((Fr.Mp i j : ℚ) : ℂ) * Fr.zeta m x j
  ell_eq : Fr.ℓ + Module.finrank ℚ Λ = M.K
  Mp_indep : ∀ κ : Fin Fr.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • Fr.Mp i) ∉ Λ
  ℓ1_le : Fr.ℓ1 ≤ Fr.ℓ
  h_const : ∀ᶠ m in Hy, ∀ x ∈ Fr.ModelFrameCoordinatePoints S m, ∀ x' ∈ Fr.ModelFrameCoordinatePoints S m, Fr.h m x = Fr.h m x'
  encode : ∀ᶠ m in Hy, ∀ x₀ ∈ Fr.ModelFrameCoordinatePoints S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Fr.f i m x = 0) →
    Fr.h m x = Fr.h m x₀ → M.Rl m (Fr.gOf m x) (Fr.zeta m x)
  rigid : ∀ᶠ m in Hy, ∀ x₀ ∈ Fr.ModelFrameCoordinatePoints S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Fr.f i m x = 0) →
    Fr.h m x = Fr.h m x₀ → Fr.gOf m x = Fr.gOf m x₀ → Fr.zeta m x = Fr.zeta m x₀ → x = x₀

def ChartFrameExists (M : Model) (T : ℕ → ℝ) : Prop :=
  ∀ (S : Seq M.K 0) (g : Chc M), ZilberPinkModular.GL.TT T → Run M S g → Big T S → ZilberPinkModular.GL.HasStableLocalForms T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, EventuallyForAllInSeq S (fun m x => MvPolynomial.eval (cZ (g m x)) (Pm e m) = 0)) →
    ∃ (S' : Seq M.K 0) (Fr : Frm M), IsSubsequenceOfSets S' S ∧ Big T S' ∧ WeakFrameProperties Fr T S' g (ZilberPinkModular.GL.Loc T S) Pm

def G3p : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M),
    ZilberPinkModular.GL.TT T → WeakFrameProperties Fr T S g Λ Pm →
    (Big T S → Big T (Fr.ModelFrameCoordinatePoints S)) ∧
    (∀ (k : ℕ) (J0e : Fin k → M.ι), EventuallyForAllInSeq (Fr.ModelFrameCoordinatePoints S) (ScaledCoordinatesIntegral T (Fr.eg ∘ J0e))) ∧
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) → Big T S' →
      IsSubsequenceOfSets (Fr.pull S S') S ∧ Big T (Fr.pull S S')

def G3w : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M),
    ZilberPinkModular.GL.TT T → WeakFrameProperties Fr T S g Λ Pm → ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) → Wall T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ZilberPinkModular.GL.Loc T (Fr.pull S S')

def L2u : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M),
    ZilberPinkModular.GL.TT T → WeakFrameProperties Fr T S g Λ Pm → ∀ (k : ℕ) (J0e : Fin k → M.ι), Function.Injective J0e →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) →
    (∃ Dg : ℕ, ∀ᶠ m in Hy, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (Fr.eg (J0e i))) G = 0) →
    HasBoundedDegreeRelation (Fr.pull S S') g (Finset.univ.image J0e)

def G4 : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M), WeakFrameProperties Fr T S g Λ Pm →
    ∀ᶠ m in Hy, ∀ x ∈ S m, M.Gd m (g m x) x.1 → ∀ y : ℂ → X Fr.Nt Fr.ℓ, AnalyticAt ℂ y 0 → y 0 = Fr.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧ Fr.h m (y s) = Fr.h m (Fr.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), Fr.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![Fr.gOf m (y s) e, Fr.gOf m (y s) e'] H = 0) →
      HasArcFromIntegralDatum M m x.1

def ConstantDataDescentStep : Prop :=
  G4 → ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M) (k : ℕ) (J0e : Fin k → M.ι),
    ZilberPinkModular.GL.TT T → Run M S g → WeakFrameProperties Fr T S g Λ Pm → ModelLeadingCoeffCondition S g Pm (Finset.univ.image J0e) →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) → Big T S' →
      EventuallyForAllInSeq S' (ZilberPinkModular.GL.Exit4 Fr.f Fr.h (Fr.eg ∘ J0e)) → False

def L1b : Prop :=
  ZilberPinkModular.B.CommonPrimesBound → G4 → PigeonholeFinite → ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M) (k : ℕ)
    (J0e : Fin k → M.ι) (δ : ℕ), ModelRelationsCompatible M → 1 ≤ k → Function.Injective J0e → ZilberPinkModular.GL.TT T →
    Run M S g → WeakFrameProperties Fr T S g Λ Pm → ModelLeadingCoeffCondition S g Pm (Finset.univ.image J0e) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) → Big T S' →
      EventuallyForAllInSeq S' (ZilberPinkModular.GL.Exit5 Fr.f Fr.h (Fr.eg ∘ J0e)) →
      ∃ (S'' : Seq M.K 0) (g' : Chc M), IsSubsequenceOfSets S'' (Fr.pull S S') ∧ Big T S'' ∧
        Run M S'' g' ∧ ConstOn S'' g'

def L1c : Prop :=
  PigeonholeFinite → ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (k : ℕ) (J0 : Finset M.ι),
    ZilberPinkModular.GL.TT T → Run M S g → Big T S → StateK S g k → J0.card = k →
    ∃ S' : Seq M.K 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ (HasBoundedDegreeRelation S' g J0 ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, EventuallyForAllInSeq S' (fun m x => MvPolynomial.eval (cZ (g m x)) (Pm e m) = 0)) ∧
        ModelLeadingCoeffCondition S' g Pm J0)

section frame

variable {M : Model} {T : ℕ → ℝ} {S : Seq M.K 0} {g : Chc M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {Fr : Frm M}

theorem card_frame_sx (hF : WeakFrameProperties Fr T S g Λ Pm) (m : ℕ) : (Fr.ModelFrameCoordinatePoints S m).card = (S m).card := by
  classical
  unfold Frm.ModelFrameCoordinatePoints
  convert Finset.card_image_of_injOn (hF.inj m)

theorem cZ_eq_add_mul_emb (hF : WeakFrameProperties Fr T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    cZ (g m x) e = (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * (Fr.emb m x).1 (Fr.eg e) := by
  rw [← hF.g_at m x hx]
  exact hF.g_aff m _ e

theorem emb_snd_eq_sum (hF : WeakFrameProperties Fr T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin Fr.ℓ) :
    (Fr.emb m x).2 i = ∑ j, ((Fr.Mp i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.E_eq m (Fr.emb m x), hF.z_at m x hx]

end frame

theorem G3p_holds : G3p := by
  intro M T S g Λ Pm Fr hT hF
  refine ⟨fun hB => ?_, fun k J0e => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (mem_frame_pull_iff.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [card_frame_sx hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_frame_image_iff.mp hy
    intro i
    refine ⟨g m x (J0e i) - Fr.g0 m (J0e i), ?_⟩
    have h1 := cZ_eq_add_mul_emb hF hx (J0e i)
    have h2 : cZ (g m x) (J0e i) = ((g m x (J0e i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast card_le_card_frame_pull hS' m

theorem G3w_holds : G3w := by
  intro M T S g Λ Pm Fr hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • Fr.Mp i, hF.Mp_indep κ hκ, ?_⟩
  rw [mem_loc_iff_abs_sum_im_sub_le]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, hxS'⟩ := mem_frame_pull_iff.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (Fr.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • Fr.Mp i) j : ℚ) : ℂ) * x.1 j := by
    simp only [emb_snd_eq_sum hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ hxS'
  rw [e1, im_sum_rat'] at h3
  exact h3.trans (log_sq_le_four_div_sq_mul_rpow (hT.2 m) hη)

theorem L2u_holds : L2u := by
  intro M T S g Λ Pm Fr hT hF k J0e hJ S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, hG0, hGd, hGz⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (J0e i) - MvPolynomial.C ((Fr.g0 m (J0e i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (J0e i) - ((Fr.g0 m (J0e i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hG0
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend J0e
      (fun i => ((Fr.g0 m (J0e i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [eval_bind₁'', map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, hJ.extend_apply, hcan]
  · intro v hv
    have h1 := MvPolynomial.vars_bind₁ σ G hv
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := vars_aff_le' (J0e i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (totalDegree_bind₁_le' σ (fun i => deg_aff_le' _ _ _) G).trans hGd
  · intro x hx
    obtain ⟨hxS, hxS'⟩ := mem_frame_pull_iff.mp hx
    rw [eval_bind₁'', ← hGz _ hxS']
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, cZ_eq_add_mul_emb hF hxS, hcan]

theorem G4_holds : G4 := by
  intro M T S g Λ Pm Fr hF
  obtain ⟨C, hz⟩ := hF.zeta_aff
  filter_upwards [hF.encode, hz] with m henc hzm
  obtain ⟨ζ0, Lz, hζ, -⟩ := hzm
  intro x hx hgd y hy hy0 hev hnc hH
  have hx' : Fr.emb m x ∈ Fr.ModelFrameCoordinatePoints S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (Fr.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨g m x, hgd, fun s => Fr.gOf m (y s), fun s => Fr.zeta m (y s), ?_, ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => Fr.gOf m (y s) e) = fun s =>
        (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (Fr.eg e) :=
      funext fun s => hF.g_aff m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (analyticAt_fst_coord_comp_curve _ hy))
  · have e1 : (fun s => Fr.zeta m (y s)) = fun s => ζ0 + Lz (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (analyticAt_linearMap_comp_curve Lz hy)
  · show Fr.zeta m (y 0) = x.1
    rw [hy0, hF.z_at m x hx]
  · show Fr.gOf m (y 0) = cZ (g m x)
    rw [hy0, hF.g_at m x hx]
  · filter_upwards [ht.eventually (henc _ hx'), hev] with s h1 h2
    exact h1 h2.1 h2.2

section frame

variable {M : Model} {T : ℕ → ℝ} {S : Seq M.K 0} {g : Chc M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {Fr : Frm M}

theorem analyticAt_gOf {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : WeakFrameProperties Fr T S g Λ Pm)
    (m : ℕ) {u : W → X Fr.Nt Fr.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => Fr.gOf m (u s) e) w := by
  have ee : (fun s => Fr.gOf m (u s) e) =
      fun s => (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (Fr.eg e) :=
    funext fun s => hF.g_aff m _ e
  rw [ee]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_fst_coord_comp _ hu))

theorem g4b (hF : WeakFrameProperties Fr T S g Λ Pm) :
    ∀ᶠ m in Hy, ∀ x ∈ S m, ∀ y : ℂ → X Fr.Nt Fr.ℓ, ContinuousAt y 0 → y 0 = Fr.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧ Fr.h m (y s) = Fr.h m (Fr.emb m x) ∧
        Fr.gOf m (y s) = Fr.gOf m (Fr.emb m x) ∧ Fr.zeta m (y s) = Fr.zeta m (Fr.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = Fr.emb m x := by
  filter_upwards [hF.rigid] with m hm
  intro x hx y hy hy0 hev
  have hx' : Fr.emb m x ∈ Fr.ModelFrameCoordinatePoints S m := by
    unfold Frm.ModelFrameCoordinatePoints
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (Fr.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), hev] with s hs1 hs2
  exact hs1 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2

theorem rel_entry (hF : WeakFrameProperties Fr T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (J0e : Fin k → M.ι) (hinj : Function.Injective J0e) (y : ℂ → X Fr.Nt Fr.ℓ)
    (v : Fin k → ℂ)
    (hyev : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (Fr.eg (J0e i)) = (Fr.emb m x).1 (Fr.eg (J0e i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image J0e → (Pm j m).vars ⊆ insert j (Finset.univ.image J0e) ∧
      MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, Fr.gOf m (y s) e] P = 0 := by
  classical
  set J0 := Finset.univ.image J0e with hJ0
  set c := Fr.gOf m (Fr.emb m x) with hc
  have hcx : c = cZ (g m x) := by rw [hc, hF.g_at m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, J0e i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (J0e i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', J0e i' = J0e i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have hJ : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ J0, Fr.gOf m (y s) e' = c e' + β e' * s := by
    filter_upwards [hyev] with s hs
    intro e' he'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he'
    rw [hc, hF.g_aff, hF.g_aff, hs.2 i, hβ]
    ring
  by_cases he : e ∈ J0
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [hJ] with s hs
      simp [hs e he]
  · obtain ⟨hvars, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [aeval_aeval_comp, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← lc_coeff, h1, Polynomial.coeff_zero]
    · filter_upwards [hyev, hJ] with s hs hJs
      rw [eval_aeval_comp]
      obtain ⟨i0, hi0⟩ := hF.gen_poly e
      rw [← hs.1 i0, hi0]
      apply eval_eq_of_vars
      intro e' he'
      rcases Finset.mem_insert.1 (hvars he') with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem zeta_const (hF : WeakFrameProperties Fr T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (J0e : Fin k → M.ι) (hinj : Function.Injective J0e) (Θ : (Fin k → ℂ) → X Fr.Nt Fr.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (hΘ0 : Θ 0 = Fr.emb m x)
    (hΘev : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Fr.f i m (Θ v) = 0) ∧
      Fr.h m (Θ v) = Fr.h m (Fr.emb m x) ∧
      ∀ i, (Θ v).1 (Fr.eg (J0e i)) = (Fr.emb m x).1 (Fr.eg (J0e i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image J0e → (Pm j m).vars ⊆ insert j (Finset.univ.image J0e) ∧
      MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0)
    (hzaff : ∃ (ζ0 : Fin M.K → ℂ) (Lz : X Fr.Nt Fr.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, Fr.zeta m x = ζ0 + Lz x)
    (hG4m : ∀ y : ℂ → X Fr.Nt Fr.ℓ, AnalyticAt ℂ y 0 → y 0 = Fr.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧ Fr.h m (y s) = Fr.h m (Fr.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), Fr.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![Fr.gOf m (y s) e, Fr.gOf m (y s) e'] H = 0) →
      HasArcFromIntegralDatum M m x.1)
    (hnA : ¬ HasArcFromIntegralDatum M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), Fr.zeta m (Θ v) = x.1 := by
  obtain ⟨ζ0, Lz, hζ⟩ := hzaff
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and hΘev)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), Fr.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, hv, hzv⟩ := hex
  let y : ℂ → X Fr.Nt Fr.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs hv ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = Fr.emb m x := by simp [y, hΘ0]
  have hlin : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have hyev := hlin.eventually hΘev
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine hG4m y (hyA 0 h0mem) hy0 (hyev.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro hzc
    have hzA : AnalyticOnNhd ℂ (fun s => Fr.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => Fr.zeta m (y s)) = fun s => ζ0 + Lz (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analyticAt_linearMap_comp₃ Lz (hyA s hs))
    have hEq := hzA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected h0mem hzc
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply hzv
    have := hEq h1
    simpa [y] using this
  · intro e e'
    have hyev' : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (Fr.eg (J0e i)) = (Fr.emb m x).1 (Fr.eg (J0e i)) + s * v i := by
      filter_upwards [hyev] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := rel_entry hF m x hx k J0e hinj y v hyev' hLc e
    obtain ⟨Q, hQ, hQe⟩ := rel_entry hF m x hx k J0e hinj y v hyev' hLc e'
    exact alg_dep (analyticAt_gOf hF m (hyA 0 h0mem) e) (analyticAt_gOf hF m (hyA 0 h0mem) e') hP hQ hPe hQe

theorem point_prime (hM : ModelRelationsCompatible M) (hF : WeakFrameProperties Fr T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (J0e : Fin k → M.ι) (hinj : Function.Injective J0e) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X Fr.Nt Fr.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (hΘ0 : Θ 0 = Fr.emb m x)
    (hΘev : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Fr.f i m (Θ v) = 0) ∧
      Fr.h m (Θ v) = Fr.h m (Fr.emb m x) ∧
      ∀ i, (Θ v).1 (Fr.eg (J0e i)) = (Fr.emb m x).1 (Fr.eg (J0e i)) + v i)
    (hzc : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), Fr.zeta m (Θ v) = x.1)
    (henc : ∀ᶠ x'' in 𝓝 (Fr.emb m x), (∀ i, Fr.f i m x'' = 0) →
      Fr.h m x'' = Fr.h m (Fr.emb m x) → M.Rl m (Fr.gOf m x'') (Fr.zeta m x'')) :
    (germIdeal (fun v => Fr.gOf m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ germIdeal (fun v => Fr.gOf m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image J0e →
      F ∈ germIdeal (fun v => Fr.gOf m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ germIdeal (fun v => Fr.gOf m (Θ v)) 0) ∧
    (∀ F ∈ germIdeal (fun v => Fr.gOf m (Θ v)) 0,
      MvPolynomial.eval (cZ (g m x)) F = 0) := by
  refine ⟨germIdeal_prime fun e => analyticAt_gOf hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, hi0⟩ := hF.gen_poly e
    rw [mem_germIdeal]
    filter_upwards [hΘev] with v hv
    show MvPolynomial.eval (Fr.gOf m (Θ v)) (Pm e m) = 0
    rw [← hi0]
    exact hv.1 i0
  · intro F hFv hFm
    refine germ_J0_zero hTm hinj (fun e => (Fr.g0 m e : ℂ)) (fun e => (Fr.emb m x).1 (Fr.eg e))
      ?_ hFv hFm
    filter_upwards [hΘev] with v hv
    intro i
    show Fr.gOf m (Θ v) (J0e i) = (Fr.g0 m (J0e i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((Fr.emb m x).1 (Fr.eg (J0e i)) + v i)
    rw [hF.g_aff, hv.2.2 i]
  · intro l
    rw [mem_germIdeal]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (Fr.emb m x)) := by
      rw [← hΘ0]
      exact hΘ.continuousAt.tendsto
    filter_upwards [hΘev, hzc, ht.eventually henc] with v hv hz hA
    have hR := hM.R_zero m _ _ (hA hv.1 hv.2.1) l
    rw [hz] at hR
    exact hR
  · intro F hFm
    have h0 : MvPolynomial.eval (Fr.gOf m (Θ 0)) F = 0 := (mem_germIdeal.1 hFm).self_of_nhds
    rw [hΘ0, hF.g_at m x hx] at h0
    exact h0

end frame

theorem constantDataDescentStep_holds : ConstantDataDescentStep := by
  intro hG4 M T S g Λ Pm Fr k J0e hT hRun hF hLc S' hS' hBig hEx
  set J0 := Finset.univ.image J0e with hJ0
  have hLc' : ∀ᶠ m in Hy, ∀ j : M.ι, j ∉ J0 → ((Pm j m).vars ⊆ insert j J0 ∧
      ∀ x ∈ S m, MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ J0
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := hBig
  obtain ⟨m, h1, h2, h3, h4, h5, h6⟩ := ((hG4 M T S g Λ Pm Fr hF).and (hRun.and (hLc'.and
    (hEx.and (hcard.and (g4b hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have hx'S := hS' m hx'
  unfold Frm.ModelFrameCoordinatePoints at hx'S
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hx'S
  obtain ⟨y, hyA, hy0, hyd, hyev⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := Fr.gOf m (Fr.emb m x) with hc
  have hcx : c = cZ (g m x) := by rw [hc, hF.g_at m x hx]
  have hJev : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ J0, Fr.gOf m (y u) e = c e := by
    filter_upwards [hyev] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.g_aff, hF.g_aff]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have hent : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), Fr.gOf m (y u) e = c e := by
    intro e
    by_cases he : e ∈ J0
    · exact hJev.mono fun u hu => hu e he
    · obtain ⟨hvars, hlc⟩ := h3 e he
      have hlcx := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with hQdef
      have hQ : Q ≠ 0 := by
        intro h0
        apply hlcx
        rw [← hcx, ← lc_coeff, ← hQdef, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => Fr.gOf m (y u) e) 0 := by
        have : (fun u => Fr.gOf m (y u) e) =
            fun u => (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (Fr.eg e) :=
          funext fun u => hF.g_aff m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have hroot : ∀ᶠ u in 𝓝 (0 : ℂ), Fr.gOf m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [hyev, hJev] with u hu hJ
        obtain ⟨i0, hi0⟩ := hF.gen_poly e
        have h0 : MvPolynomial.eval (Fr.gOf m (y u)) (Pm e m) = 0 := by
          rw [← hi0]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, hQdef, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply eval_eq_of_vars
        intro i hi
        rcases Finset.mem_insert.1 (hvars hi) with h | h
        · subst h
          simp
        · by_cases hie : i = e
          · subst hie
            simp
          · simp only [if_neg hie, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (hJ i h).symm
      have := eventually_eq_of_finite hφc (Polynomial.finite_setOfPred_isRoot hQ) hroot
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have hgc : ∀ᶠ u in 𝓝 (0 : ℂ), Fr.gOf m (y u) = Fr.gOf m (Fr.emb m x) := by
    filter_upwards [Filter.eventually_all.2 hent] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx (h2 x hx).1 y hyA hy0 ?_ ?_ ?_
  · exact hyev.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have hyy := h6 x hx y hyc hy0 ((hyev.and (hgc.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.z_at m x hx]⟩)
    apply hyd
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => Fr.emb m x) hyy]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, hgc.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem L1c_holds : L1c := by
  intro hPIG M T S g k J0 hT hRun hBig hState hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := hState
  let Prp : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j J0 ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (cZ (g m x)) G = 0
  let Gm : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ J0 ∧ ∃ G, Prp j m G then h.2.choose else 0
  have hGm : ∀ j, j ∉ J0 → ∀ᶠ m in Hy, Prp j m (Gm j m) := by
    intro j hj
    have hJ : HasRelationOfDegreeLe δ S g (insert j J0) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine hJ.mono fun m hm => ?_
    have hh : j ∉ J0 ∧ ∃ G, Prp j m G := ⟨hj, hm⟩
    simp only [Gm, dif_pos hh]
    exact hh.2.choose_spec
  have hdeg : ∀ e m, (Gm e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ J0 ∧ ∃ G, Prp e m G
    · simp only [Gm, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [Gm, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → SeqOf (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ J0 →
        MvPolynomial.eval (cZ (g m x)) (lcIn j (Gm j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ J0 ∧
        MvPolynomial.eval (cZ (g m x)) (lcIn j (Gm j m)) = 0
  have hcov : ∀ᶠ m in Hy, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ J0 → MvPolynomial.eval (cZ (g m x)) (lcIn j (Gm j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, hBig', hF⟩ := hPIG (X M.K 0) T hT.1 S (Option M.ι) F hBig hcov
  refine ⟨S', hsub, hBig', ?_⟩
  cases o with
  | none =>
    right
    refine ⟨Gm, δ, hδ, hdeg, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ J0
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ J0 ∧ ∃ G, Prp e m G) := fun h => h.1 he
        simp only [Gm, dif_neg hh, map_zero]
      · exact (hGm e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (hGm j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ J0
    · exfalso
      have hS'e : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [hS'e] at hBig'
      exact not_big_empty T hT.1 hBig'
    · refine ⟨δ, (hGm j hj).mono fun m hm => ?_⟩
      refine ⟨lcIn j (Gm j m), lcIn_ne_zero j hm.1, ?_, (totalDegree_lcIn_le j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := vars_lcIn j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem L1b_holds : L1b := by
  intro hC hG4 hPIG M T S g Λ Pm Fr k J0e δ hM hk hinj hT hRun hF hLc hδ hdeg S' hS' hBig hEx
  classical
  set J0 := Finset.univ.image J0e with hJ0
  have hLc' : ∀ᶠ m in Hy, ∀ j : M.ι, j ∉ J0 → ((Pm j m).vars ⊆ insert j J0 ∧
      ∀ x ∈ S m, MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ J0
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.zeta_aff
  have hz' : ∀ᶠ m in Hy, ∃ (ζ0 : Fin M.K → ℂ) (Lz : X Fr.Nt Fr.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, Fr.zeta m x = ζ0 + Lz x :=
    hz.mono fun m hm => by
      obtain ⟨ζ0, Lz, h1, -⟩ := hm
      exact ⟨ζ0, Lz, h1⟩
  let Θc : ℕ → X Fr.Nt Fr.ℓ → (Fin k → ℂ) → X Fr.Nt Fr.ℓ := fun m x' =>
    if h : ZilberPinkModular.GL.Exit5 Fr.f Fr.h (Fr.eg ∘ J0e) m x' then h.choose else fun _ => x'
  let pc : ℕ → X Fr.Nt Fr.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    germIdeal (fun v => Fr.gOf m (Θc m x' v)) 0
  have hpullS : IsSubsequenceOfSets (Fr.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have hpt : ∀ᶠ m in Hy, ∀ x ∈ Fr.pull S S' m,
      (pc m (Fr.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (Fr.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ J0 → F ∈ pc m (Fr.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (Fr.emb m x)) ∧
      (∀ F ∈ pc m (Fr.emb m x), MvPolynomial.eval (cZ (g m x)) F = 0) := by
    filter_upwards [hG4 M T S g Λ Pm Fr hF, hRun, hLc', hEx, hF.encode, hz'] with m h1 h2 h3 h4 h5 h6
    intro x hx
    obtain ⟨hxS, hxS'⟩ := Finset.mem_filter.1 hx
    have hE5 : ZilberPinkModular.GL.Exit5 Fr.f Fr.h (Fr.eg ∘ J0e) m (Fr.emb m x) := h4 _ hxS'
    have hΘ : Θc m (Fr.emb m x) = hE5.choose := by simp only [Θc, dif_pos hE5]
    have hs := hE5.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, hA0, hAev⟩ := hs
    have hAev' : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Fr.f i m (Θc m (Fr.emb m x) v) = 0) ∧
        Fr.h m (Θc m (Fr.emb m x) v) = Fr.h m (Fr.emb m x) ∧
        ∀ i, (Θc m (Fr.emb m x) v).1 (Fr.eg (J0e i)) = (Fr.emb m x).1 (Fr.eg (J0e i)) + v i :=
      hAev.mono fun v hv => ⟨hv.1, hv.2.1, fun i => by
        have := congrFun hv.2.2 i
        simpa using this⟩
    have hLcx : ∀ j, j ∉ J0 → (Pm j m).vars ⊆ insert j J0 ∧
        MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have hzc := zeta_const hF m x hxS k J0e hinj (Θc m (Fr.emb m x)) hA hA0 hAev' hLcx h6
      (h1 x hxS (h2 x hxS).1) (h2 x hxS).2
    have hx' : Fr.emb m x ∈ Fr.ModelFrameCoordinatePoints S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact point_prime hM hF m x hxS k J0e hinj hTm (Θc m (Fr.emb m x)) hA hA0 hAev' hzc
      (h5 _ hx')
  have hne' : ∀ᶠ m in Hy, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := hBig
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (Fr.pull S S' m).image fun x => pc m (Fr.emb m x)
  have hcard : ∀ᶠ m in Hy, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [hpt, hLc', hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have hx'S := hS' m hx'
    unfold Frm.ModelFrameCoordinatePoints at hx'S
    obtain ⟨x0, hx0S, -⟩ := Finset.mem_image.1 hx'S
    refine card_primes_le_pow_card hC J0 δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, hdeg j m⟩
      intro h0
      have h0' : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 hx0S
      rw [h0']
      simp [lcIn]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F hFv hFm => hp3 F hFv hFm⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (Fr.emb m x))) K
  let Fc : Fin (K + 1) → SeqOf (X M.K 0) := fun i m =>
    (Fr.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in Hy, ∀ x ∈ Fr.pull S S' m, ∃ i, x ∈ Fc i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have hBigPull : Big T (Fr.pull S S') := by
    obtain ⟨η, hη, hc⟩ := hBig
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (Fr.pull S S' m).image (Fr.emb m) := by
      intro x' hx'
      have hx'S := hS' m hx'
      unfold Frm.ModelFrameCoordinatePoints at hx'S
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hx'S
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, hBig'', hFi⟩ :=
    hPIG (X M.K 0) T hT.1 (Fr.pull S S') (Fin (K + 1)) Fc hBigPull hcov
  have hne'' : ∀ᶠ m in Hy, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := hBig''
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, hBig'', ?_, ?_⟩
  · filter_upwards [hpt, hRun, hcard, hne''] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have hp0P := hsub m hp0
    have hxS := hpullS m hxP
    have hp0S := hpullS m hp0P
    have hmx : pc m (Fr.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (Fr.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hp0P)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ hmx), min_eq_left (hlt _ hm0)] at c1 c2
    have hsame : pc m (Fr.emb m x) = pc m (Fr.emb m (p0 m)) :=
      (List.idxOf_inj hmx).1 (c1.trans c2.symm)
    obtain ⟨hgood0, -⟩ := hR _ hp0S
    obtain ⟨hgoodx, hnAx⟩ := hR x hxS
    refine ⟨?_, hnAx⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 hgoodx hgood0 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [hsame] at hmem
    exact (hm _ hp0P).2.2.2.2 _ hmem
  · filter_upwards [hne''] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem const_of_cluster {M : Model} {T : ℕ → ℝ} {S : Seq M.K 0} {g : Chc M}
    {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {Fr : Frm M}
    (hT : ZilberPinkModular.GL.TT T) (hF : WeakFrameProperties Fr T S g Λ Pm) (S' : Seq Fr.Nt Fr.ℓ)
    (hcl : ∀ C : ℝ, ∀ᶠ m in Hy, ∃ t0 : Fin Fr.Nt → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) :
    ConstOn (Fr.pull S S') g := by
  filter_upwards [hcl 2, hT.1.eventually_ge_atTop 3] with m hm h3
  obtain ⟨t0, ht0⟩ := hm
  have hTp : 0 < T m := by linarith
  have key : ∀ x ∈ Fr.pull S S' m, ∀ x' ∈ Fr.pull S S' m, g m x = g m x' := by
    intro x hx x' hx'
    obtain ⟨h1, h2⟩ := mem_frame_pull_iff.mp hx
    obtain ⟨h1', h2'⟩ := mem_frame_pull_iff.mp hx'
    funext e
    have e1 := cZ_eq_add_mul_emb hF h1 e
    have e2 := cZ_eq_add_mul_emb hF h1' e
    have b1 := (norm_le_pi_norm _ (Fr.eg e)).trans (ht0 _ h2)
    have b2 := (norm_le_pi_norm _ (Fr.eg e)).trans (ht0 _ h2')
    have e3 : (((g m x e - g m x' e : ℤ)) : ℂ) = ((T m : ℝ) : ℂ) *
        (((Fr.emb m x).1 - t0) (Fr.eg e) - ((Fr.emb m x').1 - t0) (Fr.eg e)) := by
      simp only [cZ] at e1 e2
      simp only [Pi.sub_apply]
      push_cast
      linear_combination e1 - e2
    have e4 : T m ^ (-(2 : ℝ)) = (T m * T m)⁻¹ := by
      rw [Real.rpow_neg hTp.le, Real.rpow_two, sq]
    have b3 : ‖(((g m x e - g m x' e : ℤ)) : ℂ)‖ < 1 := by
      rw [e3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTp]
      have := (norm_sub_le _ _).trans (add_le_add b1 b2)
      rw [e4] at this
      calc T m * _ ≤ T m * ((T m * T m)⁻¹ + (T m * T m)⁻¹) := mul_le_mul_of_nonneg_left this hTp.le
        _ = 2 / T m := by field_simp; ring
        _ < 1 := by rw [div_lt_one hTp]; linarith
    rw [Complex.norm_intCast] at b3
    have b4 : |g m x e - g m x' e| < 1 := by exact_mod_cast b3
    have := Int.abs_lt_one_iff.mp b4
    omega
  by_cases hn : (Fr.pull S S' m).Nonempty
  · obtain ⟨x0, hx0⟩ := hn
    exact ⟨g m x0, fun x hx => key x hx x0 hx0⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩

def NoConstantChoice (M : Model) (T : ℕ → ℝ) : Prop :=
  ∀ (S : Seq M.K 0) (g : Chc M), Run M S g → Big T S → ConstOn S g → False

theorem lower (M : Model) (T : ℕ → ℝ) (hM : ModelRelationsCompatible M) (fr : ChartFrameExists M T) (kill : NoConstantChoice M T)
    (S : Seq M.K 0) (g : Chc M) (J0 : Finset M.ι) (hT : ZilberPinkModular.GL.TT T) (hR : Run M S g)
    (hB : Big T S) (hK : StateK S g J0.card) :
    ∃ S' : Seq M.K 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ HasBoundedDegreeRelation S' g J0 := by
  classical
  have pf := ZilberPinkModular.F.PigeonholeHelpers.pigeonholeFinite_holds
  obtain ⟨S1, hs1, hB1, hc1⟩ := L1c_holds pf M T S g J0.card J0 hT hR hB hK rfl
  have hR1 : Run M S1 g := on_sub hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, hdeg, hvan, hlc⟩
  · exact ⟨S1, hs1, hB1, hrel⟩
  obtain ⟨S4, hs4, hB4, hM4⟩ := ZilberPinkModular.GL.StartMax.bigHasMaximalBigSubset_holds M.K T S1 hB1
  have hR4 : Run M S4 g := on_sub hR1 hs4
  obtain ⟨S6, Fr, hs6, hB6, hF⟩ := fr S4 g hT hR4 hB4 hM4 Pm δ hdeg
    (fun e => on_sub (hvan e) hs4)
  have hR6 : Run M S6 g := on_sub hR4 hs6
  have hs61 : IsSubsequenceOfSets S6 S1 := subS_trans' hs6 hs4
  have hs6S : IsSubsequenceOfSets S6 S := subS_trans' hs61 hs1
  let J0e : Fin J0.card → M.ι := fun i => ((J0.equivFin.symm i : J0) : M.ι)
  have hJi : Function.Injective J0e := Subtype.val_injective.comp J0.equivFin.symm.injective
  have hJim : Finset.univ.image J0e = J0 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (J0.equivFin.symm i).2
    · intro he
      exact ⟨J0.equivFin ⟨e, he⟩, by simp [J0e]⟩
  have hlc6 : ModelLeadingCoeffCondition S6 g Pm (Finset.univ.image J0e) := by
    rw [hJim]
    exact modelLeadingCoeffCondition_of_subseq hlc hs61
  obtain ⟨hBx, hInt, hpull⟩ := G3p_holds M T S6 g (ZilberPinkModular.GL.Loc T S4) Pm Fr hT hF
  obtain ⟨S', hs', hB', hex⟩ := ZilberPinkModular.Final.towerConstruction_holds Fr.Nt Fr.ℓ Fr.na Fr.ℓ1 J0.card T hT.1
    (Fr.ModelFrameCoordinatePoints S6) (hBx hB6)
    hF.base Fr.f hF.gen_inF hF.gen_zero Fr.h hF.ℓ1_le (Fr.eg ∘ J0e) (hF.indexMap_injective.comp hJi)
    (hInt J0.card J0e)
  obtain ⟨hps, hpB⟩ := hpull S' hs' hB'
  have hpS : IsSubsequenceOfSets (Fr.pull S6 S') S := subS_trans' hps hs6S
  rcases hex with hw | ⟨hk1, hrel⟩ | ⟨-, -, hcl⟩ | h4 | ⟨hk1, h5⟩
  · obtain ⟨v, hvn, hv⟩ := G3w_holds M T S6 g (ZilberPinkModular.GL.Loc T S4) Pm Fr hT hF S' hs' hw
    rw [hM4 _ (subS_trans' hps hs6) hpB] at hv
    exact (hvn hv).elim
  · refine ⟨Fr.pull S6 S', hpS, hpB, ?_⟩
    have h2 := L2u_holds M T S6 g (ZilberPinkModular.GL.Loc T S4) Pm Fr hT hF J0.card J0e hJi S' hs' hrel
    rwa [hJim] at h2
  · exact (kill _ g (on_sub hR hpS) hpB (const_of_cluster hT hF S' hcl)).elim
  · exact (constantDataDescentStep_holds G4_holds M T S6 g (ZilberPinkModular.GL.Loc T S4) Pm Fr J0.card J0e hT hR6 hF hlc6 S' hs'
      hB' h4).elim
  · obtain ⟨S'', g', -, hB'', hR'', hC''⟩ := L1b_holds ZilberPinkModular.B.Common.commonPrimesBound_holds G4_holds pf M T S6
      g (ZilberPinkModular.GL.Loc T S4) Pm Fr J0.card J0e δ hM hk1 hJi hT hR6 hF hlc6 hδ hdeg S' hs' hB' h5
    exact (kill S'' g' hR'' hB'' hC'').elim

theorem desc (M : Model) (T : ℕ → ℝ) (hM : ModelRelationsCompatible M) (fr : ChartFrameExists M T) (kill : NoConstantChoice M T)
    (S : Seq M.K 0) (g : Chc M) (hT : ZilberPinkModular.GL.TT T) (hR : Run M S g) (hB : Big T S) : False := by
  classical
  have key : ∀ (k : ℕ) (S : Seq M.K 0), Run M S g → Big T S → StateK S g k → False := by
    intro k
    induction k with
    | zero =>
      intro S hR hB hK
      obtain ⟨S', -, hB', h⟩ := lower M T hM fr kill S g ∅ hT hR hB hK
      exact not_hasBoundedDegreeRelation_empty hT hB' h
    | succ k ih =>
      intro S hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : Seq M.K 0) (δ : ℕ), IsSubsequenceOfSets S' S ∧ Big T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, HasRelationOfDegreeLe δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, subS_refl S, hB, le_rfl, by simp⟩
        · intro J 𝒥' _ ih2 hc
          obtain ⟨S1, δ1, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨S2, hs2, hB2, δ2, hrel⟩ := lower M T hM fr kill S1 g J hT (on_sub hR hs1) hB1
            (by rw [hc J (Finset.mem_insert_self J 𝒥')]; exact stateK_sub hK hs1)
          refine ⟨S2, max δ1 δ2, subS_trans' hs2 hs1, hB2, le_max_of_le_left hδ1, ?_⟩
          intro J' hJ'
          rcases Finset.mem_insert.mp hJ' with rfl | hJ'
          · exact hasRelationOfDegreeLe_mono₂ hrel (le_max_right _ _)
          · exact hasRelationOfDegreeLe_mono₂ (hasRelationOfDegreeLe_of_subseq (hr1 J' hJ') hs2) (le_max_left _ _)
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J hJ => (Finset.mem_powersetCard.mp hJ).2)
      exact ih S' (on_sub hR hs') hB'
        ⟨δ, hδ, fun J hJ => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ⟩)⟩
  exact key (Fintype.card M.ι) S hR hB (ZilberPinkModular.MixedModularTorusCount.stateK_top S g)

end

end SiegelZilberPink.Count.D
