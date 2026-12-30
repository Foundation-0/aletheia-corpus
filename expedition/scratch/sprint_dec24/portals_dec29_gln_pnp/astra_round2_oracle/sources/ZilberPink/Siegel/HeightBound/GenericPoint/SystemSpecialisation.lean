import ZilberPink.Siegel.HeightBound.GenericPoint.IntegralClosureSpecialisation
import ZilberPink.Siegel.ThetaNullArithmetic.Valuation.Part01

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.IntegralClosureSpecialisation
open SiegelZilberPink.ScaleAuxiliaryFunction MvPolynomial Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym Tot Fib IsCov actF actV)

section An
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def AnalyticRestrictions (S : Set X) : Subring (S → ℂ) where
  carrier := {F | ∃ F' : X → ℂ, (∀ p ∈ S, AnalyticAt ℂ F' p) ∧ ∀ p : S, F p = F' p}
  mul_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F * G, fun p hp => (h p hp).mul (h' p hp), fun p => by simp [e, e']⟩
  one_mem' := ⟨fun _ => 1, fun _ _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F + G, fun p hp => (h p hp).add (h' p hp), fun p => by simp [e, e']⟩
  zero_mem' := ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ => rfl⟩
  neg_mem' := fun ⟨F, h, e⟩ => ⟨-F, fun p hp => (h p hp).neg, fun p => by simp [e]⟩

def mkA {S : Set X} (F : X → ℂ) (h : ∀ p ∈ S, AnalyticAt ℂ F p) : AnalyticRestrictions S := ⟨fun p => F p, F, h, fun _ => rfl⟩

def evA {S : Set X} (p : S) : AnalyticRestrictions S →+* ℂ := (Pi.evalRingHom (fun _ : S => ℂ) p).comp (AnalyticRestrictions S).subtype

def cst (S : Set X) : ℂ →+* AnalyticRestrictions S :=
  (Pi.constRingHom S ℂ).codRestrict (AnalyticRestrictions S) fun z => ⟨fun _ => z, fun _ _ => analyticAt_const, fun _ => rfl⟩

theorem extA {S : Set X} {a b : AnalyticRestrictions S} (h : ∀ p, evA p a = evA p b) : a = b := Subtype.ext (funext h)

end An

theorem isDomain_analyticRestrictions (hC : AxSchanuelOnArc.C2c) (hJ : AxSchanuelOnArc.J3) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (Tot g d e)} {Γ : Subgroup (Sp g)} (hc : IsCov h S Γ) (hs : ∀ p ∈ S, p.2.1 ∈ AxSchanuelOnArc.HS g)
    (hS : IsConnected S) : IsDomain (AnalyticRestrictions S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (AnalyticRestrictions S) := (evA ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (AnalyticRestrictions S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, eF⟩ := a.2
    obtain ⟨G, hG, eG⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => extA fun q => (eG q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (extA fun p => (eF p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, b1, b2⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := b2 _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((b1 s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => actF γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := actV γ) (f := fun w => (s w).1)
        (((hJ g).2.2 γ).1 _ (hs _ ((b1 s hs').2 _ (mem_ball_self hr)))).continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, actF γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC g d _ h S Γ hc hS.isPreconnected G (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.stable γ hγ _ ((b1 s hs').2 w h1)
    have := congrArg (evA ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (eG ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((eF ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem analyticAt_blockProjection {g : ℕ} (b : Bool) (v : SymmetricCoordinateSpace (g + g)) : AnalyticAt ℂ (prV b) v := by
  refine AnalyticAt.pi fun q => ?_
  simp only [prV, AxSchanuelOnArc.upperTriangleCoords, sym, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : AxSchanuelOnArc.UpperTriangleIndex (g + g) => ℂ) _).analyticAt v

theorem analyticAt_un (hA : ThetaRationalCharAnalytic) {g M m : ℕ} (l : ℕ) (c₀ : LevelCharacteristic g M) (b : Bool) (a : SymplecticIntVec g) (q : Fib (g + g) (Fin m))
    (h : sym (prV b q.1) ∈ siegel g) (h0 : thetaNull₂ M (sym (prV b q.1)) c₀ ≠ 0) :
    AnalyticAt ℂ (fun q : Fib (g + g) (Fin m) => un l c₀ (sym (prV b q.1)) a) q := by
  have h1 : ∀ y, AnalyticAt ℂ (fun q : Fib (g + g) (Fin m) => th (sym (prV b q.1)) y) q := fun y =>
    AnalyticAt.comp (g := fun v : SymmetricCoordinateSpace g => th (sym v) y) (f := fun q : Fib (g + g) (Fin m) => prV b q.1) (hA g y _ h)
      (AnalyticAt.comp (g := prV b) (analyticAt_blockProjection b _) analyticAt_fst)
  exact (h1 _).div (h1 _) h0

theorem eq_optionCoord_iff {n : ℕ} {w : Option (Fin n) → ℂ} {f : Fin (n + 1) → ℂ} :
    w = cw f ↔ ∀ i, f i = w (finSuccEquiv n i) :=
  ⟨fun h i => by simp [h, cw], fun h => funext fun o => by simp [cw, h]⟩

theorem isAlgebraic_zC {h : ℕ} (hh : 0 < h) (k : ℤ) : IsAlgebraic ℚ (zC h k) := by
  refine IsAlgebraic.of_pow (n := 8 * h ^ 2) (by positivity) ?_
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have : zC h k ^ (8 * h ^ 2) = 1 := by
    rw [zC, ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; field_simp⟩
  rw [this]; exact isAlgebraic_one

theorem quartic {g : ℕ} {h : ℤ} {ζ : ℤ → ℂ} {u : SymplecticIntVec g → ℂ} (S : Sys h ζ u) (κ : ℂ) (a : SymplecticIntVec g) :
    ∃ s : (SymplecticIndex g → Fin 2) → Fin 2, (u a / κ) ^ 4 = ∑ m, ζ (4 * h ^ 2 * (s m : ℕ) + 2 * h * sp (-a) (hf m)) / 2 ^ g *
      (u (h • hf m) / κ) ^ 3 * (u (-a + -a + h • hf m) / κ) := by
  obtain ⟨s, hs⟩ := S.riemannRelation₂
  refine ⟨fun m => ⟨(s m % 2).toNat, by omega⟩, ?_⟩
  have e := hs a a a (-a) (-a) (by module)
  simp only [add_neg_cancel, zero_add, S.even] at e
  have e1 : (u a / κ) ^ 4 = 2 ^ g * (u a * u a * u a * u a) / (2 ^ g * κ ^ 4) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]; ring
  rw [e1, e, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e2 : (((s m % 2).toNat : ℕ) : ℤ) = s m - 2 * (s m / 2) := by omega
  rw [ThetaNullArithmetic.zeta_congr_of_period S (b := 4 * h ^ 2 * ((s m % 2).toNat : ℕ) + 2 * h * sp (-a) (hf m)) (s m / 2) (by rw [e2]; ring)]
  ring

theorem genericSystemSpecialisation_of_parts (hC : AxSchanuelOnArc.C2c) (hJ : AxSchanuelOnArc.J3) (hA : ThetaRationalCharAnalytic) (hS : SiegelNullsSystem) (hE : IntegralHomExtension₂) : GenericSystemSpecialisation := by
  intro g M m n hLv L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l hT hξ cov hl p₀ hp₀ hind
  classical
  haveI := isDomain_analyticRestrictions hC hJ cov.cov cov.hs cov.conn
  have hl0 : 0 < 2 * l := by have := hl.pos; omega
  obtain ⟨⟨M', hM'⟩, ⟨_, ⟨hM, -⟩, -⟩, -⟩ := hLv
  let W : Fin (n + 1) → AnalyticRestrictions 𝒮 := fun i => mkA (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let jw : MvPolynomial (Fin (n + 1)) ℚ →+* AnalyticRestrictions 𝒮 := eval₂Hom ((cst 𝒮).comp (algebraMap ℚ ℂ)) W
  have hjw : ∀ p : 𝒮, (evA p).comp jw = jQ fun i => p.1.1 (finSuccEquiv n i) := fun p => hom_ext fun i => by
    rw [jQ_apply_X, RingHom.comp_apply, eval₂Hom_X']; rfl
  have iW : ∀ i, jw.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((cst 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact jw.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → jw.IsIntegralElem (cst 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (jw.comp C) ((cst 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let Xi : Fin m → AnalyticRestrictions 𝒮 := fun i => mkA (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, jw.IsIntegralElem (Xi i) := fun i => by
    obtain ⟨q, hq, e⟩ := mem_ratIntegralClosure_iff.1 (hξ i)
    refine ⟨q, hq, extA fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := cov.pts p p.2
    rw [Polynomial.hom_eval₂, hjw, map_zero, ← funext (eq_optionCoord_iff.1 e1), show evA p (Xi i) = val φ (ξ i) from e2 i]
    exact root_val φ (hξ i) e
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (prV b p.2.1) ∈ siegel g ∧ thetaNull₂ M (sym (prV b p.2.1)) c₀ ≠ 0 ∧
      ∀ c, p.2.2 (cond b (I.u' c) (I.u c)) = ratio M c₀ (sym (prV b p.2.1)) c := by
    intro b p hp
    obtain ⟨a1, a2, a3, a4, -, a6⟩ := (cov.pts p hp).1
    cases b
    exacts [⟨a1, a3, fun c => (a6 c).1⟩, ⟨a2, a4, fun c => (a6 c).2⟩]
  let U : Bool → SymplecticIntVec g → AnalyticRestrictions 𝒮 := fun b a => mkA (fun p => un l c₀ (sym (prV b p.2.1)) a) fun p hp =>
    AnalyticAt.comp (g := fun q : Fib (g + g) (Fin m) => un l c₀ (sym (prV b q.1)) a)
      (analyticAt_un hA l c₀ b a _ (hτ b p hp).1 (hτ b p hp).2.1) analyticAt_snd
  have eU : ∀ b a (p : 𝒮), evA p (U b a) = uC (2 * l) (sym (prV b p.1.2.1)) a / thetaNull₂ M (sym (prV b p.1.2.1)) c₀ :=
    fun _ _ _ => rfl
  have iU : ∀ b a, jw.IsIntegralElem (U b a) := by
    intro b
    have sys := fun p : 𝒮 => (hS g (2 * l) hl0 _ (hτ b p p.2).1).1
    have i2 : ∀ μ : SymplecticIndex g → Fin 2, jw.IsIntegralElem (U b (((2 * l : ℕ) : ℤ) • hf μ)) := fun μ => by
      let c : LevelCharacteristic g M := fun i => ⟨8 * M' * μ i, by
        have := Nat.mul_le_mul_left (8 * M') (Nat.lt_succ_iff.1 (μ i).2); omega⟩
      have : U b (((2 * l : ℕ) : ℤ) • hf μ) = Xi (cond b (I.u' c) (I.u c)) := extA fun p => by
        refine Eq.trans ?_ ((hτ b p p.2).2.2 c).symm
        rw [eU, ratio, uC]
        have h1 : (M' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h2 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h3 : (M : ℚ) = 16 * M' := by exact_mod_cast hM'
        refine congrArg (fun y => th _ y / _) (funext fun i => ?_)
        show _ = ((8 * M' * μ i : ℕ) : ℚ) / M
        simp only [Pi.smul_apply, smul_eq_mul, hf, h3]
        push_cast; field_simp; ring
      rw [this]; exact iX _
    refine int_of_quartic (κ := SymplecticIndex g → Fin 2) jw (U b)
      (ThetaNullArithmetic.fin_range _ (N := 8 * ((2 * l : ℕ) : ℤ) ^ 2) (by positivity) fun a ν => extA fun p => ?_) fun a => ?_
    · have e : (8 * ((2 * l : ℕ) : ℤ) ^ 2) • ν = (4 * ((2 * l : ℕ) : ℤ)) • (2 * ((2 * l : ℕ) : ℤ)) • ν := by module
      rw [eU, eU, e, ThetaNullArithmetic.sys_add_even_period (sys p), ThetaNullArithmetic.sp_smul_left, ThetaNullArithmetic.zeta_congr_of_period (sys p) (b := 0) (sp ν a) (by ring), (sys p).z0, one_mul]
    · let c : ((SymplecticIndex g → Fin 2) → Fin 2) → (SymplecticIndex g → Fin 2) → AnalyticRestrictions 𝒮 := fun s μ =>
        cst 𝒮 (zC (2 * l) (4 * ((2 * l : ℕ) : ℤ) ^ 2 * (s μ : ℕ) + 2 * ((2 * l : ℕ) : ℤ) * sp (-a) (hf μ)) / 2 ^ g) *
          U b (((2 * l : ℕ) : ℤ) • hf μ) ^ 3
      have h0 : ∏ s, (U b a ^ 4 - ∑ μ, c s μ * U b (-a + -a + ((2 * l : ℕ) : ℤ) • hf μ)) = 0 := extA fun p => by
        obtain ⟨s, hs⟩ := quartic (sys p) (thetaNull₂ M (sym (prV b p.1.2.1)) c₀) a
        rw [map_prod, map_zero]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp only [map_sub, map_pow, map_sum, map_mul, c, eU]
        exact sub_eq_zero.2 hs
      obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 h0
      refine ⟨c s, _, fun μ => (iC _ ?_).mul _ ?_, sub_eq_zero.1 hs⟩
      · rw [div_eq_mul_inv]
        exact (isAlgebraic_zC hl0 _).mul ((isAlgebraic_nat 2).pow g).inv
      · rw [pow_three]; exact (i2 μ).mul _ ((i2 μ).mul _ (i2 μ))
  obtain ⟨hAt, φ₀, e1, e2⟩ := cov.pts p₀ hp₀
  have hind' : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := exists_ext hT φ₀ (by rw [funext (eq_optionCoord_iff.1 e1)]; exact hind')
  have hjT : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (apply_mem_integralClosureRat T i)).trans (eq_optionCoord_iff.1 e1 i)
  have hjξ : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := exists_integralClosure_hom_val_eq hE hT.1 jw (evA ⟨p₀, hp₀⟩) j (by
    rw [hjw]; exact hom_ext fun i => by rw [jQ_apply_X, RingHom.comp_apply, jQ_apply_X, hjT])
  choose Z z1 z2 using fun k => h1 _ (iC _ (isAlgebraic_zC hl0 k))
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : Gen g L := ⟨Z, V false, V true, j, t1 p₀.2, t2 p₀.2⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : IntegralClosureRat T →+* ℂ, ModelPointLiesUnder G c₀ l T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (evA ⟨p, hp⟩)
    exact ⟨ψ, ⟨eq_optionCoord_iff.2 fun i => hψ _ (iW i) _ (hjT i), fun i => (hψ _ (iX i) _ (hjξ i)).symm,
      fun k => hψ _ (iC _ (isAlgebraic_zC hl0 k)) _ (z2 k),
      fun a => ⟨hψ _ (iU false a) _ (v2 false a), hψ _ (iU true a) _ (v2 true a)⟩⟩,
      fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, z2, fun a => ⟨v2 false a, v2 true a⟩⟩,
    ⟨eq_optionCoord_iff.2 hjT, fun i => (hjξ i).symm, z2, fun a => ⟨v2 false a, v2 true a⟩⟩, h3, fun p hp e => ?_⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext hjξ]; exact hAt
  · obtain ⟨ψ, ⟨u1, u2, u3, u4⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := exists_ext hT ψ (by rw [funext (eq_optionCoord_iff.1 u1), e]; exact hind')
    obtain ⟨s, hs⟩ := exists_aut hT j j' fun i => by rw [hj' _ (apply_mem_integralClosureRat T i), eq_optionCoord_iff.1 u1 i, e, hjT]
    have k : ∀ a ∈ IntegralClosureRat T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (mem_ratIntegralClosure_of_isAlgebraic h)).trans (ha a h)),
      eq_optionCoord_iff.2 fun i => (k _ (apply_mem_integralClosureRat T i)).trans (eq_optionCoord_iff.1 u1 i), fun i => (u2 i).trans (k _ (hξ i)).symm,
      fun i => (k _ (z1 i)).trans (u3 i),
      fun a => ⟨(k _ (v1 false a)).trans (u4 a).1, (k _ (v1 true a)).trans (u4 a).2⟩⟩

end SiegelZilberPink.SiegelHeightBound.IntegralClosureSpecialisation
