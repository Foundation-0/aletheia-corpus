import ZilberPink.Siegel.HeightBound.GenericPoint.ConjugateSpecialisation
import ZilberPink.Siegel.HeightBound.GenericPoint.SystemSpecialisation

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.IntegralClosureSpecialisation
open SiegelZilberPink.ScaleAuxiliaryFunction MvPolynomial Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym Tot Fib IsCov actF actV)

theorem act_mul (hL : L2) {g : ℕ} (γ δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (γ * δ).1 τ = act γ.1 (act δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  have e : toQ (γ * δ).1 = toQ γ.1 * toQ δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, e]
  exact ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1

theorem cong_of_cls {g N : ℕ} {γ δ : Sp g}
    (h : γ.1.map (Int.cast : ℤ → ZMod N) = δ.1.map (Int.cast : ℤ → ZMod N)) : Cong N (γ * δ⁻¹).1 1 := by
  have e1 : δ.1 * δ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel δ)
  have e2 : (γ * δ⁻¹).1 - 1 = (γ.1 - δ.1) * δ⁻¹.1 := by rw [sub_mul, e1]; rfl
  intro i j
  rw [e2, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun h i) k).symm

theorem cw_mem_ball {n : ℕ} {w w0 : Fin (n + 1) → ℂ} {r : ℝ} (hr : 0 < r) (h : w ∈ ball w0 r) :
    cw w ∈ ball (cw w0) r :=
  (dist_pi_lt_iff hr).2 fun _ => (dist_pi_lt_iff hr).1 h _

theorem conjugates_under_covering_of_parts (hFILL : ImmersedSubsetFillsVariety) (hP1 : F.P1) (hJ : AxSchanuelOnArc.J3) (hA : ThetaRationalCharAnalytic) (hACT : StabiliserThetaAction) (hL : L2) : RelationIdealOfValues := by
  intro g M m n hLv L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l G hT hξ hU cov hl ok hsp s hs
  classical
  have hM : 0 < M := let ⟨_, ⟨_, ⟨h, _⟩, _⟩, _⟩ := hLv; h
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × SymplecticIntVec g → L := Sum.elim ξ fun k => cond k.1 (G.U' k.2) (G.U k.2)
  let f : Fib (g + g) (Fin m) → Fin m ⊕ Bool × SymplecticIntVec g → ℂ := fun q =>
    Sum.elim q.2 fun k => un l c₀ (sym (prV k.1 q.1)) k.2
  have hx : ∀ k, x k ∈ IntegralClosureRat T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a).1, (hU a).2]
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (prV b p.2.1) ∈ siegel g ∧ thetaNull₂ M (sym (prV b p.2.1)) c₀ ≠ 0 := by
    intro b p hp
    obtain ⟨a1, a2, a3, a4, -⟩ := (cov.pts p hp).1
    cases b
    exacts [⟨a1, a3⟩, ⟨a2, a4⟩]
  have heq : ∀ (b : Bool) (γ : Γ), ∀ p ∈ 𝒮,
      sym (prV b (actF γ.1 p.2).1) = act (ρ b γ).1 (sym (prV b p.2.1)) := by
    intro b γ p hp
    cases b
    exacts [(cov.equi γ p hp).1, (cov.equi γ p hp).2]
  let cls : Γ → Bool → Mat g (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have hcls : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (actF γ.1 p.2) = f (actF δ.1 p.2) := by
    intro γ δ e p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, actF]
    · have hp' := hτ b _ (cov.cov.stable δ.1 δ.2 p hp)
      obtain ⟨-, _, h1⟩ := hACT g M hLv c₀ (ρ b (γ * δ⁻¹)) (cov.st b _).1 (cov.st b _).2
      have h2 := ((h1 _ hp'.1 hp'.2).2.2 l hl).2 (by rw [map_mul, map_inv]; exact cong_of_cls (congrFun e b))
      have h3 : sym (prV b (actF γ.1 p.2).1) = act (ρ b (γ * δ⁻¹)).1 (sym (prV b (actF δ.1 p.2).1)) := by
        rw [heq b γ p hp, heq b δ p hp, ← act_mul hL _ _ (hτ b p hp).1, ← map_mul, inv_mul_cancel_right]
      show un l c₀ (sym (prV b (actF γ.1 p.2).1)) a = un l c₀ (sym (prV b (actF δ.1 p.2).1)) a
      rw [h3]
      exact congrFun h2 a
  have hev : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (intPolynomialToComplex (hO J))) =
      eval (cw w) (intPolynomialToComplex (hO J)) := fun w => eval_rename _ _ _
  have hcw : ∀ w : Option (Fin n) → ℂ, cw (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (eq_optionCoord_iff.2 fun _ => rfl).symm
  let φ' : IntegralClosureRat T →+* ℂ := (G.j.comp (s : L →+* L)).comp (IntegralClosureRat T).subtype
  have hv : ∀ a ∈ IntegralClosureRat T, val φ' a = G.j (s a) := fun a ha => val_of φ' ha
  obtain ⟨q, hq, e⟩ := conjugate_specialisation_mem hFILL hP1 x hx G.j (rename (finSuccEquiv n).symm (intPolynomialToComplex (hO J)))
    {a | ∃ q, (cw a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := cov.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [hcw], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [hev]; exact (cov.cov.mem _ hq).1)
    (fun w0 h0 => by
      rw [hev] at h0
      obtain ⟨r, hr, 𝓑, b0, b1, b2⟩ := cov.cov.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (actF (Function.invFun cls c).1 (t (cw w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ b0, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (b1 t ht).2 (cw w) (cw_mem_ball hr hw)
        have hm' := fun w hw => cov.cov.stable _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (cw (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (cw w)) w :=
          ((b1 t ht).1 _ (cw_mem_ball hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => actF (Function.invFun cls c).1 (t (cw w))) w :=
          (DifferentiableAt.comp (g := actV (Function.invFun cls c).1) (f := fun w => (t (cw w)).1) w
            (((hJ _).2.2 _).1 _ (cov.hs _ (hm w hw))).differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun q : Fib (g + g) (Fin m) => un l c₀ (sym (prV b q.1)) a) w
            (analyticAt_un hA l c₀ b a _ (hτ b _ (hm' w hw)).1 (hτ b _ (hm' w hw)).2).differentiableAt d2
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := b2 _ hq (cw_mem_ball hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = actF γ (t (cw a.1)) from e']
        exact hcls ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (cw a.1, t (cw a.1)) ((b1 t ht).2 _ (cw_mem_ball hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, u2, -, u4⟩, hφ⟩ := hsp _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (eq_optionCoord_iff.1 (rfl : cw a.1 = cw a.1) i).trans (eq_optionCoord_iff.1 u1 i).symm
      · rintro (i | ⟨_ | _, b⟩)
        exacts [u2 i, (u4 b).1.symm, (u4 b).2.symm])
    φ' (fun b hb => by rw [hv b (mem_ratIntegralClosure_of_isAlgebraic hb), hs b hb])
    (by
      have e1 : (eval (cw fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (intPolyEval T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [cw, intPolyEval, hv _ (apply_mem_integralClosureRat T i), aut_T]
      rw [hev]
      have hJ0 : J ≠ 0 := fun hJ0 => cov.nd (by rw [hJ0]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) hJ0 ?_
      refine jZ_injective hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * J)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ k))
    rw [ok.root]; exact isAlgebraic_zC (by omega) k)
  refine ⟨_, hq, congrArg cw (funext fun i => hv _ (apply_mem_integralClosureRat T i)), fun i => ?_, fun k => ?_, fun a => ⟨?_, ?_⟩⟩
  · exact (congrFun e (.inl i)).symm.trans (hv _ (hξ i))
  · show G.j (s (G.ζ k)) = _
    rw [hs _ (hz k), ok.root]
  · exact (hv _ (hU a).1).symm.trans (congrFun e (.inr (false, a)))
  · exact (hv _ (hU a).2).symm.trans (congrFun e (.inr (true, a)))

end SiegelZilberPink.SiegelHeightBound.IntegralClosureSpecialisation
