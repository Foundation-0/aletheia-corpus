import ZilberPink.Siegel.HeightBound.Orbits.SimpleRootCovering
import ZilberPink.Siegel.HeightBound.Orbits.Relations
import ZilberPink.Siegel.HeightBound.PunctureStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.I
open Filter Topology Matrix MvPolynomial
open SiegelZilberPink.AxSchanuelOnArc SiegelZilberPink.ScaleAuxiliaryFunction
variable {g M : ℕ}

def G4 (g M : ℕ) : Subgroup (Sp g) := stab g M ⊓ (((Int.castRingHom (ZMod 4)).mapMatrix :
  Mat g ℤ →+* Mat g (ZMod 4)).toMonoidHom.comp (symplecticGroup (Fin g) ℤ).subtype).ker

theorem mem_levelFourStabiliser_iff {γ : Sp g} : γ ∈ G4 g M ↔ γ ∈ stab g M ∧ Cong 4 γ.1 1 := and_congr_right' (by
  change (Int.castRingHom (ZMod 4)).mapMatrix γ.1 = 1 ↔ _
  rw [← map_one (Int.castRingHom (ZMod 4)).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => ZMod.intCast_zmod_eq_zero_iff_dvd _ 4)

theorem exists_levelFour_act_of_thetaAffineCoord_eq (l2 : L2) (a2 : SiegelZilberPink.A2) (j2 : AxSchanuelOnArc.J2) {𝒯} (lv : Lvl g M 𝒯) {c₀ : LevelCharacteristic g M} {T v v'} (h : v ∈ ThetaModelDomain M c₀ T)
    (h' : v' ∈ ThetaModelDomain M c₀ T) (e : thetaAffineCoord M c₀ T v = thetaAffineCoord M c₀ T v') : ∃ γ ∈ G4 g M, v' = actV γ v := by
  have st := (a2 g M 𝒯 lv).1
  obtain ⟨-, h4, _, _, _, -, -, -, -, -, b⟩ := lv
  obtain ⟨γ, hγ, e⟩ := b.sep _ h.1 _ h'.1 ⟨_, div_ne_zero h'.2.1 h.2.1, funext fun c => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← div_eq_iff h'.2.1]
    exact (congrFun e (some c)).symm⟩
  have d : ((4 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h4.mul_left 2)
  have k : ∀ τ ∈ siegel g, act (-γ.1) τ = act γ.1 τ := fun τ hτ => by
    obtain ⟨a, b, c, d⟩ := l2 g
    rw [a, a, show toQ (-γ.1) = -1 * toQ γ.1 by ext; simp [toQ], ((d _ (b γ).1).2 τ hτ).2.2 _
      (SymplecticGroup.neg_mem (one_mem _)), (c _).2]
  replace e := (((j2 g).2.1 v').1.symm.trans (congrArg upperTriangleCoords e))
  obtain c | c := b.cong γ hγ
  · exact ⟨γ, mem_levelFourStabiliser_iff.2 ⟨hγ, fun i j => d.trans (c i j)⟩, e⟩
  · refine ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, mem_levelFourStabiliser_iff.2 ⟨(st _).2 fun τ hτ => (k τ hτ).symm ▸
      (st γ).1 hγ τ hτ, fun i j => ?_⟩, e.trans (congrArg upperTriangleCoords (k _ h.1).symm)⟩
    have := (d.trans (c i j)).neg_right
    rwa [← Matrix.neg_apply, sub_neg_eq_add, neg_add'] at this

theorem coord_mem_and_thetaAffineCoord_eq_of_ratio (j2 : AxSchanuelOnArc.J2) {c₀ : LevelCharacteristic g M} {T : Finset (LevelCharacteristic g M)} (hT : T.card = 4 ^ g) {τ} (h : τ ∈ siegel g)
    (h0 : thetaNull₂ M τ c₀ ≠ 0) {x} (e : ratio M c₀ τ = x) (hx : ∀ c ∈ T, x c ≠ 0) :
    upperTriangleCoords τ ∈ ThetaModelDomain M c₀ T ∧ thetaAffineCoord M c₀ T (upperTriangleCoords τ) = fun o => o.elim (∏ c ∈ T, x c)⁻¹ x := by
  have s := (j2 g).1 τ h
  subst e
  refine ⟨⟨show sym (upperTriangleCoords τ) ∈ siegel g from s.symm ▸ h, s.symm ▸ h0, s.symm ▸ Finset.prod_ne_zero_iff.2 fun c hc =>
    (div_ne_zero_iff.1 (hx c hc)).1⟩, funext fun o => ?_⟩
  simp only [thetaAffineCoord, s, ratio, chi, Finset.prod_div_distrib, Finset.prod_const, hT, inv_div]

theorem eventually_polynomial_size {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ Y : ℕ in atTop, PS f Y (2 ^ Y) := by
  obtain ⟨D, B, h⟩ : ∃ D B, PS f D B := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨_, _, PS.C a⟩
    | add p q hp hq =>
      obtain ⟨D, B, h⟩ := hp
      obtain ⟨D', B', h'⟩ := hq
      exact ⟨_, _, (h.mono (le_max_left D D') le_rfl).add (h'.mono (le_max_right D D') le_rfl)⟩
    | mul_X p i hp => obtain ⟨D, B, h⟩ := hp; exact ⟨_, _, h.mul (PS.X i)⟩
  filter_upwards [eventually_ge_atTop D, (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_ge_atTop B] with Y h1 h2 using h.mono h1 h2

theorem ps_rename {σ τ : Type} {f : MvPolynomial σ ℤ} {D B} (h : PS f D B) (k : σ → τ) :
    PS (rename k f) D B := fun t ρ h1 h2 => aeval_rename k t f ▸ h _ ρ h1 fun i => h2 _

theorem size (p1 : ScaleAuxiliaryFunction.P1) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {D Y : ℕ} (h : PS f D (2 ^ D))
    (hY : (Fintype.card σ + 1) * D ≤ Y) : Size Y f := by
  classical
  obtain ⟨a, b⟩ := p1 σ f D _ h
  refine ⟨Nat.cast_le.2 (a.trans (le_trans (by nlinarith) hY)),
    (Finset.sum_le_card_nsmul _ _ _ fun μ _ => b μ).trans (le_trans ?_ (Real.exp_le_exp.2 (Nat.cast_le.2 hY)))⟩
  have := Finset.card_le_card_of_injOn (s := f.support) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
    (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ hμ => Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range_succ_iff.2 ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree f i).trans a)))
    DFunLike.coe_injective.injOn
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at this
  rw [nsmul_eq_mul, Nat.cast_mul, Real.exp_nat_mul, pow_succ]
  refine mul_le_mul ((Nat.cast_le.2 this).trans ?_) ?_ (by positivity) (by positivity)
  · push_cast
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (one_add_one_eq_two (R := ℝ) ▸ Real.add_one_le_exp 1) _

section
variable {L : Type} [Field L] [CharZero L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L} {ev : IntegralClosureRat T →+* ℂ}

def Pts (T : Fin (n + 1) → L) (ξ : Fin m → L) : Set ((Option (Fin n) → ℂ) × (Fin m → ℂ)) :=
  {x | ∃ φ : IntegralClosureRat T →+* ℂ, x.1 = cw (fun i => val φ (T i)) ∧ ∀ i, x.2 i = val φ (ξ i)}

theorem pts_closed (xt : ScaleAuxiliaryFunction.IntegralHomExtension₂) (h : Model S X Z T ξ ev N) : IsClosed (Pts T ξ) := by
  choose G _ hG using h.poly
  have a1 := model_coord_mem_ratIntegralClosure h
  let j : MvPolynomial (Fin m) ℚ →+* IntegralClosureRat T := (aeval ξ : _ →ₐ[ℚ] L).toRingHom.codRestrict (IntegralClosureRat T) fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using ratCast_mem_integralClosureRat T a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using a1 i)
  have hv : ∀ (φ : IntegralClosureRat T →+* ℂ) i, φ (j (MvPolynomial.X i)) = val φ (ξ i) := fun φ i =>
    (val_coe φ _).symm.trans (congrArg _ (aeval_X ξ i))
  have hT : ∀ (φ : IntegralClosureRat T →+* ℂ) (s : Fin m → ℂ), (∀ i, s i = val φ (ξ i)) →
      (fun i => val φ (T i)) = fun i => aeval s (G i) := fun φ s h => funext fun i => by
    rw [← hG, val_aeval φ a1, funext h]
  have ct : ∀ {R : Type} [CommRing R] [Algebra R ℂ] (f : MvPolynomial (Fin m) R),
      Continuous fun x : (Option (Fin n) → ℂ) × (Fin m → ℂ) => aeval x.2 f := fun f => by
    simp only [aeval_def, eval₂_eq_eval_map]
    exact (continuous_eval _).comp continuous_snd
  convert (isClosed_eq continuous_fst (continuous_pi fun o => ct (G ((finSuccEquiv n).symm o)))).inter
    (isClosed_biInter fun f (_ : f ∈ {f | j f = 0}) => isClosed_eq (ct f) (continuous_const (y := 0)))
    using 1
  refine Set.ext fun x => ⟨fun ⟨φ, h1, h2⟩ => ⟨h1.trans (congrArg cw (hT φ _ h2)), Set.mem_iInter₂.2
    fun f hf => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact (RingHom.congr_fun (ringHom_ext' (f := (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom) (g := φ.comp j)
      (Subsingleton.elim _ _) fun i => (aeval_X x.2 i).trans ((h2 i).trans (hv φ i).symm)) f).trans
      ((congrArg φ hf).trans (map_zero φ))
  · obtain ⟨φ, hφ⟩ := xt _ _ ℂ j (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom (fun a => by
      obtain ⟨p, p1, p2⟩ := (int_iff ((IntegralClosureRat T).subtype.comp j)).2 fun O hO => mem_integralClosureRat.1 a.2 O
        (fun i => hG i ▸ aeval_mem O (fun k => by simpa [j] using hO (MvPolynomial.X k)) _)
        fun q => by simpa [j] using hO (C q)
      exact ⟨p, p1, Subtype.ext ((Polynomial.hom_eval₂ p j (IntegralClosureRat T).subtype a).trans p2)⟩)
      fun f hf => by have := Set.mem_iInter₂.1 h2 f hf; exact this
    have := fun i => ((aeval_X (R := ℚ) x.2 i).symm.trans (RingHom.congr_fun hφ _).symm).trans (hv φ i)
    exact ⟨φ, h1.trans (congrArg cw (hT φ _ this).symm), this⟩

theorem bas [IsAlgClosed L] (xt : ScaleAuxiliaryFunction.IntegralHomExtension₂) (op : ModelPointsNearby) (h : Model S X Z T ξ ev N) {Q : SeparableEquationSystem (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : IntegralClosureRat T →+* ℂ) k, evP (Q.P k) (cw fun i => val φ (T i)) (val φ (ξ k)) = 0) {i K} (hK : 0 < K)
    (hi : ξ i ^ K = 1) : Bas Q ({x | x.2 i = S i} ∩ Pts T ξ) := by
  classical
  have a1 := model_coord_mem_ratIntegralClosure h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (pts_closed xt h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [cw])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds (((Polynomial.nthRootsFinset K (1 : ℂ)).erase
          (S i)).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => (Finset.mem_erase.1 h).1 h0))))]
      with w ⟨ψ, p1, p2, p3⟩
    exact ⟨_, p2, by_contra fun h => p3 (Finset.mem_erase.2 ⟨h, (Polynomial.mem_nthRootsFinset hK _).2 (by
      rw [← val_pow ψ (a1 i), hi, val_one])⟩), ψ, funext fun o => by simp [cw, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (xi_bd h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, cw] using norm_le_pi_norm w (finSuccEquiv n l)

omit [CharZero L] in
theorem nz {I : Idx g M m} {t} (h : IsOfThetaNullType I X ξ t) (a1 : ∀ i, ξ i ∈ IntegralClosureRat T) : ∃ R, Qtr R ∧ ∀ φ : IntegralClosureRat T →+* ℂ,
    val φ (ξ I.z) ≠ 0 → ∀ j, ∀ c ∈ R, val φ (ξ (cond j I.u' I.u c)) ≠ 0 := by
  obtain ⟨R, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · have : ∀ (φ : IntegralClosureRat T →+* ℂ) i (u : LevelCharacteristic g M → Fin m), ξ i * ∏ c ∈ R, ξ (u c) = 1 →
        ∀ c ∈ R, val φ (ξ (u c)) ≠ 0 := fun φ i u e => by
      replace e := congrArg (val φ) e
      rw [val_mul φ (a1 _) (prod_mem fun _ _ => a1 _), val_prod φ _ fun _ _ => a1 _, val_one] at e
      exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    exact ⟨R, h.1, fun φ _ j => j.rec (this φ _ _ h.2.1) (this φ _ _ h.2.2.1)⟩
  · obtain ⟨-, h1, -, -, h2, -, h3, ⟨R, h4, h5⟩, -⟩ := h
    refine ⟨R, h4, fun φ h0 j c hc => ?_⟩
    obtain ⟨e1, e2⟩ := (h3 c (Finset.disjoint_left.1 h5 hc)).imp (congrArg (val φ)) (congrArg (val φ))
    rw [val_mul φ (a1 _) (a1 _), val_one] at e2
    rw [val_mul φ (pow_mem (a1 _) _) (a1 _), val_pow φ (a1 _), val_pow φ (a1 _)] at e1
    rw [show ξ (cond j I.u' I.u c) = ξ (I.u c) from j.rec rfl (h2 c)]
    exact ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ h0) (left_ne_zero_of_mul_eq_one e2))

theorem ev_hO (t : Fin (n + 1) → ℂ) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    eval (cw t) (intPolynomialToComplex (hO J)) = aeval t (MvPolynomial.X 0 * J) := by
  rw [intPolynomialToComplex, eval_map, hO, eval₂_rename, show cw t ∘ finSuccEquiv n = t from funext fun i => by simp [cw]]
  rfl

end

def SiegelPointsOverCoordinates {d e : Type} (h : MvPolynomial d ℂ) (𝒞 : Set ((d → ℂ) × (e → ℂ))) (c₀ : LevelCharacteristic g M) (R : Finset (LevelCharacteristic g M))
    (u : LevelCharacteristic g M → e) : Set (Tot g d e) :=
  {p | eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ ThetaModelDomain M c₀ R ∧
    thetaAffineCoord M c₀ R p.2.1 = fun o => o.elim (∏ c ∈ R, p.2.2 (u c))⁻¹ fun c => p.2.2 (u c)}

theorem glue (l2 : L2) (a2 : SiegelZilberPink.A2) (j2 : AxSchanuelOnArc.J2) (jg : AxSchanuelOnArc.J2g) (c0 : AxSchanuelOnArc.C0) (c2 : AxSchanuelOnArc.C2a) (d1 : DoublingMatrixAlgebra) (d2 : DoublingSiegelSpace)
    (pr : SectionPairSeparation) {𝒯} (lv : Lvl g M 𝒯) {L : Type} [Field L] [CharZero L] {m n X Y a : ℕ} {I : Idx g M m} {c₀ R}
    {T : Fin (n + 1) → L} {ξ : Fin m → L} {J} {Q : SeparableEquationSystem (Option (Fin n)) (Fin m)} {𝒟}
    (q1 : ¬MvPolynomial.X 0 ∣ J) (sz : Size Y (hO J)) (dg : J.totalDegree ≤ Y)
    (q3 : Q.h = intPolynomialToComplex (hO J) ^ (a + 1)) (q4 : ∀ k, (Q.P k).natDegree ≤ X) (hY : X ^ Fintype.card (Fin m) ≤ Y)
    (q6 : ∀ (σ : L ≃ₐ[K0 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ IntegralClosureRat T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * intPolyEval T J) ^ k)
    (b : Bas Q 𝒟) (hD : ∀ p ∈ 𝒟, p.2 I.ζ = ex (1 / (8 * M ^ 2)) ∧ p ∈ Pts T ξ)
    (cv : ∀ j, IsCov (intPolynomialToComplex (hO J)) (SiegelPointsOverCoordinates (intPolynomialToComplex (hO J)) 𝒟 c₀ R (cond j I.u' I.u)) (G4 g M)) {w₀ s₀}
    {v₀ : Bool → SymmetricCoordinateSpace g} (h0 : ∀ j, (w₀, v₀ j, s₀) ∈ SiegelPointsOverCoordinates (intPolynomialToComplex (hO J)) 𝒟 c₀ R (cond j I.u' I.u)) :
    ∃ 𝒮 Γ ρ, Cov I c₀ T ξ Y J 𝒮 Γ ρ ∧ (w₀, doublingVector v₀, s₀) ∈ 𝒮 := by
  classical
  have h1 : ∀ {w}, eval w (intPolynomialToComplex (hO J)) ≠ 0 → eval w Q.h ≠ 0 := fun h0 => by
    rw [q3, map_pow]; exact pow_ne_zero _ h0
  obtain ⟨Γ', ρ, r1, r2, r3, r4⟩ := pr g _ _ _ _ _ (fun j => ⟨cv j, fun p hp => hp.2.2.1.1⟩) fun x hx =>
    (b.inj c0 x (h1 hx)).imp fun W h => ⟨h.1, h.2.mono (by
      rintro y ⟨h, _, _, h'⟩; exact ⟨h, h'.2.1⟩)⟩
  obtain ⟨𝒮, hS, e𝒮⟩ := (exists_eq_right (p := fun S => IsCov (intPolynomialToComplex (hO J)) S Γ')).2 r1
  have p2 : (w₀, doublingVector v₀, s₀) ∈ 𝒮 := e𝒮.superset ⟨_, rfl, h0⟩
  obtain ⟨Γ, g1, g2, g3⟩ := full c2 jg hS p2
  have sub := fun p (hp : p ∈ _) => e𝒮.subset (connectedComponentIn_subset 𝒮 (w₀, doublingVector v₀, s₀) hp)
  obtain ⟨-, -, -, db⟩ := d2 g
  refine ⟨_, Γ, fun j => (ρ j).comp (Subgroup.inclusion g1), ⟨q1, sz, dg, g2, fun p hp => ?_,
    fun γ p hp => ?_, isConnected_connectedComponentIn_iff.2 p2, ⟨fun p hp => (sub p hp).imp fun _ h => h.1,
      fun γ => r2 (Subgroup.inclusion g1 γ)⟩, fun γ hγ x y => ?_, fun j γ => mem_levelFourStabiliser_iff.1 (r3 j _), fun w => ?_,
    fun p hp => ?_, q6⟩, mem_connectedComponentIn p2⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    exact e ▸ ((db v).2 fun j => (h j).2.2.1.1).1
  · obtain ⟨v, e, h⟩ := sub p hp
    have := fun j => ((jg g (v j)).2 _ (((cv j).mem _ (h j)).2 _ (r3 j (Subgroup.inclusion g1 γ)))).2.1
    simp only [t1, t2, actF, e, ((db v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 (Subgroup.inclusion g1 γ)),
      (db _).1]
    exact ⟨this false, this true⟩
  · obtain ⟨f1, f2, -⟩ := d1 g
    obtain ⟨φ, f3, -, -, f4⟩ := f1 ℤ
    obtain ⟨i, p, rfl⟩ := f2 x
    obtain ⟨j, q, rfl⟩ := f2 y
    rw [r2 ⟨γ, g1 hγ⟩, ← f3, ← map_one φ, ← map_sub, f3, f4]
    split_ifs
    exacts [(mem_levelFourStabiliser_iff.1 (r3 j _)).2 p q, dvd_zero _]
  · obtain ⟨F, f1, f2⟩ := exists_finset_roots_card_le_pow Q q4 w
    generalize connectedComponentIn 𝒮 _ = 𝒞 at sub g3
    have ep := fun s => Classical.epsilon_spec (p := fun v => (w, v, s) ∈ 𝒞)
    refine ⟨(F.filter fun s => ∃ v, (w, v, s) ∈ 𝒞).image fun s => (Classical.epsilon fun v => (w, v, s) ∈ 𝒞, s),
      Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (f1.trans hY))),
      Finset.forall_mem_image.2 fun s hs => ep s (Finset.mem_filter.1 hs).2,
      fun q hq => ?_⟩
    have hq' := ep q.2 ⟨q.1, hq⟩
    obtain ⟨v, e, h⟩ := sub _ hq
    obtain ⟨v', e', h'⟩ := sub _ hq'
    choose δ s1 s2 using fun j => exists_levelFour_act_of_thetaAffineCoord_eq l2 a2 j2 lv (h j).2.2.1 (h' j).2.2.1 ((h j).2.2.2.trans (h' j).2.2.2.symm)
    obtain ⟨γ, hγ⟩ := r4 δ s1
    have : (Classical.epsilon fun v => (w, v, q.2) ∈ 𝒞, q.2) = actF γ.1 q := Prod.ext (e'.trans (by
      rw [actF, show q.1 = _ from e, ((db v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 γ)]
      exact congrArg doublingVector (funext fun j => hγ j ▸ s2 j))) rfl
    exact ⟨γ.1, g3 _ γ.2 _ hq (this ▸ hq'), Finset.mem_image.2 ⟨q.2, Finset.mem_filter.2
      ⟨f2 (h1 (h true).1) _ (b.root _ (h true).2.1), q.1, hq⟩, this⟩⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    refine ⟨?_, (hD _ (h true).2.1).2⟩
    simp only [t1, t2, e, (db _).1]
    exact ⟨(h _).2.2.1.1, (h _).2.2.1.1, (h _).2.2.1.2.1, (h _).2.2.1.2.1, (hD _ (h true).2.1).1, fun c =>
      ⟨(congrFun (h false).2.2.2 (some c)).symm, (congrFun (h true).2.2.2 (some c)).symm⟩⟩

theorem cov (l2 : L2) (a2 : SiegelZilberPink.A2) (j2 : AxSchanuelOnArc.J2) (jg : AxSchanuelOnArc.J2g) (c0 : AxSchanuelOnArc.C0) (ca : AxSchanuelOnArc.C1a) (c2 : AxSchanuelOnArc.C2a) (m2 : AxSchanuelOnArc.M2) (p1 : ScaleAuxiliaryFunction.P1)
    (xt : ScaleAuxiliaryFunction.IntegralHomExtension₂) (d1 : DoublingMatrixAlgebra) (d2 : DoublingSiegelSpace) (pr : SectionPairSeparation) (eqn : ThetaRelationsFinitelyGenerated) (re : SmallHouseOfScaledValue) (eqs : MinimalPolynomialEquations) (op : ModelPointsNearby) : CoveringSheetThroughPoint :=
    fun g M m n lv => by
  classical
  choose 𝓔 E1 E2 using eqn g M lv
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨cR, R⟩ := re m
  obtain ⟨c, Eq⟩ := eqs n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_polynomial_size (MvPolynomial.X (none : Option (LevelCharacteristic g M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_polynomial_size f))
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * cR), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D hZ => ?_⟩
  have x2 := D.two
  have mo : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * cR) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := model_coord_mem_ratIntegralClosure D.mod
  have M8 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have at' : ∀ j, cond j τ' τ ∈ siegel g ∧ thetaNull₂ M (cond j τ' τ) c₀ ≠ 0 ∧
      ratio M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have sζ := D.loc.2.2.2.2.1
  obtain ⟨y1, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self x2).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : LevelCharacteristic g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (x2.trans xl) xl
    (pow_mul X _ cR ▸ (mo (by omega)).trans hZ) _ (ps_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q1, q2, q3, q4, q5, q6⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le x2 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      deg_le D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have xc : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have q7 := fun Y (h : X ^ (c + 1) ≤ Y) => ((PS.X 0).mul q2).mono (xc.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := bas xt op D.mod (Q := Q) (fun φ i => q5 φ i _ (by
    simp [val_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) M8 (sub_eq_zero.1 (by
      simpa using R I.u _ y1 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, sζ, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, t1', t2'⟩ := nz D.ty a1
  obtain ⟨U, u1, u2, u3⟩ := m2 g M 𝒯 lv c₀ T₀ ((hT _).2 t1')
  have n0 : ∀ p ∈ Pts T ξ, eval p.1 (intPolynomialToComplex (hO J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, ev_hO, map_mul, aeval_X, e, val_mul φ (a1 _) (aeval_mem _ a1 G)] at h
    exact h2 _ ▸ t2' φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have cv := fun j => b.cover c0 ca jg U (Γ := G4 g M) (u1 ▸ inf_le_left) (by
    rw [u2, u3]; exact fun _ h _ h' => exists_levelFour_act_of_thetaAffineCoord_eq l2 a2 j2 lv h h') q3
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have an : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => an _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => an _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← E1 c₀ _ (at' j).1 (at' j).2.1 f hf, (at' j).2.2, ← sζ]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [val_aeval φ a1, ← funext h2, val_zero, aeval_rename] at this
        rw [← this, ← sζ, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, t1', n0 p hp.2 h j⟩
      rw [u2, u3]
      exact ⟨_, coord_mem_and_thetaAffineCoord_eq_of_ratio j2 t1'.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [u2, u3] at cv
  have p0 : (cw fun i => val ev (T i), S) ∈ Pts T ξ := ⟨ev, rfl, fun i => (D.mod.ev_eq i).symm⟩
  have p1' : eval (cw fun i => val ev (T i)) (intPolynomialToComplex (hO J)) ≠ 0 := fun h => q1 (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (q7 Z ((mo (by omega)).trans hZ)) ((ev_hO _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := glue l2 a2 j2 jg c0 c2 d1 d2 pr lv q1 (size p1 (ps_rename (q7 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self x2).le) (mo (Nat.le_add_right _ _))))
    ((p1 _ J _ _ q2).1.trans (mo (by omega))) q3 q4 (mo (by rw [Fintype.card_fin]; omega)) q6 b
    (fun p hp => ⟨hp.1.trans sζ, hp.2⟩) cv (v₀ := fun j => upperTriangleCoords (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, coord_mem_and_thetaAffineCoord_eq_of_ratio j2 t1'.1 (at' j).1 (at' j).2.1 (at' j).2.2 (n0 _ p0 p1' j)⟩
  have db := ((d2 g).2.2.2 fun j => upperTriangleCoords (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (db false)).trans ((j2 g).1 τ D.loc.1),
    (congrArg sym (db true)).trans ((j2 g).1 τ' D.loc.2.1), rfl⟩

end SiegelZilberPink.SiegelHeightBound.I
