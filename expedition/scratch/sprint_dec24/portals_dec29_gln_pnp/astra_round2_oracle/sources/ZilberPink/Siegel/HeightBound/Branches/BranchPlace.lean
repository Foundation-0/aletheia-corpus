import ZilberPink.Siegel.HeightBound.Branches.Basic
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.R
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym upperTriangleCoords HS Tot Fib IsCov UpperHalfPlaneSet₃ actF actV SiegelComplexStructureOfCoords)
open SiegelZilberPink.ScaleAuxiliaryFunction (IC AZ IntegralClosureRat K0 val intPolyEval Model HasPolyHouseBound PS)
variable {g M m n : ℕ}

section
variable {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem ord_le (pu : PeriodicAlgebraicAsymptotic) (o : Ord r y u₀ O) (h : IsAnalyticIntegralOnRay r y f) : O.valuation (f u₀) ≤ 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  simpa using (o.2.2 _ _ _ _ h (integralOnRay_one_and_asymptoticExp_one r y).1 a (integralOnRay_one_and_asymptoticExp_one r y).2).2 hq
theorem ord_lt (pu : PeriodicAlgebraicAsymptotic) (o : Ord r y u₀ O) (h : IsAnalyticIntegralOnRay r y f) (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0)) :
    O.valuation (f u₀) < 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  rcases hq.eq_or_lt with rfl | hq
  · obtain ⟨c, hc, b⟩ := exists_tendsto_ne_zero_of_asymptoticExpAtImInfty_zero a
    exact absurd (tendsto_nhds_unique b z) hc
  · simpa using (o.2.2 _ _ _ _ (integralOnRay_one_and_asymptoticExp_one r y).1 h (integralOnRay_one_and_asymptoticExp_one r y).2 a).not.2 hq.not_ge
theorem unit_of {a b : ℂ} (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) (e : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm h ?_
  have := mul_le_mul' (le_refl (O.valuation a)) h'
  rwa [← map_mul, e, map_one, mul_one] at this
end
theorem exp_inv_eight_mul_sq_pow_eq_one (hM : 0 < M) : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← zpow_natCast, ← ThetaGaloisAction.ex_zpow]
  refine Eq.trans (congrArg ex ?_) (ThetaGaloisAction.ex_int 1)
  push_cast; field_simp
theorem rho_inv (N : ℕ) (γ : Sp g) : ThetaGaloisAction.rho N γ.1 * ThetaGaloisAction.rho N (γ⁻¹).1 = 1 ∧ ThetaGaloisAction.rho N (γ⁻¹).1 * ThetaGaloisAction.rho N γ.1 = 1 := by
  constructor <;> rw [← map_mul, ← Submonoid.coe_mul] <;> simp
theorem cong_inv {N : ℕ} {γ : Sp g} (h : Cong N γ.1 1) : Cong N (γ⁻¹).1 1 := ThetaGaloisAction.cg_iff.2 (by
  have := (rho_inv N γ).1
  rwa [ThetaGaloisAction.cg_iff.1 h, map_one, one_mul, ← map_one (ThetaGaloisAction.rho N)] at this)
theorem dvdEntries_sub_iff_rho_eq {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {A B : Matrix ι ι ℤ} :
    DvdEntries l (A - B) ↔ ThetaGaloisAction.rho l A = ThetaGaloisAction.rho l B := ThetaGaloisAction.cg_iff
theorem rho_adjointTensor_eq_of_congruent {l : ℕ} {a b : Sp g} (h : Cong l a.1 b.1 ∨ Cong l a.1 (-b.1)) : ThetaGaloisAction.rho l (AdjointTensor a) = ThetaGaloisAction.rho l (AdjointTensor b) := by
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ZMod l, ε * ε = 1 ∧ ThetaGaloisAction.rho l a.1 = ε • ThetaGaloisAction.rho l b.1 := by
    rcases h with h | h
    · exact ⟨1, by simp, by rw [one_smul]; exact ThetaGaloisAction.cg_iff.1 h⟩
    · exact ⟨-1, by simp, by rw [ThetaGaloisAction.cg_iff.1 h]; simp⟩
  have e3 : ThetaGaloisAction.rho l (b⁻¹).1 = ε • ThetaGaloisAction.rho l (a⁻¹).1 := by
    rw [← mul_one (ThetaGaloisAction.rho l (b⁻¹).1), ← (rho_inv l a).1, e2, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      (rho_inv l b).2, one_mul]
  ext p q
  have a1 := congrFun (congrFun e2 p.1) q.1
  have a2 := congrFun (congrFun e3 q.2) p.2
  simp only [Matrix.smul_apply, smul_eq_mul, ThetaGaloisAction.rho_apply] at a1 a2
  simp only [ThetaGaloisAction.rho_apply, AdjointTensor, kroneckerMap_apply, transpose_apply, Int.cast_mul, a1, a2]
  ring
theorem ad_comm {l : ℕ} (hl : l.Prime) {A N : Mat g ℤ} {s b : ℤ} {v : MatrixTensorSquare₂ g ℤ} (hs : ¬ (l : ℤ) ∣ s)
    (h : DvdEntries l (s • A - b • N)) (h' : DvdEntries l (adT N * v - v * adT N)) : DvdEntries l (adT A * v - v * adT A) := by
  have := Fact.mk hl
  have h0 : (s : ZMod l) ≠ 0 := fun e => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  rw [dvdEntries_sub_iff_rho_eq, ThetaGaloisAction.rho_smul, ThetaGaloisAction.rho_smul] at h
  have e : (s : ZMod l) • ThetaGaloisAction.rho l (adT A) = (b : ZMod l) • ThetaGaloisAction.rho l (adT N) := by
    ext p q
    have a1 := congrFun (congrFun h p.1) q.1
    have a2 := congrFun (congrFun h q.2) p.2
    simp only [Matrix.smul_apply, smul_eq_mul, ThetaGaloisAction.rho_apply, adT, Matrix.sub_apply, kroneckerMap_apply,
      transpose_apply, Int.cast_mul, Int.cast_sub] at a1 a2 ⊢
    linear_combination (((1 : Mat g ℤ) p.2 q.2 : ℤ) : ZMod l) * a1 - (((1 : Mat g ℤ) p.1 q.1 : ℤ) : ZMod l) * a2
  rw [dvdEntries_sub_iff_rho_eq, map_mul, map_mul] at h' ⊢
  refine smul_right_injective _ h0 ?_
  change _ • _ = _ • _
  rw [← smul_mul_assoc, ← mul_smul_comm, e, smul_mul_assoc, mul_smul_comm, h']
theorem conj_uni (γ R : Sp g) (h : (R.1 - 1) * (R.1 - 1) = 0) (h' : IsSymplecticLie (R.1 - 1)) :
    ((γ * R * γ⁻¹).1 - 1) * ((γ * R * γ⁻¹).1 - 1) = 0 ∧ IsSymplecticLie ((γ * R * γ⁻¹).1 - 1) := by
  have a1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have a2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have e : (γ * R * γ⁻¹).1 - 1 = γ.1 * (R.1 - 1) * (γ⁻¹).1 := by rw [mul_sub, sub_mul, mul_one, a1]; rfl
  have a3 := SymplecticGroup.mem_iff'.1 γ.2
  rw [e]
  generalize R.1 - 1 = N at h h' ⊢
  generalize (γ⁻¹).1 = w at a1 a2 ⊢
  refine ⟨by rw [mul_assoc, mul_assoc γ.1 N w, ← mul_assoc w, a2, one_mul, ← mul_assoc, mul_assoc γ.1, h]; simp, ?_⟩
  have b1 : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * w := by rw [← mul_one (γ.1ᵀ * _), ← a1, ← mul_assoc, a3]
  have b2 : J (Fin g) ℤ * γ.1 = wᵀ * J (Fin g) ℤ := by
    have := congrArg transpose b1
    simpa [J_transpose] using this
  have : (γ.1 * N * w)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (γ.1 * N * w) = wᵀ * (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) * w := by
    rw [transpose_mul, transpose_mul, mul_assoc wᵀ, mul_assoc Nᵀ, b1, ← mul_assoc (J _ _), ← mul_assoc (J _ _), b2]
    simp only [mul_add, add_mul, mul_assoc]
  exact this.trans (by rw [show Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N = 0 from h']; simp)
theorem act_mul (l2 : L2) (δ γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) : act (δ * γ).1 τ = act δ.1 (act γ.1 τ) := by
  rw [(l2 g).1, (l2 g).1, (l2 g).1, Submonoid.coe_mul, ThetaGaloisAction.toQ_mul,
    (((l2 g).2.2.2 _ ((l2 g).2.1 γ).1).2 τ h).2.2 _ ((l2 g).2.1 δ).1]
theorem normalisedNulls_act_eq_rootOfUnity_mul (hA : StabiliserThetaAction) (lv : IsGoodLevelWithMarking g M) (hM : 0 < M) (c₀ : LevelCharacteristic g M) {γ : Sp g} (h : γ ∈ stab g M ∧ Cong 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) : ∃ k : ℕ, ∀ τ ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0 → ∀ a,
      un l c₀ (act γ.1 τ) a = ex (1 / (8 * M ^ 2)) ^ k * un l c₀ τ ((γ⁻¹).1 *ᵥ a) := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ h.1 h.2
  obtain ⟨e, he⟩ : ∃ e, 8 * M ^ 2 = e + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  refine ⟨e * k, fun τ h1 h2 a => ?_⟩
  rw [((hk τ h1 h2).2.2 l hl).1, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec,
    ← mul_assoc, ← pow_add, ← add_one_mul, ← he, pow_mul, exp_inv_eight_mul_sq_pow_eq_one hM, one_pow, one_mul]
theorem rho_AdT_eq_of_Rel (fre : FreenessAtLevelFourPrime) (hM : 0 < M) {l : ℕ} (hl : l.Prime) (ho : Odd l) {τ : Pt g} (hτ : τ ∈ siegel g)
    {c₀ : LevelCharacteristic g M} {O : ValuationSubring ℂ} (h2 : O.valuation (2 * l : ℂ) = 1) (le : ∀ a, O.valuation (un l c₀ τ a) ≤ 1)
    {T : Finset (LevelCharacteristic g M)} (hT : Qtr T) (one : ∀ c ∈ T, O.valuation (ratio M c₀ τ c) = 1) {U : SymplecticIntVec g → ℂ} {ω : ℂ}
    (vω : O.valuation ω = 1) {a b : Sp g} (pa : CongPlusMinusOne 32 a.1) (pb : CongPlusMinusOne 32 b.1) (ra : Rel ω U (un l c₀ τ) O a.1)
    (rb : Rel ω U (un l c₀ τ) O b.1) : ThetaGaloisAction.rho l (AdjointTensor a) = ThetaGaloisAction.rho l (AdjointTensor b) := by
  obtain ⟨k, ra⟩ := ra
  obtain ⟨k', rb⟩ := rb
  have eu : ∀ x, (thetaNull₂ M τ c₀)⁻¹ * uC (2 * l) τ x = un l c₀ τ x := fun x => by rw [un, div_eq_inv_mul]
  have h0 : ω ^ k ≠ 0 := pow_ne_zero k fun h => by simp [h] at vω
  have F := fre g l hl ho τ hτ (thetaNull₂ M τ c₀)⁻¹ (ω ^ k' / ω ^ k) O a.1 b.1 h2
    (by rw [map_div₀, map_pow, map_pow, vω]; simp)
    (fun c => by
      simp only [eu]
      obtain ⟨c', hc', cl⟩ := hT.2 c
      choose x hx using cl
      refine ⟨le _, x, ?_⟩
      rw [show (l : ℤ) • c + (2 * (l : ℤ)) • x = (l : ℤ) • (c + (2 : ℤ) • x) by module,
        normalisedNulls_smul_eq_ratio hM hl.pos (c := c') fun i => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hx i]
      exact one c' hc')
    pa pb (ThetaGaloisAction.cg_iff.2 (congrArg _ (SymplecticGroup.mem_iff'.1 a.2)))
    (ThetaGaloisAction.cg_iff.2 (congrArg _ (SymplecticGroup.mem_iff'.1 b.2))) fun x => by
      have := O.valuation.map_sub_lt (rb x) (ra x)
      rw [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (ω ^ k') h0, mul_assoc, ← mul_sub, map_mul, map_pow, vω, one_pow,
        one_mul] at this
      rwa [eu, eu]
  exact rho_adjointTensor_eq_of_congruent (F.imp (fun h => ThetaGaloisAction.MatrixCongruentMod.of_dvd h (Dvd.intro_left _ rfl))
    fun h => ThetaGaloisAction.MatrixCongruentMod.of_dvd h (Dvd.intro_left _ rfl))
theorem tendsto_un_along_branch (tha : ThetaRationalCharAnalytic) {β : ℂ → SymmetricCoordinateSpace g} {b : SymmetricCoordinateSpace g} (h : Lim β b) {c₀ : LevelCharacteristic g M} (h0 : thetaNull₂ M (sym b) c₀ ≠ 0) (l : ℕ)
    (a : SymplecticIntVec g) : Tendsto (fun t : ℝ => un l c₀ (sym (β (t * I))) a) atTop (𝓝 (un l c₀ (sym b) a)) :=
  (th_lim tha h _).div (th_lim tha h _) h0

theorem brp (l2 : L2) (tha : ThetaRationalCharAnalytic) (pu : PeriodicAlgebraicAsymptotic) (br : BranchCoordinates) (hA : StabiliserThetaAction) (fre : FreenessAtLevelFourPrime) (ku : KummerThetaBranchMonodromy) : PlaceAtBranch := by
  intro g M m n lv L _ _ _ I c₀ t X T ξ Y J 𝒮 Γ ρ r y β e l R γ κ u₀ O v v' hT hξ ty _ C B o z0 hl hMl he per u1 u2 hκ
  obtain ⟨A1, A2⟩ := br g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y β hT hξ C B
  replace A2 := A2 l hl.pos
  have ⟨h16, ⟨_, ⟨hM, _⟩, _⟩, _⟩ := lv
  have pt : ∀ u ∈ UpperHalfPlaneSet₃, IsThetaPointOfPair I c₀ (t1 (β u)) (t2 (β u)) (β u).2 := fun u hu => (C.pts _ (B.2 u hu)).1
  have ty₀ : IsOfThetaNullType I X (β u₀).2 t := by
    obtain ⟨-, φ, -, a2⟩ := C.pts _ (B.2 _ o.1)
    exact (funext a2 : (β u₀).2 = _) ▸ is_val φ hξ ty
  have Aω : ∀ k : ℕ, IsAnalyticIntegralOnRay r y fun _ => ex (1 / (8 * M ^ 2)) ^ k := fun k =>
    integralOnRay_fun_pow (integralOnRay_congr (A1 I.ζ) fun u hu => (pt u hu).2.2.2.2.1) k
  obtain ⟨k₁, i1⟩ := normalisedNulls_act_eq_rootOfUnity_mul hA lv hM c₀ (C.st false γ) hl.pos
  obtain ⟨k₂, i2⟩ := normalisedNulls_act_eq_rootOfUnity_mul hA lv hM c₀ (C.st true γ) hl.pos
  have U1 : ∀ a, IsAnalyticIntegralOnRay r y fun u => un l c₀ (act (ρ false γ).1 (t1 (β u))) a := fun a =>
    integralOnRay_congr (integralOnRay_fun_mul (Aω k₁) (A2 _).1) fun u hu => (i1 _ (pt u hu).1 (pt u hu).2.2.1 a).symm
  have U2 : ∀ a, IsAnalyticIntegralOnRay r y fun u => un l c₀ (act (ρ true γ).1 (t2 (β u))) a := fun a =>
    integralOnRay_congr (integralOnRay_fun_mul (Aω k₂) (A2 _).2) fun u hu => (i2 _ (pt u hu).2.1 (pt u hu).2.2.2.1 a).symm
  obtain ⟨g1, k₀, j1⟩ := hA g M lv c₀ _ (C.st false γ).1 (C.st false γ).2
  obtain ⟨g2, k₃, j2⟩ := hA g M lv c₀ _ (C.st true γ).1 (C.st true γ).2
  obtain ⟨q1, q2⟩ := C.equi γ _ (B.2 _ o.1)
  rw [show t1 (actF γ.1 (β u₀)) = _ from q1, show t2 (actF γ.1 (β u₀)) = _ from q2, (pt _ o.1).2.2.2.2.1]
  obtain ⟨p1, p2, p3, p4, -, p5⟩ := pt _ o.1
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨κ1, κ2, b, b0, b1, b2⟩ := hκ rfl
    obtain ⟨-, k, j3⟩ := hA g M lv c₀ κ κ1 (ThetaGaloisAction.MatrixCongruentMod.of_dvd κ2 ⟨8, rfl⟩)
    obtain ⟨j4, -, j5⟩ := j3 _ b1.1 b0
    have sb : sym (actV κ b) = act κ.1 (sym b) := sym_coord_of_isSymm (ThetaGaloisAction.complexStructure_act_int l2 κ b1.1).1.1
    have d32 : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 h16
    have pm : CongPlusMinusOne 32 (ρ true γ * κ * (ρ false γ)⁻¹).1 := Or.inl (ThetaGaloisAction.cg_iff.2 (by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, ThetaGaloisAction.cg_iff.1 (ThetaGaloisAction.MatrixCongruentMod.of_dvd g2 d32), ThetaGaloisAction.cg_iff.1 κ2,
        ThetaGaloisAction.cg_iff.1 (cong_inv (ThetaGaloisAction.MatrixCongruentMod.of_dvd g1 d32))]; simp))
    have vω : O.valuation (ex (1 / (8 * M ^ 2))) = 1 := ThetaNullArithmetic.v_root _ (by positivity) (exp_inv_eight_mul_sq_pow_eq_one hM)
    have rel : ∀ x, O.valuation (un l c₀ (act (ρ false γ).1 (t1 (β u₀))) x - ex (1 / (8 * M ^ 2)) ^ (k₁ + k + k₃) *
        un l c₀ (act (ρ true γ).1 (t2 (β u₀))) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x => by
      rw [i1 _ p1 p3, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, pow_add, mul_assoc,
        ← ((j2 _ p2 p4).2.2 l hl.pos).1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, vω, one_pow, one_mul]
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a
      have t0 := (tendsto_un_along_branch tha b1 b0 l a).sub
        ((tendsto_un_along_branch tha b2 (by rw [sb]; exact j4) l (κ.1 *ᵥ a)).const_mul (ex (1 / (8 * M ^ 2)) ^ k))
      rw [sb, ← (j5 l hl.pos).1 a, sub_self] at t0
      have := ord_lt pu o (integralOnRay_fun_sub (A2 a).1 (integralOnRay_fun_mul (Aω k) (A2 (κ.1 *ᵥ a)).2)) t0
      exact this
    refine ⟨fun _ => ⟨_, pm, _, rel⟩, ?_⟩
    rintro ⟨γ', pm', rel', dv⟩
    have le : ∀ i, O.valuation ((β u₀).2 i) ≤ 1 := fun i => by have := ord_le pu o (A1 i); exact this
    have h2l : (2 * l : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hl.ne_zero)
    have := rho_AdT_eq_of_Rel fre hM hl (hl.odd_of_ne_two (by have := Nat.le_of_dvd hM h16; omega))
      (ThetaGaloisAction.complexStructure_act_int l2 (ρ true γ) p2).1
      (unit_of (by have := ord_le pu o (integralOnRay_ratCast (2 * l)); push_cast at this; exact this)
        (by have := ord_le pu o (integralOnRay_ratCast (2 * l)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ h2l))
      (fun a => by have := ord_le pu o (U2 a); exact this) ty₀.1 (fun c' hc' => by
        have := ty₀.2.2.1
        rw [← Finset.mul_prod_erase _ _ hc', mul_left_comm] at this
        rw [(j2 _ p2 p4).2.1, ← (p5 c').2]
        refine unit_of (le _) ?_ this
        rw [map_mul, map_prod]
        exact mul_le_one' (le _) (Finset.prod_le_one' fun _ _ => le _)) vω pm pm' ⟨_, rel⟩ rel'
    refine dvdEntries_sub_iff_rho_eq.2 ?_
    rw [map_mul, map_mul, this, ← map_mul, ← map_mul]; exact dvdEntries_sub_iff_rho_eq.1 dv
  · refine ⟨by simp, ?_⟩
    rintro ⟨N, s, hs, nl, ha⟩
    obtain ⟨s₀, -, az⟩ := pu _ r y _ (A1 I.z) ⟨u₀, o.1, z0⟩
    have eR : ρ false (γ * R * γ⁻¹) = ρ false γ * ρ false R * (ρ false γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨c1, c2⟩ := conj_uni (ρ false γ) _ u1 u2
    rw [← eR] at c1 c2
    obtain ⟨b, hb⟩ := ku g M lv c₀ (fun u => act (ρ false γ).1 (t1 (β u))) (fun u => (β u).2 I.z) _ e l s₀ N s hl hMl he (C.st false _).1
      (C.st false _).2 c1 c2 (fun u hu => ⟨(ThetaGaloisAction.complexStructure_act_int l2 _ (pt u hu).1).1, (j1 _ (pt u hu).1 (pt u hu).2.2.1).1, by
        rw [per u hu, show t1 (actF R.1 (β u)) = _ from (C.equi R _ (B.2 u hu)).1, ← act_mul l2 _ _ (pt u hu).1,
          ← act_mul l2 _ _ (pt u hu).1, eR, inv_mul_cancel_right], by rw [per u hu]; rfl⟩) az nl.1 fun a => by
        obtain ⟨η, D, k, ⟨hD, sl⟩, qc⟩ := ha a
        rw [← map_pow, ← map_pow] at sl
        obtain ⟨q, -, aq⟩ := pu _ r y _ (U1 ((4 : ℤ) • a + (2 * l : ℤ) • η)) ⟨u₀, o.1, fun h => by
          rw [h, zero_pow hD.ne', map_zero] at sl
          exact pow_ne_zero k z0 ((map_eq_zero _).1 sl.symm)⟩
        exact ⟨η, D, k, q, hD, aq, le_antisymm
          ((o.2.2 _ _ _ _ (integralOnRay_fun_pow (A1 _) k) (integralOnRay_fun_pow (U1 _) D) (asymptoticExpAtImInfty_pow az k) (asymptoticExpAtImInfty_pow aq D)).1 sl.ge)
          ((o.2.2 _ _ _ _ (integralOnRay_fun_pow (U1 _) D) (integralOnRay_fun_pow (A1 _) k) (asymptoticExpAtImInfty_pow aq D) (asymptoticExpAtImInfty_pow az k)).1 sl.le), qc⟩
    exact ad_comm hl hs hb nl.2

end SiegelZilberPink.SiegelHeightBound.R
