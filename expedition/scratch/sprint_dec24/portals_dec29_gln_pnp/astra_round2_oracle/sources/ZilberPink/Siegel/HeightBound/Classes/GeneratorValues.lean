import ZilberPink.Siegel.HeightBound.ArithmeticStatements
import ZilberPink.Siegel.AuxiliaryFunction.Basic
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym Tot Fib IsCov UpperHalfPlaneSet₃ actF actV)
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat HasPolyHouseBound PS)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L]

theorem mem_ratIntegralClosure_of_natCast_mul_mem {σ : Type} {T : σ → L} {N : ℕ} (hN : 0 < N) {a : L} (h : (N : L) * a ∈ AZ T) : a ∈ IntegralClosureRat T := by
  have N0 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have : a = (((N : ℚ)⁻¹ : ℚ) : L) * (N * a) := by push_cast; field_simp
  rw [this]
  exact mul_mem (ScaleAuxiliaryFunction.ratCast_mem_integralClosureRat T _) (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ h)

theorem optionCoord_finSuccEquiv (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : cw w (finSuccEquiv n i) = w i := by simp [cw]

theorem Cov.mono {I : Idx g M m} {c₀ : LevelCharacteristic g M} {T : Fin (n + 1) → L} {ξ : Fin m → L} {Y Y' : ℕ}
    {J : MvPolynomial (Fin (n + 1)) ℤ} {S : Set (TT g n m)} {Γ : Subgroup (Sp (g + g))} {ρ : Bool → Γ →* Sp g}
    (h : Cov I c₀ T ξ Y J S Γ ρ) (hY : Y ≤ Y') : Cov I c₀ T ξ Y' J S Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  exact { h with
    size := ⟨h.size.1.trans hR, h.size.2.trans (Real.exp_le_exp.2 hR)⟩
    deg := h.deg.trans hY
    fibreOrbitsLe₂ := fun w => let ⟨A, a, b⟩ := h.fibreOrbitsLe₂ w; ⟨A, a.trans hR, b⟩ }

def key (l : ℕ) (c₀ : LevelCharacteristic g M) (q : Fib (g + g) (Fin m)) : (Fin m → ℂ) × (SymplecticIntVec g → ℂ) × (SymplecticIntVec g → ℂ) :=
  (q.2, un l c₀ (t1 q), un l c₀ (t2 q))

variable (G : Gen g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def Gen.x (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))⟩
def Gen.a (a : SymplecticIntVec g) : G.K T ξ := ⟨G.U a, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨a, rfl⟩))⟩
def Gen.b (a : SymplecticIntVec g) : G.K T ξ := ⟨G.U' a, IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)⟩

theorem res_eq_iff {c₀ : LevelCharacteristic g M} {l : ℕ} {σ σ' : L ≃ₐ[K0 T] L} {p p' : TT g n m}
    (h : ModelPointLiesUnder G c₀ l T ξ (fun a => G.j (σ a)) p) (h' : ModelPointLiesUnder G c₀ l T ξ (fun a => G.j (σ' a)) p') :
    res (G.K T ξ) σ = res (G.K T ξ) σ' ↔ key l c₀ p.2 = key l c₀ p'.2 := by
  constructor
  · intro e
    have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
    · exact (h.2.1 i).trans ((e' (G.x T ξ i)).trans (h'.2.1 i).symm)
    · exact (h.2.2.2 a).1.symm.trans ((e' (G.a T ξ a)).trans (h'.2.2.2 a).1)
    · exact (h.2.2.2 a).2.symm.trans ((e' (G.b T ξ a)).trans (h'.2.2.2 a).2)
  · intro e
    refine IntermediateField.adjoin_algHom_ext (K0 T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
    · exact (h.2.1 i).symm.trans ((congrFun (congrArg (·.1) e) i).trans (h'.2.1 i))
    · exact (h.2.2.1 k).trans (h'.2.2.1 k).symm
    · exact (h.2.2.2 a).1.trans ((congrFun (congrArg (·.2.1) e) a).trans (h'.2.2.2 a).1.symm)
    · exact (h.2.2.2 a).2.trans ((congrFun (congrArg (·.2.2) e) a).trans (h'.2.2.2 a).2.symm)
end

theorem normalisedNulls_act_eq_of_eq (hA : StabiliserThetaAction) {g M : ℕ} (lv : IsGoodLevelWithMarking g M) {c₀ : LevelCharacteristic g M} {γ : Sp g} (hγ : γ ∈ stab g M ∧ Cong 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) {τ τ' : Pt g} (h : τ ∈ siegel g) (h0 : thetaNull₂ M τ c₀ ≠ 0) (h' : τ' ∈ siegel g) (h0' : thetaNull₂ M τ' c₀ ≠ 0)
    (e : un l c₀ τ = un l c₀ τ') : un l c₀ (act γ.1 τ) = un l c₀ (act γ.1 τ') := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ hγ.1 hγ.2
  funext b
  have hb : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := ((hk τ h h0).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := ((hk τ' h' h0').2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [hb] at a1 a2
  rw [e, a2] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

theorem exists_ker {g : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* Sp g) (N : ℕ) (hN : 0 < N) :
    ∃ H : Subgroup Γ, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∀ j, Cong N (ρ j h).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let f : Bool → Γ →* Mat g (ZMod N) := fun j =>
    (RingHom.mapMatrix (Int.castRingHom (ZMod N))).toMonoidHom.comp ((symplecticGroup (Fin g) ℤ).subtype.comp (ρ j))
  let ψ := (Pi.monoidHom f).toHomUnits
  refine ⟨ψ.ker, inferInstance, inferInstance, fun h hh j a b => ?_⟩
  have e : f j h = 1 := congrFun (congrArg Units.val (MonoidHom.mem_ker.1 hh)) j
  have e2 : (((ρ j h).1 a b : ℤ) : ZMod N) = (1 : Mat g (ZMod N)) a b := congrFun (congrFun e a) b
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, e2, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem integralOnRay_one_and_asymptoticExp_one {d : Type} (r : ℝ) (y : d → ℂ) : IsAnalyticIntegralOnRay r y (fun _ => 1) ∧ AsymptoticExpAtImInfty (fun _ => 1) 0 := by
  refine ⟨⟨analyticOnNhd_const, Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C _, fun u _ => by simp⟩,
    1, one_ne_zero, ?_⟩
  simp only [ex, Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, div_one]
  exact tendsto_const_nhds

theorem le_two_pow_pow_of_le_exp_pow {X K e c Nb : ℕ} (hX : 2 ≤ X) (h : (Nb : ℝ) ≤ Real.exp ((((X ^ (e + 1) : ℕ) : ℝ) + K) ^ c)) :
    Nb ≤ 2 ^ (X + K) ^ ((e + 1) * c + 1) := by
  have a : X ^ (e + 1) + K ≤ (X + K) ^ (e + 1) :=
    le_trans (Nat.add_le_add_left (Nat.le_self_pow (by omega) K) _) (pow_add_pow_le (by omega) (by omega) (by omega))
  have b : 2 * (X ^ (e + 1) + K) ^ c ≤ (X + K) ^ ((e + 1) * c + 1) := by
    rw [pow_succ' (X + K), pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left a _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) b)
  have d : Real.exp (((X ^ (e + 1) + K) ^ c : ℕ) : ℝ) ≤ 4 ^ (X ^ (e + 1) + K) ^ c := by
    rw [← mul_one ((_ : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have : (Nb : ℝ) ≤ 2 ^ (2 * (X ^ (e + 1) + K) ^ c) := by
    rw [pow_mul]
    refine h.trans (le_trans (le_of_eq ?_) (d.trans (le_of_eq (by norm_num))))
    push_cast; rfl
  exact_mod_cast this
end SiegelZilberPink.SiegelHeightBound
