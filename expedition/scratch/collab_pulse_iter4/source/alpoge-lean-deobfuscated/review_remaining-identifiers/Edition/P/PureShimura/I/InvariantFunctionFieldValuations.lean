/- Reading edition
Develops weighted homogeneity and subgroup invariance for functions on a scaled space,
builds the subring of field elements with well-defined values at a point, and uses
coordinate ratios and derivations to produce chart algebras containing finite sets.
-/

import Mathlib
import P.PureShimura.D.DifferentialChartsAndFrameLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2

open MatrixGroup (AuxiliaryBounds AlgNumbers harm)

section ArithmeticAction2
variable {T : AuxiliaryBounds}

theorem isHomogeneous_iff2 {j : ℕ} {f : T.R} : T.extendedDegree j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem isHomogeneous_zero5 (j : ℕ) : T.extendedDegree j 0 := isHomogeneous_iff2.2 fun s x => by simp

theorem isHomogeneous_one3 : T.extendedDegree 0 1 := isHomogeneous_iff2.2 fun s x => by simp

theorem isHomogeneous_algebraMap4 (q : AlgNumbers) : T.extendedDegree 0 (algebraMap AlgNumbers T.R q) := isHomogeneous_iff2.2 fun s x => by simp

theorem isHomogeneous_mul {i j : ℕ} {f g : T.R} (hf : T.extendedDegree i f) (hg : T.extendedDegree j g) : T.extendedDegree (i + j) (f * g) :=
  isHomogeneous_iff2.2 fun s x => by rw [map_mul, map_mul, isHomogeneous_iff2.1 hf s x, isHomogeneous_iff2.1 hg s x, pow_add]; ring

theorem isHomogeneous_add5 {j : ℕ} {f g : T.R} (hf : T.extendedDegree j f) (hg : T.extendedDegree j g) : T.extendedDegree j (f + g) :=
  isHomogeneous_iff2.2 fun s x => by rw [map_add, map_add, isHomogeneous_iff2.1 hf s x, isHomogeneous_iff2.1 hg s x]; ring

theorem isHomogeneous_neg4 {j : ℕ} {f : T.R} (hf : T.extendedDegree j f) : T.extendedDegree j (-f) :=
  isHomogeneous_iff2.2 fun s x => by rw [map_neg, map_neg, isHomogeneous_iff2.1 hf s x]; ring

theorem isHomogeneous_pow {j : ℕ} {f : T.R} (hf : T.extendedDegree j f) (n : ℕ) : T.extendedDegree (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (isHomogeneous_one3 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact isHomogeneous_mul ih hf

theorem eq_zero_of_ev_eq_zero3 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgNumbers id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgNumbers).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem coeffs_of_scaling_identity2 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∑ i ∈ Finset.range N, s ^ i * c i = s ^ l * A) :
    (∀ i ∈ Finset.range N, c i = if i = l then A else 0) ∧ (l ∉ Finset.range N → A = 0) := by
  have hp0 : (∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i - Polynomial.C A * Polynomial.X ^ l) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({0}ᶜ : Set ℂ))
    · intro s hs
      show Polynomial.eval s _ = 0
      simp only [Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [sub_eq_zero]
      calc ∑ i ∈ Finset.range N, c i * s ^ i = ∑ i ∈ Finset.range N, s ^ i * c i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = s ^ l * A := h s hs
        _ = A * s ^ l := mul_comm _ _
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hc : ∀ n, (if n ∈ Finset.range N then c n else 0) - (if n = l then A else 0) = 0 := by
    intro n
    have := congrArg (fun q => Polynomial.coeff q n) hp0
    simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq] at this
    exact this
  refine ⟨fun i hi => ?_, fun hl => ?_⟩
  · have := hc i
    rw [if_pos hi] at this
    exact sub_eq_zero.1 this
  · have := hc l
    rw [if_neg hl, if_pos rfl, zero_sub, neg_eq_zero] at this
    exact this

theorem homogeneous_sum_components {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.extendedDegree j f) (hg : ∀ i, T.extendedDegree i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply coeffs_of_scaling_identity2 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := isHomogeneous_iff2.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [isHomogeneous_iff2.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => eq_zero_of_ev_eq_zero3 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply eq_zero_of_ev_eq_zero3; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply eq_zero_of_ev_eq_zero3; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem isHomogeneous_of_mul_cancel {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.extendedDegree j g) (hProdDeg4 : T.extendedDegree (l + j) (a * g)) : T.extendedDegree l a := by
  obtain ⟨N, c, hc, ha⟩ := T.inducedMap a
  have hCoeffZero : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi hIL
    have hm : c i * g = 0 := by
      apply eq_zero_of_ev_eq_zero3; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (coeffs_of_scaling_identity2 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg hIL, zero_mul]
        · intro s hs
          have e1 := isHomogeneous_iff2.1 hProdDeg4 (Units.mk0 s hs) x
          have e2 := isHomogeneous_iff2.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have hEvalSmul : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [isHomogeneous_iff2.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := hEvalSmul
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi hIL => hCoeffZero i hi hIL)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => hCoeffZero i hi (fun h => hl (h ▸ hi)))]
    exact isHomogeneous_zero5 l

theorem invariant_mul4 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.fixedPoints A) (hg : g ∈ T.fixedPoints A) : f * g ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem invariant_add3 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.fixedPoints A) (hg : g ∈ T.fixedPoints A) : f + g ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem invariant_neg3 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.fixedPoints A) : -f ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem invariant_one3 {A : Subgroup T.G} : (1 : T.R) ∈ T.fixedPoints A := fun γ _ => map_one _
theorem invariant_zero3 {A : Subgroup T.G} : (0 : T.R) ∈ T.fixedPoints A := fun γ _ => map_zero _
theorem invariant_pow3 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.fixedPoints A) (n : ℕ) : f ^ n ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem mem_invariant_bot (f : T.R) : f ∈ T.fixedPoints ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem val_unique3 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem val_add23 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, hfGraded, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hfPrimeGraded, hDenHomOther2, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, invariant_add3 (invariant_mul4 hf hg') (invariant_mul4 hf' hg), g * g', invariant_mul4 hg hg',
    isHomogeneous_add5 (isHomogeneous_mul hfGraded hDenHomOther2) (by rw [add_comm]; exact isHomogeneous_mul hfPrimeGraded third_joint_of_generation_and_bounds), isHomogeneous_mul third_joint_of_generation_and_bounds hDenHomOther2,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem val_mul55 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, hfGraded, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hfPrimeGraded, hDenHomOther2, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', invariant_mul4 hf hf', g * g', invariant_mul4 hg hg', isHomogeneous_mul hfGraded hfPrimeGraded, isHomogeneous_mul third_joint_of_generation_and_bounds hDenHomOther2,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem val_neg8 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, hfGraded, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  refine ⟨j, -f, invariant_neg3 hf, g, hg, isHomogeneous_neg4 hfGraded, third_joint_of_generation_and_bounds, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem val_zero16 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, invariant_zero3, 1, invariant_one3, isHomogeneous_zero5 0, isHomogeneous_one3, by simp, by simp, by simp⟩

theorem val_one9 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, invariant_one3, 1, invariant_one3, isHomogeneous_one3, isHomogeneous_one3, by simp, by simp, by simp⟩

theorem val_inv26 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, hfGraded, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have hIotaFNeZero : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply hIotaFNeZero; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, third_joint_of_generation_and_bounds, hfGraded, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end ArithmeticAction2

def regularAtSubring2 (T : AuxiliaryBounds) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_mul55 h h'⟩
  one_mem' := ⟨1, val_one9⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_add23 h h'⟩
  zero_mem' := ⟨0, val_zero16⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, val_neg8 h⟩

theorem mem_regularAtSubring2 {T : AuxiliaryBounds} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ regularAtSubring2 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def evalAtHom2 (T : AuxiliaryBounds) (A : Subgroup T.G) (x : T.X) : regularAtSubring2 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := val_unique3 (Classical.choose_spec (regularAtSubring2 T A x).one_mem) val_one9
  map_mul' a b := val_unique3 (Classical.choose_spec (a * b).2) (val_mul55 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := val_unique3 (Classical.choose_spec (regularAtSubring2 T A x).zero_mem) val_zero16
  map_add' a b := val_unique3 (Classical.choose_spec (a + b).2) (val_add23 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem val_evalAtHom2 {T : AuxiliaryBounds} {A : Subgroup T.G} {x : T.X} (a : regularAtSubring2 T A x) : Val A x a.1 (evalAtHom2 T A x a) :=
  Classical.choose_spec a.2

theorem exists_local_eval_subring (T : AuxiliaryBounds) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨regularAtSubring2 T A x, evalAtHom2 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, val_unique3 (val_evalAtHom2 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact val_evalAtHom2 ⟨a, ha⟩
  · intro a ha; exact ⟨_, val_inv26 (val_evalAtHom2 a) ha⟩

def rangePreimage3 {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem phi_rangePreimage3 {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (rangePreimage3 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def liftThroughPhi2 {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := rangePreimage3 T Ψ h
  map_one' := T.φ.injective (by rw [phi_rangePreimage3, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [phi_rangePreimage3, map_mul, map_mul, phi_rangePreimage3, phi_rangePreimage3])
  map_zero' := T.φ.injective (by rw [phi_rangePreimage3, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [phi_rangePreimage3, map_add, map_add, phi_rangePreimage3, phi_rangePreimage3])

theorem phi_liftThroughPhi2 {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (liftThroughPhi2 T Ψ h s) = Ψ s := phi_rangePreimage3 T Ψ h s

section LieComparison
variable {T : AuxiliaryBounds}

def fractionAction3 (T : AuxiliaryBounds) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem fractionAction_iota2 (g : T.G) (r : T.R) : fractionAction3 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem rho_rho_inv3 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem fractionAction_inv_cancel3 (g : T.G) (y : T.Ω) : fractionAction3 T g (fractionAction3 T g⁻¹ y) = y := by
  have : ((fractionAction3 T g).toRingHom.comp (fractionAction3 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [fractionAction_iota2, fractionAction_iota2, rho_rho_inv3]
  exact congrArg (fun ψ => ψ y) this

theorem ev_rho_eq_ev_inv_smul3 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.ev_smul_action g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem isHomogeneous_rho2 {j : ℕ} {f : T.R} (g : T.G) (hf : T.extendedDegree j f) : T.extendedDegree j (T.ρ g f) :=
  isHomogeneous_iff2.2 fun s x => by rw [ev_rho_eq_ev_inv_smul3, ev_rho_eq_ev_inv_smul3, T.stabilizer_proj_eq_of_cond_indep, isHomogeneous_iff2.1 hf]

theorem fractionAction_phi_mem_range2 (g : T.G) (a : T.F) : fractionAction3 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.mem_const_range_iff (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.mem_const_range_iff _).2 ⟨j, T.ρ g f, T.ρ g h, isHomogeneous_rho2 g hf, isHomogeneous_rho2 g hh, ?_⟩
  rw [ha, map_div₀, fractionAction_iota2, fractionAction_iota2]

def fieldAction3 (T : AuxiliaryBounds) (g : T.G) : T.F →+* T.F :=
  liftThroughPhi2 T ((fractionAction3 T g).toRingHom.comp T.φ) (fun a => fractionAction_phi_mem_range2 g a)

theorem phi_fieldAction3 (g : T.G) (a : T.F) : T.φ (fieldAction3 T g a) = fractionAction3 T g (T.φ a) :=
  phi_liftThroughPhi2 T _ _ a

theorem exists_pullback_hom_val2 (T : AuxiliaryBounds) : ∀ g : T.G, ∃ π, encodedChartWitness g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨fieldAction3 T g⁻¹, fun a => phi_fieldAction3 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, hfGraded, hhGraded, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, mem_invariant_bot _, T.ρ g h, mem_invariant_bot _, isHomogeneous_rho2 g hfGraded, isHomogeneous_rho2 g hhGraded,
      by rwa [T.ev_smul_action], ?_, by rw [T.ev_smul_action, T.ev_smul_action]; exact hc⟩
    rw [phi_fieldAction3] at ha
    have := congrArg (fractionAction3 T g) ha
    rwa [map_mul, fractionAction_inv_cancel3, fractionAction_iota2, fractionAction_iota2] at this
  · rintro ⟨j, f, -, h, -, hfGraded, hhGraded, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, mem_invariant_bot _, T.ρ g⁻¹ h, mem_invariant_bot _, isHomogeneous_rho2 g⁻¹ hfGraded, isHomogeneous_rho2 g⁻¹ hhGraded,
      by rwa [ev_rho_eq_ev_inv_smul3, inv_inv], ?_, by rw [ev_rho_eq_ev_inv_smul3, ev_rho_eq_ev_inv_smul3, inv_inv]; exact hc⟩
    rw [phi_fieldAction3, ← fractionAction_iota2, ← fractionAction_iota2, ← map_mul, ha]

theorem iota_ne_zero_of_ev_ne_zero2 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem coordRatio_mem_range (m : T.termModel) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.mem_const_range_iff _).2 ⟨1, m.z l, m.z i0, m.hOneLeZ2 l, m.hOneLeZ2 i0, rfl⟩

def coordRatio (m : T.termModel) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (coordRatio_mem_range m i0 l))

theorem phi_coordRatio (m : T.termModel) (i0 l : m.κ) : T.φ (coordRatio m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (coordRatio_mem_range m i0 l))

theorem derivation_sum_apply10 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem derivation_eq_basis_sum2 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [derivation_sum_apply10]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem derivation_eq_dual_sum2 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, derivation_eq_basis_sum2 (d i) (t b)]
    rfl
  have hMN := mul_eq_one_comm.1 hNM
  have key : ∀ a'', ∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' = T.d.repr D a'' := by
    intro a''
    have := congrFun (show Matrix.vecMul (Matrix.vecMul (fun a => T.d.repr D a) (Matrix.of fun a b => T.d a (t b)))
        (Matrix.of fun i a => T.d.repr (d i) a) = fun a => T.d.repr D a by
      rw [Matrix.vecMul_vecMul, hMN, Matrix.vecMul_one]) a''
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply] at this
    exact this
  symm
  calc ∑ j, D (t j) * d j a
      = ∑ j, ∑ a'', (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' * T.d a'' a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [derivation_eq_basis_sum2 D (t j), derivation_eq_basis_sum2 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (derivation_eq_basis_sum2 D a).symm

theorem exists_chart_defined_at2 (m : T.termModel) (x : T.X) : ∃ c : complementDigitSum m T.n, c.Support2 x := by
  obtain ⟨I, hI, -⟩ := m.theta_tangent_eq_zero_of_proportional x
  let t : Fin T.n → T.F := fun b => coordRatio m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => phi_coordRatio m (I 0) (I b.succ))
    rw [AuxiliaryBounds.detPowerForm, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨phi_coordRatio m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [derivation_sum_apply10]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem derivation_algebraic_eq_zero3 {K : Type} [Field K] (ψ : AlgNumbers →+* K) (D : Derivation ℤ K K) (q : AlgNumbers) : D (ψ q) = 0 := by
  have : CharZero K := charZero_of_injective_ringHom ψ.injective
  have hDRatZero : ∀ r : ℚ, D (r : K) = 0 := by
    intro r
    have hn : D (r.num : K) = 0 := by
      have := D.map_algebraMap r.num
      rwa [eq_intCast] at this
    have hd : D (r.den : K) = 0 := D.map_natCast r.den
    rw [Rat.cast_def, Derivation.leibniz_div, hn, hd, smul_zero, smul_zero, sub_zero, smul_zero]
  let D' : Derivation ℚ K K := Derivation.mk'
    { toFun := D, map_add' := D.map_add, map_smul' := fun r a => by
        rw [Rat.smul_def, Derivation.leibniz, hDRatZero, smul_zero, add_zero, RingHom.id_apply, Rat.smul_def, smul_eq_mul] }
    (fun a b => D.leibniz a b)
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hsep : (minpoly ℚ q).Separable := (minpoly.irreducible hq).separable
  have hp0 := minpoly.aeval ℚ q
  have hp' := hsep.aeval_derivative_ne_zero hp0
  have h1 : Polynomial.aeval (ψ q) (minpoly ℚ q) = 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply, hp0, map_zero]
  have h2 : Polynomial.aeval (ψ q) (Polynomial.derivative (minpoly ℚ q)) ≠ 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply]
    exact fun h => hp' (ψ.toRatAlgHom.toRingHom.injective (h.trans (map_zero _).symm))
  have h3 := D'.map_aeval (minpoly ℚ q) (ψ q)
  rw [h1, map_zero, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h2

theorem rho_coord_of_mem_level2 (m : T.termModel) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem fieldAction_coordRatio_of_mem2 (m : T.termModel) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : fieldAction3 T γ (coordRatio m i0 l) = coordRatio m i0 l :=
  T.φ.injective (by rw [phi_fieldAction3, phi_coordRatio, map_div₀, fractionAction_iota2, fractionAction_iota2, rho_coord_of_mem_level2 m hγ, rho_coord_of_mem_level2 m hγ])

theorem fieldAction_inv_cancel3 (γ : T.G) (a : T.F) : fieldAction3 T γ (fieldAction3 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [phi_fieldAction3, phi_fieldAction3, fractionAction_inv_cancel3])

theorem fieldAction_derivation_invariant2 (m : T.termModel) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : fieldAction3 T γ⁻¹ a = a) : fieldAction3 T γ (d i a) = d i a := by
  have hTFixed : ∀ b, fieldAction3 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [phi_fieldAction3, ht, map_div₀, fractionAction_iota2, fractionAction_iota2, rho_coord_of_mem_level2 m (inv_mem hγ), rho_coord_of_mem_level2 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => fieldAction3 T γ (d i (fieldAction3 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show fieldAction3 T γ (d i (fieldAction3 T γ⁻¹ (a * b))) = a • fieldAction3 T γ (d i (fieldAction3 T γ⁻¹ b)) + b • fieldAction3 T γ (d i (fieldAction3 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, fieldAction_inv_cancel3, fieldAction_inv_cancel3,
        smul_eq_mul, smul_eq_mul])
  have hDerivT : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show fieldAction3 T γ (d i (fieldAction3 T γ⁻¹ (t b))) = _
    rw [hTFixed, hdt]
    split_ifs <;> simp
  have h := derivation_eq_dual_sum2 rfl t d hdt D' a
  simp only [hDerivT, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = fieldAction3 T γ (d i a) := by show fieldAction3 T γ (d i (fieldAction3 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem exists_invariant_numerator_derivation (m : T.termModel) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.fixedPoints m.Γ ∧ T.extendedDegree (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (coordRatio m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := coordRatio m (I 0) l with hu
  have hEvJNe : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have hDExpand : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => derivation_eq_dual_sum2 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have hPhiUpdate : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact phi_coordRatio m (I 0) l
    · rw [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (Fin.succ_injective _ h))]; exact ht b
  have hM' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)) = (Matrix.of fun a b => T.d a (t b)) * Matrix.updateCol 1 i (fun j => d j u) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, hDExpand a]; simp only [Matrix.updateCol_self, Matrix.of_apply]
    · rw [Function.update_of_ne hb]
      simp only [Matrix.updateCol_ne hb, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdet' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)).det = (Matrix.of fun a b => T.d a (t b)).det * d i u := by
    rw [hM', Matrix.det_mul, ← Matrix.cramer_apply, Matrix.cramer_one]; rfl
  have hvol : T.detPowerForm (Function.update t i u) = T.detPowerForm t * (T.φ (d i u)) ^ T.k := by
    rw [AuxiliaryBounds.detPowerForm, AuxiliaryBounds.detPowerForm, hdet', mul_pow]; simp only [map_mul, map_pow]; ring
  have hJ' : T.ι (m.J (Function.update I i.succ l)) = T.ι (m.J I) * T.φ (d i u) ^ T.k := by
    rw [m.jac (Function.update I i.succ l) (Function.update t i u) hPhiUpdate, m.jac I t ht, hvol, hI0]; ring

  have hint : IsIntegral T.R (T.ι (m.J I) * T.φ (d i u)) := by
    refine ⟨Polynomial.X ^ T.k - Polynomial.C (m.J I ^ (T.k - 1) * m.J (Function.update I i.succ l)),
      Polynomial.monic_X_pow_sub_C _ T.kpos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, map_pow, hJ', mul_pow, sub_eq_zero]
    calc T.ι (m.J I) ^ T.k * T.φ (d i u) ^ T.k = T.ι (m.J I) ^ (T.k - 1 + 1) * T.φ (d i u) ^ T.k := by
          rw [Nat.sub_add_cancel T.kpos]
      _ = _ := by ring
  obtain ⟨integralPreimage, hr0⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hInvariantMem : integralPreimage ∈ T.fixedPoints m.Γ := by
    intro γ hγ
    apply IsFractionRing.injective T.R T.Ω
    rw [← fractionAction_iota2, hr0, map_mul, fractionAction_iota2, m.hJMem5 I γ hγ, ← phi_fieldAction3,
      fieldAction_derivation_invariant2 m I t d ht hdt hγ i u (fieldAction_coordRatio_of_mem2 m (inv_mem hγ) (I 0) l)]
  have hPhiNe3 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply hEvJNe
    have hj := m.jac I t ht
    rw [AuxiliaryBounds.detPowerForm, h0, mul_zero, mul_zero] at hj
    rw [IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero]
  obtain ⟨hFirstCond, f1, g1, hf1, hg1, he1⟩ :=
    (T.mem_const_range_iff _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply hPhiNe3; rw [he1, map_zero, div_zero]
  have hIotaGNeZero : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have hJacEq : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [AuxiliaryBounds.detPowerForm, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hIotaGNeZero]
  have hJDegree : T.extendedDegree (T.k * (T.n + 1) + 1) (m.J I) := by
    apply isHomogeneous_of_mul_cancel hg10 hg1
    rw [hJacEq, show T.k * (T.n + 1) + 1 + hFirstCond = 1 * (T.k * (T.n + 1)) + (1 + hFirstCond) by ring]
    exact isHomogeneous_mul (isHomogeneous_pow (m.hOneLeZ2 (I 0)) _) (isHomogeneous_mul T.hNeZeroUnit.2 hf1)
  have hExtendedDegree : T.extendedDegree (T.k * (T.n + 1) + 1) integralPreimage := by
    obtain ⟨commonDegree, f2, g2, hf2, hg2, hDerivFraction⟩ := (T.mem_const_range_iff _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases hG2Zero2 : g2 = 0
    · have h0 : integralPreimage = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, hDerivFraction, hG2Zero2, map_zero, div_zero, mul_zero]
      rw [h0]; exact isHomogeneous_zero5 _
    · apply isHomogeneous_of_mul_cancel hG2Zero2 hg2
      have h1 : integralPreimage * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, hDerivFraction, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hG2Zero2)]
      rw [h1]; exact isHomogeneous_mul hJDegree hf2
  exact ⟨integralPreimage, hInvariantMem, hExtendedDegree, by rw [hr0, mul_comm]⟩

theorem eval_homogeneous_scale6 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hSumExponents : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hSumExponents]
  ring

theorem ev_aeval_coords (m : T.termModel) (x : T.X) (Q : MvPolynomial m.κ AlgNumbers) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem isHomogeneous_aeval2 (m : T.termModel) {Q : MvPolynomial m.κ AlgNumbers} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.extendedDegree i (MvPolynomial.aeval m.z Q) := isHomogeneous_iff2.2 fun s x => by
  rw [ev_aeval_coords, ev_aeval_coords]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [isHomogeneous_iff2.1 (m.hOneLeZ2 l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval_homogeneous_scale6 _ _ _ hQ]

def algebraicToField (T : AuxiliaryBounds) : AlgNumbers →+* T.F :=
  liftThroughPhi2 T (T.ι.comp (algebraMap AlgNumbers T.R)) (fun q => (T.mem_const_range_iff _).2 ⟨0, algebraMap AlgNumbers T.R q, 1, isHomogeneous_algebraMap4 q, isHomogeneous_one3,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem phi_algebraicToField (q : AlgNumbers) : T.φ (algebraicToField T q) = T.ι (algebraMap AlgNumbers T.R q) := phi_liftThroughPhi2 T _ _ q


end LieComparison

section MatrixReduction2
variable {T : AuxiliaryBounds}

def coeffSet6 {σ : Type} (P : MvPolynomial σ AlgNumbers) : Finset AlgNumbers := P.support.image fun s => P.coeff s

theorem coeff_mem_coeffSet {σ : Type} (P : MvPolynomial σ AlgNumbers) {s : σ →₀ ℕ} (hs : s ∈ P.support) : P.coeff s ∈ coeffSet6 P :=
  Finset.mem_image_of_mem _ hs

theorem isHomogeneous_prod {ι : Type} (s : Finset ι) (j : ι → ℕ) (g : ι → T.R) (h : ∀ i ∈ s, T.extendedDegree (j i) (g i)) :
    T.extendedDegree (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isHomogeneous_one3 (T := T))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact isHomogeneous_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exists_homogeneous_poly_of_invariant (m : T.termModel) {j : ℕ} {f : T.R} (hf : f ∈ T.fixedPoints m.Γ) (hfGraded : T.extendedDegree j f) :
    ∃ P : MvPolynomial m.κ AlgNumbers, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ AlgNumbers, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := AlgNumbers) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := homogeneous_sum_components hfGraded (fun i => isHomogeneous_aeval2 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def dehomogenizeEval (m : T.termModel) (i0 : m.κ) : MvPolynomial m.κ AlgNumbers →+* T.F :=
  MvPolynomial.eval₂Hom (algebraicToField T) (fun l => coordRatio m i0 l)

theorem phi_dehomogenizeEval (m : T.termModel) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ AlgNumbers}
    (hP : P.IsHomogeneous j) : T.φ (dehomogenizeEval m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (algebraicToField T) = T.ι.comp (algebraMap AlgNumbers T.R) := RingHom.ext fun q => phi_algebraicToField q
  have hu' : (T.φ ∘ fun l => coordRatio m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, phi_coordRatio, div_eq_inv_mul]
  rw [dehomogenizeEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', eval_homogeneous_scale6 _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]

theorem dehomogenizeEval_mem (m : T.termModel) (i0 : m.κ) (cs : Finset AlgNumbers) (B : Subring T.F) (hc : ∀ q ∈ cs, algebraicToField T q ∈ B)
    (hu : ∀ l, coordRatio m i0 l ∈ B) (P : MvPolynomial m.κ AlgNumbers) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    dehomogenizeEval m i0 P ∈ B := by
  rw [dehomogenizeEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (hc _ (hP s hs)) (prod_mem fun l _ => pow_mem (hu l) _)

theorem aeval_mem_closure3 (m : T.termModel) (cs : Finset AlgNumbers) (P : MvPolynomial m.κ AlgNumbers) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    MvPolynomial.aeval m.z P ∈ Subring.closure (algebraMap AlgNumbers T.R '' cs ∪ Set.range m.z) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (Subring.subset_closure
      (show algebraMap AlgNumbers T.R (P.coeff s) ∈ algebraMap AlgNumbers T.R '' (cs : Set AlgNumbers) ∪ Set.range m.z from Or.inl ⟨_, hP s hs, rfl⟩))
    (prod_mem fun l _ => pow_mem (Subring.subset_closure
      (show m.z l ∈ algebraMap AlgNumbers T.R '' (cs : Set AlgNumbers) ∪ Set.range m.z from Or.inr ⟨l, rfl⟩)) _)

theorem isHomogeneous_jacobian (m : T.termModel) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (hJacNe : m.J I ≠ 0) :
    T.extendedDegree (T.k * (T.n + 1) + 1) (m.J I) := by
  have hPhiNe3 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply hJacNe
    have hj := m.jac I t ht
    rw [AuxiliaryBounds.detPowerForm, h0, mul_zero, mul_zero] at hj
    exact IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm)
  obtain ⟨hFirstCond, f1, g1, hf1, hg1, he1⟩ :=
    (T.mem_const_range_iff _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply hPhiNe3; rw [he1, map_zero, div_zero]
  have hIotaGNeZero : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have hJacEq : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [AuxiliaryBounds.detPowerForm, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hIotaGNeZero]
  apply isHomogeneous_of_mul_cancel hg10 hg1
  rw [hJacEq, show T.k * (T.n + 1) + 1 + hFirstCond = 1 * (T.k * (T.n + 1)) + (1 + hFirstCond) by ring]
  exact isHomogeneous_mul (isHomogeneous_pow (m.hOneLeZ2 (I 0)) _) (isHomogeneous_mul T.hNeZeroUnit.2 hf1)

end MatrixReduction2

theorem exists_chart_algebra_containing : jetCombinationExtension := by
  intro T m n c x S hx hS
  classical
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have hPhiT : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have hEvZNe : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have hJx : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx')
  have hZNe : T.ι (m.z (I 0)) ≠ 0 := iota_ne_zero_of_ev_ne_zero2 hEvZNe
  have hIotaJNe : T.ι (m.J I) ≠ 0 := iota_ne_zero_of_ev_ne_zero2 hJx
  have hJDegree := isHomogeneous_jacobian m I t hPhiT (fun h => hJx (by rw [h, map_zero]))
  have hS' : ∀ f ∈ S, ∃ (j : ℕ) (F G : T.R), F ∈ T.fixedPoints m.Γ ∧ G ∈ T.fixedPoints m.Γ ∧ T.extendedDegree j F ∧ T.extendedDegree j G ∧
      T.ev x G ≠ 0 ∧ T.φ f * T.ι G = T.ι F := by
    intro f hf
    obtain ⟨z, j, F, hF, G, hG, hFirstAtX, hSecondAtX, hGAtX, he, -⟩ := hS f hf
    exact ⟨j, F, G, hF, hG, hFirstAtX, hSecondAtX, hGAtX, he⟩
  choose! idx5 numer4 denom9 hFf hGf hFirstAtX hSecondAtX hGAtX hfe using hS'
  have hHomogRep : ∀ f ∈ S, ∃ P : MvPolynomial m.κ AlgNumbers, P.IsHomogeneous (idx5 f) ∧ MvPolynomial.aeval m.z P = numer4 f :=
    fun f hf => exists_homogeneous_poly_of_invariant m (hFf f hf) (hFirstAtX f hf)
  choose! ValuationLowerBound2 hPFHom hPAux2 using hHomogRep
  have hRepresentation8 : ∀ f ∈ S, ∃ P : MvPolynomial m.κ AlgNumbers, P.IsHomogeneous (idx5 f) ∧ MvPolynomial.aeval m.z P = denom9 f :=
    fun f hf => exists_homogeneous_poly_of_invariant m (hGf f hf) (hSecondAtX f hf)
  choose! liftPoly13 hPGHom hPG using hRepresentation8
  have hr' : ∀ idx27 : Fin T.n × m.κ, ∃ r, r ∈ T.fixedPoints m.Γ ∧ T.extendedDegree (T.k * (T.n + 1) + 1) r ∧
      T.φ (d idx27.1 (coordRatio m (I 0) idx27.2)) * T.ι (m.J I) = T.ι r :=
    fun idx27 => exists_invariant_numerator_derivation m I t d hPhiT hdt x hx' idx27.1 idx27.2
  choose rr hRRMem hRRDegree hRREq using hr'
  have hExistsHomogeneous : ∀ idx27 : Fin T.n × m.κ, ∃ P : MvPolynomial m.κ AlgNumbers, P.IsHomogeneous (T.k * (T.n + 1) + 1) ∧
      MvPolynomial.aeval m.z P = rr idx27 := fun idx27 => exists_homogeneous_poly_of_invariant m (hRRMem idx27) (hRRDegree idx27)
  choose chosenPoly hPRHom hPBound using hExistsHomogeneous
  obtain ⟨polyJ, hPJHom, hPJ⟩ := exists_homogeneous_poly_of_invariant m (m.hJMem5 I) hJDegree
  obtain ⟨⟨c', hcDegree, hCEval⟩, -⟩ := (m.periodPoints2 (fun i => T.ev x (m.z i))).1 ⟨x, rfl⟩
  have hMonomEval : MvPolynomial.aeval m.z (MvPolynomial.monomial c' (1 : AlgNumbers)) = m.generatorMonomial c' := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]; rfl
  have hMonomialHom : (MvPolynomial.monomial c' (1 : AlgNumbers)).IsHomogeneous m.e :=
    MvPolynomial.isHomogeneous_monomial _ (m.mapSub.2 c' hcDegree)
  have hXHomog : (MvPolynomial.X (I 0) : MvPolynomial m.κ AlgNumbers).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hX : MvPolynomial.aeval m.z (MvPolynomial.X (I 0) : MvPolynomial m.κ AlgNumbers) = m.z (I 0) :=
    MvPolynomial.aeval_X _ _
  have hEvalMonomialNe : T.ev x (m.generatorMonomial c') ≠ 0 := by
    unfold AuxiliaryBounds.termModel.generatorMonomial
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (hCEval i hi)
  have hIotaMonomialNe : T.ι (m.generatorMonomial c') ≠ 0 := iota_ne_zero_of_ev_ne_zero2 hEvalMonomialNe
  have hDenNe : ∀ f ∈ S, T.ι (denom9 f) ≠ 0 := fun f hf => iota_ne_zero_of_ev_ne_zero2 (hGAtX f hf)
  let Ps : Finset (MvPolynomial m.κ AlgNumbers) := ((S.image ValuationLowerBound2 ∪ S.image liftPoly13) ∪ Finset.univ.image chosenPoly) ∪
    {polyJ, MvPolynomial.monomial c' 1, MvPolynomial.X (I 0)}
  let cs : Finset AlgNumbers := Ps.biUnion coeffSet6
  have hcs : ∀ P ∈ Ps, ∀ s ∈ P.support, P.coeff s ∈ cs := fun P hP s hs =>
    Finset.mem_biUnion.2 ⟨P, hP, coeff_mem_coeffSet P hs⟩
  have hPFMem : ∀ f ∈ S, ValuationLowerBound2 f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem ValuationLowerBound2 hf)))
  have hPGMem : ∀ f ∈ S, liftPoly13 f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem liftPoly13 hf)))
  have hPRMem : ∀ idx27, chosenPoly idx27 ∈ Ps := fun idx27 =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem chosenPoly (Finset.mem_univ idx27)))
  have hPJMem : polyJ ∈ Ps := Finset.mem_union_right _ (by simp)
  have hMonomialMem : MvPolynomial.monomial c' (1 : AlgNumbers) ∈ Ps := Finset.mem_union_right _ (by simp)
  have hXMemPs : (MvPolynomial.X (I 0) : MvPolynomial m.κ AlgNumbers) ∈ Ps := Finset.mem_union_right _ (by simp)
  let u' : T.R := ∏ f ∈ S, denom9 f
  let u : T.R := m.z (I 0) * m.J I * m.generatorMonomial c' * u'
  let e : ℕ := 1 + (T.k * (T.n + 1) + 1) + m.e + ∑ f ∈ S, idx5 f
  have hMonomialDegree : T.extendedDegree m.e (m.generatorMonomial c') := by rw [← hMonomEval]; exact isHomogeneous_aeval2 m hMonomialHom
  have hdu : T.extendedDegree e u :=
    isHomogeneous_mul (isHomogeneous_mul (isHomogeneous_mul (m.hOneLeZ2 _) hJDegree) hMonomialDegree) (isHomogeneous_prod S idx5 denom9 hSecondAtX)
  have hEvNe : T.ev x u ≠ 0 := by
    simp only [u, u', map_mul, map_prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hEvZNe hJx) hEvalMonomialNe) (Finset.prod_ne_zero_iff.2 fun f hf => hGAtX f hf)
  have hIotaUNe : T.ι u ≠ 0 := iota_ne_zero_of_ev_ne_zero2 hEvNe
  have hIotaUProd : T.ι u = T.ι (m.z (I 0)) * T.ι (m.J I) * T.ι (m.generatorMonomial c') * ∏ f ∈ S, T.ι (denom9 f) := by
    simp only [u, u', map_mul, map_prod]
  let genSet : Set T.Ω := insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap AlgNumbers T.R q)) '' (cs : Set AlgNumbers) ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0)))
  let C : Subring T.Ω := Subring.closure genSet
  let A : Subring T.F := C.comap T.φ
  have hgr : genSet ⊆ T.φ.range := by
    intro y hy
    rcases hy with rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩
    · exact (T.mem_const_range_iff _).2 ⟨e, _, u, by have h := isHomogeneous_pow (m.hOneLeZ2 (I 0)) e; rwa [one_mul] at h, hdu, by rw [map_pow]⟩
    · exact (T.mem_const_range_iff _).2 ⟨0, algebraMap AlgNumbers T.R q, 1, isHomogeneous_algebraMap4 q, isHomogeneous_one3, by rw [map_one, div_one]⟩
    · exact coordRatio_mem_range m (I 0) i
  have hCLeRange : C ≤ T.φ.range := (Subring.closure_le).2 hgr
  have hA : A.map T.φ = C := by rw [Subring.map_comap_eq, inf_eq_left.2 hCLeRange]
  have hMemA3 : ∀ a, a ∈ A ↔ T.φ a ∈ C := fun a => Iff.rfl
  have hCsMemA : ∀ q ∈ cs, algebraicToField T q ∈ A := fun q hq => by
    rw [hMemA3, phi_algebraicToField]; exact Subring.subset_closure (Or.inr (Or.inl ⟨q, hq, rfl⟩))
  have hBasisMemA : ∀ l, coordRatio m (I 0) l ∈ A := fun l => by
    rw [hMemA3, phi_coordRatio]; exact Subring.subset_closure (Or.inr (Or.inr ⟨l, rfl⟩))
  have hfac : ∀ P ∈ Ps, ∀ {j : ℕ} {g : T.R}, P.IsHomogeneous j → MvPolynomial.aeval m.z P = g →
      T.ι g / T.ι (m.z (I 0)) ^ j ∈ C := by
    intro P hP j g hh hg
    rw [← hg, ← phi_dehomogenizeEval m (I 0) hZNe hh]
    exact dehomogenizeEval_mem m (I 0) cs A hCsMemA hBasisMemA P (hcs P hP)
  have hGenMemC : T.ι (m.z (I 0)) ^ e / T.ι u ∈ C := Subring.subset_closure (Set.mem_insert _ _)
  have hZQuotMem : T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1 ∈ C := hfac _ hXMemPs hXHomog hX
  have hJQuotMem : T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := hfac _ hPJMem hPJHom hPJ
  have hMf : T.ι (m.generatorMonomial c') / T.ι (m.z (I 0)) ^ m.e ∈ C := hfac _ hMonomialMem hMonomialHom hMonomEval
  have hFDivMem : ∀ f ∈ S, T.ι (denom9 f) / T.ι (m.z (I 0)) ^ (idx5 f) ∈ C := fun f hf =>
    hfac _ (hPGMem f hf) (hPGHom f hf) (hPG f hf)
  have hGDivMem : ∀ f ∈ S, T.ι (numer4 f) / T.ι (m.z (I 0)) ^ (idx5 f) ∈ C := fun f hf =>
    hfac _ (hPFMem f hf) (hPFHom f hf) (hPAux2 f hf)
  have hRQuotMem : ∀ idx27, T.ι (rr idx27) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := fun idx27 =>
    hfac _ (hPRMem idx27) (hPRHom idx27) (hPBound idx27)

  have hSA : ∀ f ∈ S, f ∈ A := by
    intro f hf
    rw [hMemA3]
    have hPhiF : T.φ f = T.ι (numer4 f) / T.ι (denom9 f) := by rw [eq_div_iff (hDenNe f hf), hfe f hf]
    have hEraseProdMem : ∏ f' ∈ S.erase f, (T.ι (denom9 f') / T.ι (m.z (I 0)) ^ idx5 f') ∈ C :=
      prod_mem fun f' hf' => hFDivMem f' (Finset.mem_of_mem_erase hf')
    have hQ : ∏ f' ∈ S.erase f, T.ι (denom9 f') ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' hf' => hDenNe f' (Finset.mem_of_mem_erase hf')
    have key : T.φ f = (T.ι (numer4 f) / T.ι (m.z (I 0)) ^ idx5 f) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) *
          (T.ι (m.generatorMonomial c') / T.ι (m.z (I 0)) ^ m.e) * ∏ f' ∈ S.erase f, (T.ι (denom9 f') / T.ι (m.z (I 0)) ^ idx5 f')) := by
      rw [hPhiF, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hIotaUProd, ← Finset.mul_prod_erase S _ hf]
      have he_eq : e = 1 + (T.k * (T.n + 1) + 1) + m.e + (idx5 f + ∑ f' ∈ S.erase f, idx5 f') := by
        simp only [e]; rw [Finset.add_sum_erase S idx5 hf]
      rw [he_eq]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (hGDivMem f hf) hGenMemC) (mul_mem (mul_mem (mul_mem hZQuotMem hJQuotMem) hMf) hEraseProdMem)
  have hProdMem : ∏ f ∈ S, (T.ι (denom9 f) / T.ι (m.z (I 0)) ^ idx5 f) ∈ C := prod_mem fun f hf => hFDivMem f hf
  have hProdNe : ∏ f ∈ S, T.ι (denom9 f) ≠ 0 := Finset.prod_ne_zero_iff.2 fun f hf => hDenNe f hf
  have hDMemA : ∀ i l, d i (coordRatio m (I 0) l) ∈ A := by
    intro i l
    rw [hMemA3]
    have hPhiD : T.φ (d i (coordRatio m (I 0) l)) = T.ι (rr (i, l)) / T.ι (m.J I) := by
      rw [eq_div_iff hIotaJNe]; exact hRREq (i, l)
    have key : T.φ (d i (coordRatio m (I 0) l)) =
        (T.ι (rr (i, l)) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.generatorMonomial c') / T.ι (m.z (I 0)) ^ m.e) *
          ∏ f ∈ S, (T.ι (denom9 f) / T.ι (m.z (I 0)) ^ idx5 f)) := by
      rw [hPhiD, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hIotaUProd]
      simp only [e]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (hRQuotMem (i, l)) hGenMemC) (mul_mem (mul_mem hZQuotMem hMf) hProdMem)
  obtain ⟨V, hV⟩ := RingHom.mem_range.1 (hgr (Set.mem_insert _ _))
  have hVMemA : V ∈ A := by rw [hMemA3, hV]; exact hGenMemC
  have hPhiMul2 : T.φ (dehomogenizeEval m (I 0) (MvPolynomial.X (I 0)) * dehomogenizeEval m (I 0) polyJ * dehomogenizeEval m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, dehomogenizeEval m (I 0) (liftPoly13 f)) = T.ι u / T.ι (m.z (I 0)) ^ e := by
    have hPhiProd : ∏ f ∈ S, T.φ (dehomogenizeEval m (I 0) (liftPoly13 f)) = ∏ f ∈ S, (T.ι (denom9 f) / T.ι (m.z (I 0)) ^ idx5 f) :=
      Finset.prod_congr rfl fun f hf => by rw [phi_dehomogenizeEval m (I 0) hZNe (hPGHom f hf), hPG f hf]
    rw [map_mul, map_mul, map_mul, map_prod, hPhiProd, phi_dehomogenizeEval m (I 0) hZNe hXHomog, phi_dehomogenizeEval m (I 0) hZNe hPJHom,
      phi_dehomogenizeEval m (I 0) hZNe hMonomialHom, hX, hPJ, hMonomEval, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hIotaUProd]
    simp only [e]
    field_simp
    ring
  let B : Subring T.F :=
    { carrier := {a | a ∈ A ∧ ∀ i, d i a ∈ A}
      zero_mem' := ⟨A.zero_mem, fun i => by rw [map_zero]; exact A.zero_mem⟩
      one_mem' := ⟨A.one_mem, fun i => by rw [Derivation.map_one_eq_zero]; exact A.zero_mem⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨hA7, haAux6⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.add_mem hA7 hb1, fun i => by rw [map_add]; exact A.add_mem (haAux6 i) (hb2 i)⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨hA7, haAux6⟩ := ha
        exact ⟨A.neg_mem hA7, fun i => by rw [map_neg]; exact A.neg_mem (haAux6 i)⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨hA7, haAux6⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.mul_mem hA7 hb1, fun i => by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          exact A.add_mem (A.mul_mem hA7 (hb2 i)) (A.mul_mem hb1 (haAux6 i))⟩ }
  have hMemB : ∀ a, a ∈ B ↔ a ∈ A ∧ ∀ i, d i a ∈ A := fun a => Iff.rfl
  have hCsMemB : ∀ q ∈ cs, algebraicToField T q ∈ B := fun q hq =>
    (hMemB _).2 ⟨hCsMemA q hq, fun i => by rw [derivation_algebraic_eq_zero3]; exact A.zero_mem⟩
  have huB : ∀ l, coordRatio m (I 0) l ∈ B := fun l => (hMemB _).2 ⟨hBasisMemA l, fun i => hDMemA i l⟩
  have hPsMemB : ∀ P ∈ Ps, dehomogenizeEval m (I 0) P ∈ B := fun P hP => dehomogenizeEval_mem m (I 0) cs B hCsMemB huB P (hcs P hP)
  have hProdMemB : dehomogenizeEval m (I 0) (MvPolynomial.X (I 0)) * dehomogenizeEval m (I 0) polyJ * dehomogenizeEval m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, dehomogenizeEval m (I 0) (liftPoly13 f) ∈ B :=
    mul_mem (mul_mem (mul_mem (hPsMemB _ hXMemPs) (hPsMemB _ hPJMem)) (hPsMemB _ hMonomialMem)) (prod_mem fun f hf => hPsMemB _ (hPGMem f hf))
  have hVU : V * (dehomogenizeEval m (I 0) (MvPolynomial.X (I 0)) * dehomogenizeEval m (I 0) polyJ * dehomogenizeEval m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, dehomogenizeEval m (I 0) (liftPoly13 f)) = 1 := T.φ.injective (by
    rw [map_mul, hV, hPhiMul2, map_one]
    field_simp)
  have hVMemB : V ∈ B := by
    refine (hMemB _).2 ⟨hVMemA, fun i => ?_⟩
    have h := congrArg (d i) hVU
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
    have h2 : d i V = -(V * V) * d i (dehomogenizeEval m (I 0) (MvPolynomial.X (I 0)) * dehomogenizeEval m (I 0) polyJ *
        dehomogenizeEval m (I 0) (MvPolynomial.monomial c' 1) * ∏ f ∈ S, dehomogenizeEval m (I 0) (liftPoly13 f)) := by
      linear_combination V * h - (d i V) * hVU
    rw [h2]
    exact A.mul_mem (A.neg_mem (A.mul_mem hVMemA hVMemA)) (((hMemB _).1 hProdMemB).2 i)
  have hgB : genSet ⊆ (B.map T.φ : Set T.Ω) := by
    intro y hy
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨l, rfl⟩
    · exact Subring.mem_map.2 ⟨V, hVMemB, hV⟩
    · exact Subring.mem_map.2 ⟨algebraicToField T q, hCsMemB q hq, phi_algebraicToField q⟩
    · exact Subring.mem_map.2 ⟨coordRatio m (I 0) l, huB l, phi_coordRatio m (I 0) l⟩
  have hAB : ∀ a ∈ A, a ∈ B := by
    intro a ha
    have h1 : T.φ a ∈ B.map T.φ := (Subring.closure_le.2 hgB) ((hMemA3 a).1 ha)
    obtain ⟨b, hb, hba⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective hba]
  refine ⟨⟨⟨I, rfl, t, d, ht⟩, e, u, cs, A, ⟨hdu, c', hcDegree, u', rfl, ?_⟩, hA,
    fun i a ha => ((hMemB a).1 (hAB a ha)).2 i⟩, rfl, hEvNe, hSA⟩
  intro y hy
  rcases hy with rfl | rfl
  · show ∏ f ∈ S, denom9 f ∈ Subring.closure _
    exact prod_mem fun f hf => by rw [← hPG f hf]; exact aeval_mem_closure3 m cs (liftPoly13 f) (hcs _ (hPGMem f hf))
  · rw [← hPJ]; exact aeval_mem_closure3 m cs polyJ (hcs _ hPJMem)

end PureShimura2.matrixSubring2
