/- Reading edition
Repeats the homogeneity and value-subring toolkit, then shows chart algebras are finitely
generated, evaluate at nonvanishing points, and that every complex homomorphism comes from
a point after an automorphism of ℂ.
-/

import Mathlib
import P.PureShimura.D.DifferentialChartsAndFrameLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2

open MatrixGroup (AuxiliaryBounds AlgNumbers harm)

section ModularAction2
variable {T : AuxiliaryBounds}

theorem isHomogeneous_iff {j : ℕ} {f : T.R} : T.extendedDegree j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem isHomogeneous_zero3 (j : ℕ) : T.extendedDegree j 0 := isHomogeneous_iff.2 fun s x => by simp

theorem isHomogeneous_one2 : T.extendedDegree 0 1 := isHomogeneous_iff.2 fun s x => by simp

theorem isHomogeneous_algebraMap (q : AlgNumbers) : T.extendedDegree 0 (algebraMap AlgNumbers T.R q) := isHomogeneous_iff.2 fun s x => by simp

theorem isHomogeneous_mul2 {i j : ℕ} {f g : T.R} (hf : T.extendedDegree i f) (hg : T.extendedDegree j g) : T.extendedDegree (i + j) (f * g) :=
  isHomogeneous_iff.2 fun s x => by rw [map_mul, map_mul, isHomogeneous_iff.1 hf s x, isHomogeneous_iff.1 hg s x, pow_add]; ring

theorem isHomogeneous_add4 {j : ℕ} {f g : T.R} (hf : T.extendedDegree j f) (hg : T.extendedDegree j g) : T.extendedDegree j (f + g) :=
  isHomogeneous_iff.2 fun s x => by rw [map_add, map_add, isHomogeneous_iff.1 hf s x, isHomogeneous_iff.1 hg s x]; ring

theorem isHomogeneous_neg2 {j : ℕ} {f : T.R} (hf : T.extendedDegree j f) : T.extendedDegree j (-f) :=
  isHomogeneous_iff.2 fun s x => by rw [map_neg, map_neg, isHomogeneous_iff.1 hf s x]; ring

theorem isHomogeneous_pow3 {j : ℕ} {f : T.R} (hf : T.extendedDegree j f) (n : ℕ) : T.extendedDegree (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (isHomogeneous_one2 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact isHomogeneous_mul2 ih hf

theorem eq_zero_of_ev_eq_zero2 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgNumbers id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgNumbers).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem coeffs_of_scaling_identity (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem homogeneous_sum_components2 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.extendedDegree j f) (hg : ∀ i, T.extendedDegree i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply coeffs_of_scaling_identity N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := isHomogeneous_iff.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [isHomogeneous_iff.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => eq_zero_of_ev_eq_zero2 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply eq_zero_of_ev_eq_zero2; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply eq_zero_of_ev_eq_zero2; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem isHomogeneous_of_mul_cancel2 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.extendedDegree j g) (hProdDeg2 : T.extendedDegree (l + j) (a * g)) : T.extendedDegree l a := by
  obtain ⟨N, c, hc, ha⟩ := T.inducedMap a
  have hZero23 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi hIL
    have hm : c i * g = 0 := by
      apply eq_zero_of_ev_eq_zero2; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (coeffs_of_scaling_identity N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg hIL, zero_mul]
        · intro s hs
          have e1 := isHomogeneous_iff.1 hProdDeg2 (Units.mk0 s hs) x
          have e2 := isHomogeneous_iff.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have hEvalSmul : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [isHomogeneous_iff.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := hEvalSmul
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi hIL => hZero23 i hi hIL)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => hZero23 i hi (fun h => hl (h ▸ hi)))]
    exact isHomogeneous_zero3 l

theorem invariant_mul3 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.fixedPoints A) (hg : g ∈ T.fixedPoints A) : f * g ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem invariant_add {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.fixedPoints A) (hg : g ∈ T.fixedPoints A) : f + g ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem invariant_neg {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.fixedPoints A) : -f ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem invariant_one2 {A : Subgroup T.G} : (1 : T.R) ∈ T.fixedPoints A := fun γ _ => map_one _
theorem invariant_zero {A : Subgroup T.G} : (0 : T.R) ∈ T.fixedPoints A := fun γ _ => map_zero _
theorem invariant_pow2 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.fixedPoints A) (n : ℕ) : f ^ n ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem mem_invariant_bot2 (f : T.R) : f ∈ T.fixedPoints ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem val_unique2 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem val_add22 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, hDegF2, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hDegNum, hHomDen, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, invariant_add (invariant_mul3 hf hg') (invariant_mul3 hf' hg), g * g', invariant_mul3 hg hg',
    isHomogeneous_add4 (isHomogeneous_mul2 hDegF2 hHomDen) (by rw [add_comm]; exact isHomogeneous_mul2 hDegNum third_joint_of_generation_and_bounds), isHomogeneous_mul2 third_joint_of_generation_and_bounds hHomDen,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem val_mul54 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, hDegF2, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hDegNum, hHomDen, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', invariant_mul3 hf hf', g * g', invariant_mul3 hg hg', isHomogeneous_mul2 hDegF2 hDegNum, isHomogeneous_mul2 third_joint_of_generation_and_bounds hHomDen,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem val_neg6 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, hDegF2, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  refine ⟨j, -f, invariant_neg hf, g, hg, isHomogeneous_neg2 hDegF2, third_joint_of_generation_and_bounds, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem val_zero15 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, invariant_zero, 1, invariant_one2, isHomogeneous_zero3 0, isHomogeneous_one2, by simp, by simp, by simp⟩

theorem val_one7 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, invariant_one2, 1, invariant_one2, isHomogeneous_one2, isHomogeneous_one2, by simp, by simp, by simp⟩

theorem val_inv25 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, hDegF2, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have hIotaFNeZero : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply hIotaFNeZero; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, third_joint_of_generation_and_bounds, hDegF2, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end ModularAction2

def regularAtSubring (T : AuxiliaryBounds) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_mul54 h h'⟩
  one_mem' := ⟨1, val_one7⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_add22 h h'⟩
  zero_mem' := ⟨0, val_zero15⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, val_neg6 h⟩

theorem mem_regularAtSubring {T : AuxiliaryBounds} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ regularAtSubring T A x ↔ ∃ c, Val A x a c := Iff.rfl

def evalAtHom (T : AuxiliaryBounds) (A : Subgroup T.G) (x : T.X) : regularAtSubring T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := val_unique2 (Classical.choose_spec (regularAtSubring T A x).one_mem) val_one7
  map_mul' a b := val_unique2 (Classical.choose_spec (a * b).2) (val_mul54 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := val_unique2 (Classical.choose_spec (regularAtSubring T A x).zero_mem) val_zero15
  map_add' a b := val_unique2 (Classical.choose_spec (a + b).2) (val_add22 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem val_evalAtHom {T : AuxiliaryBounds} {A : Subgroup T.G} {x : T.X} (a : regularAtSubring T A x) : Val A x a.1 (evalAtHom T A x a) :=
  Classical.choose_spec a.2

theorem exists_local_eval_subring2 (T : AuxiliaryBounds) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨regularAtSubring T A x, evalAtHom T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, val_unique2 (val_evalAtHom ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact val_evalAtHom ⟨a, ha⟩
  · intro a ha; exact ⟨_, val_inv25 (val_evalAtHom a) ha⟩

def rangePreimage {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem phi_rangePreimage {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (rangePreimage T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def liftThroughPhi {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := rangePreimage T Ψ h
  map_one' := T.φ.injective (by rw [phi_rangePreimage, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [phi_rangePreimage, map_mul, map_mul, phi_rangePreimage, phi_rangePreimage])
  map_zero' := T.φ.injective (by rw [phi_rangePreimage, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [phi_rangePreimage, map_add, map_add, phi_rangePreimage, phi_rangePreimage])

theorem phi_liftThroughPhi {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (liftThroughPhi T Ψ h s) = Ψ s := phi_rangePreimage T Ψ h s

section InvariantFractions
variable {T : AuxiliaryBounds}

def fractionAction (T : AuxiliaryBounds) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem fractionAction_iota (g : T.G) (r : T.R) : fractionAction T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem rho_rho_inv2 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem fractionAction_inv_cancel (g : T.G) (y : T.Ω) : fractionAction T g (fractionAction T g⁻¹ y) = y := by
  have : ((fractionAction T g).toRingHom.comp (fractionAction T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [fractionAction_iota, fractionAction_iota, rho_rho_inv2]
  exact congrArg (fun ψ => ψ y) this

theorem ev_rho_eq_ev_inv_smul2 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.ev_smul_action g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem isHomogeneous_rho {j : ℕ} {f : T.R} (g : T.G) (hf : T.extendedDegree j f) : T.extendedDegree j (T.ρ g f) :=
  isHomogeneous_iff.2 fun s x => by rw [ev_rho_eq_ev_inv_smul2, ev_rho_eq_ev_inv_smul2, T.stabilizer_proj_eq_of_cond_indep, isHomogeneous_iff.1 hf]

theorem fractionAction_phi_mem_range (g : T.G) (a : T.F) : fractionAction T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.mem_const_range_iff (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.mem_const_range_iff _).2 ⟨j, T.ρ g f, T.ρ g h, isHomogeneous_rho g hf, isHomogeneous_rho g hh, ?_⟩
  rw [ha, map_div₀, fractionAction_iota, fractionAction_iota]

def fieldAction (T : AuxiliaryBounds) (g : T.G) : T.F →+* T.F :=
  liftThroughPhi T ((fractionAction T g).toRingHom.comp T.φ) (fun a => fractionAction_phi_mem_range g a)

theorem phi_fieldAction (g : T.G) (a : T.F) : T.φ (fieldAction T g a) = fractionAction T g (T.φ a) :=
  phi_liftThroughPhi T _ _ a

theorem exists_pullback_hom_val (T : AuxiliaryBounds) : ∀ g : T.G, ∃ π, encodedChartWitness g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨fieldAction T g⁻¹, fun a => phi_fieldAction g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, hDegF2, hDegH, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, mem_invariant_bot2 _, T.ρ g h, mem_invariant_bot2 _, isHomogeneous_rho g hDegF2, isHomogeneous_rho g hDegH,
      by rwa [T.ev_smul_action], ?_, by rw [T.ev_smul_action, T.ev_smul_action]; exact hc⟩
    rw [phi_fieldAction] at ha
    have := congrArg (fractionAction T g) ha
    rwa [map_mul, fractionAction_inv_cancel, fractionAction_iota, fractionAction_iota] at this
  · rintro ⟨j, f, -, h, -, hDegF2, hDegH, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, mem_invariant_bot2 _, T.ρ g⁻¹ h, mem_invariant_bot2 _, isHomogeneous_rho g⁻¹ hDegF2, isHomogeneous_rho g⁻¹ hDegH,
      by rwa [ev_rho_eq_ev_inv_smul2, inv_inv], ?_, by rw [ev_rho_eq_ev_inv_smul2, ev_rho_eq_ev_inv_smul2, inv_inv]; exact hc⟩
    rw [phi_fieldAction, ← fractionAction_iota, ← fractionAction_iota, ← map_mul, ha]

theorem iota_ne_zero_of_ev_ne_zero3 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem coordRatio_mem_range2 (m : T.termModel) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.mem_const_range_iff _).2 ⟨1, m.z l, m.z i0, m.hOneLeZ2 l, m.hOneLeZ2 i0, rfl⟩

def coordRatio2 (m : T.termModel) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (coordRatio_mem_range2 m i0 l))

theorem phi_coordRatio2 (m : T.termModel) (i0 l : m.κ) : T.φ (coordRatio2 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (coordRatio_mem_range2 m i0 l))

theorem derivation_sum_apply9 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem derivation_eq_basis_sum (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [derivation_sum_apply9]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem derivation_eq_dual_sum {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, derivation_eq_basis_sum (d i) (t b)]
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
        rw [derivation_eq_basis_sum D (t j), derivation_eq_basis_sum (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (derivation_eq_basis_sum D a).symm

theorem exists_chart_defined_at (m : T.termModel) (x : T.X) : ∃ c : complementDigitSum m T.n, c.Support2 x := by
  obtain ⟨I, hI, -⟩ := m.theta_tangent_eq_zero_of_proportional x
  let t : Fin T.n → T.F := fun b => coordRatio2 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => phi_coordRatio2 m (I 0) (I b.succ))
    rw [AuxiliaryBounds.detPowerForm, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨phi_coordRatio2 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [derivation_sum_apply9]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem derivation_algebraic_eq_zero5 {K : Type} [Field K] (ψ : AlgNumbers →+* K) (D : Derivation ℤ K K) (q : AlgNumbers) : D (ψ q) = 0 := by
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

theorem rho_coord_of_mem_level (m : T.termModel) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem fieldAction_coordRatio_of_mem (m : T.termModel) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : fieldAction T γ (coordRatio2 m i0 l) = coordRatio2 m i0 l :=
  T.φ.injective (by rw [phi_fieldAction, phi_coordRatio2, map_div₀, fractionAction_iota, fractionAction_iota, rho_coord_of_mem_level m hγ, rho_coord_of_mem_level m hγ])

theorem fieldAction_inv_cancel (γ : T.G) (a : T.F) : fieldAction T γ (fieldAction T γ⁻¹ a) = a :=
  T.φ.injective (by rw [phi_fieldAction, phi_fieldAction, fractionAction_inv_cancel])

theorem fieldAction_derivation_invariant (m : T.termModel) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : fieldAction T γ⁻¹ a = a) : fieldAction T γ (d i a) = d i a := by
  have hInvFixesT : ∀ b, fieldAction T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [phi_fieldAction, ht, map_div₀, fractionAction_iota, fractionAction_iota, rho_coord_of_mem_level m (inv_mem hγ), rho_coord_of_mem_level m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => fieldAction T γ (d i (fieldAction T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show fieldAction T γ (d i (fieldAction T γ⁻¹ (a * b))) = a • fieldAction T γ (d i (fieldAction T γ⁻¹ b)) + b • fieldAction T γ (d i (fieldAction T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, fieldAction_inv_cancel, fieldAction_inv_cancel,
        smul_eq_mul, smul_eq_mul])
  have hDerivT : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show fieldAction T γ (d i (fieldAction T γ⁻¹ (t b))) = _
    rw [hInvFixesT, hdt]
    split_ifs <;> simp
  have h := derivation_eq_dual_sum rfl t d hdt D' a
  simp only [hDerivT, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = fieldAction T γ (d i a) := by show fieldAction T γ (d i (fieldAction T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem exists_invariant_numerator_derivation2 (m : T.termModel) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.fixedPoints m.Γ ∧ T.extendedDegree (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (coordRatio2 m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := coordRatio2 m (I 0) l with hu
  have hIndexJ : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have hChainRule : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => derivation_eq_dual_sum rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have hPhiUpdate : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact phi_coordRatio2 m (I 0) l
    · rw [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (Fin.succ_injective _ h))]; exact ht b
  have hM' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)) = (Matrix.of fun a b => T.d a (t b)) * Matrix.updateCol 1 i (fun j => d j u) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, hChainRule a]; simp only [Matrix.updateCol_self, Matrix.of_apply]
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
    rw [← fractionAction_iota, hr0, map_mul, fractionAction_iota, m.hJMem5 I γ hγ, ← phi_fieldAction,
      fieldAction_derivation_invariant m I t d ht hdt hγ i u (fieldAction_coordRatio_of_mem m (inv_mem hγ) (I 0) l)]
  have hPhiDetNeZero : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply hIndexJ
    have hj := m.jac I t ht
    rw [AuxiliaryBounds.detPowerForm, h0, mul_zero, mul_zero] at hj
    rw [IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero]
  obtain ⟨commonDegree2, f1, g1, hf1, hg1, he1⟩ :=
    (T.mem_const_range_iff _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply hPhiDetNeZero; rw [he1, map_zero, div_zero]
  have hIotaGNeZero : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have hJacobianMulG : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [AuxiliaryBounds.detPowerForm, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hIotaGNeZero]
  have hJacobianDegree : T.extendedDegree (T.k * (T.n + 1) + 1) (m.J I) := by
    apply isHomogeneous_of_mul_cancel2 hg10 hg1
    rw [hJacobianMulG, show T.k * (T.n + 1) + 1 + commonDegree2 = 1 * (T.k * (T.n + 1)) + (1 + commonDegree2) by ring]
    exact isHomogeneous_mul2 (isHomogeneous_pow3 (m.hOneLeZ2 (I 0)) _) (isHomogeneous_mul2 T.hNeZeroUnit.2 hf1)
  have hExtendedDegree : T.extendedDegree (T.k * (T.n + 1) + 1) integralPreimage := by
    obtain ⟨commonDegree, f2, g2, hf2, hg2, hDerivFraction⟩ := (T.mem_const_range_iff _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases hGZero7 : g2 = 0
    · have h0 : integralPreimage = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, hDerivFraction, hGZero7, map_zero, div_zero, mul_zero]
      rw [h0]; exact isHomogeneous_zero3 _
    · apply isHomogeneous_of_mul_cancel2 hGZero7 hg2
      have h1 : integralPreimage * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, hDerivFraction, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hGZero7)]
      rw [h1]; exact isHomogeneous_mul2 hJacobianDegree hf2
  exact ⟨integralPreimage, hInvariantMem, hExtendedDegree, by rw [hr0, mul_comm]⟩

theorem eval_homogeneous_scale5 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hSumExponents : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hSumExponents]
  ring

theorem ev_aeval_coords2 (m : T.termModel) (x : T.X) (Q : MvPolynomial m.κ AlgNumbers) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem isHomogeneous_aeval3 (m : T.termModel) {Q : MvPolynomial m.κ AlgNumbers} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.extendedDegree i (MvPolynomial.aeval m.z Q) := isHomogeneous_iff.2 fun s x => by
  rw [ev_aeval_coords2, ev_aeval_coords2]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [isHomogeneous_iff.1 (m.hOneLeZ2 l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval_homogeneous_scale5 _ _ _ hQ]

def algebraicToField2 (T : AuxiliaryBounds) : AlgNumbers →+* T.F :=
  liftThroughPhi T (T.ι.comp (algebraMap AlgNumbers T.R)) (fun q => (T.mem_const_range_iff _).2 ⟨0, algebraMap AlgNumbers T.R q, 1, isHomogeneous_algebraMap q, isHomogeneous_one2,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem phi_algebraicToField2 (q : AlgNumbers) : T.φ (algebraicToField2 T q) = T.ι (algebraMap AlgNumbers T.R q) := phi_liftThroughPhi T _ _ q


end InvariantFractions

section PolynomialEvaluation
variable {T : AuxiliaryBounds}

theorem exists_power_in_span_of_units (m : T.termModel) (u : T.X → T.R) (hu : ∀ x, u x ∈ T.fixedPoints m.Γ ∧ T.ev x (u x) ≠ 0) :
    ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.fixedPoints m.Γ) ∧
      m.generatorMonomial c ^ k = ∑ j, b j * u (x j) := by
  classical
  have hrep : ∀ x, ∃ P : MvPolynomial m.κ AlgNumbers, MvPolynomial.aeval m.z P = u x := fun x => by
    have h1 : u x ∈ (MvPolynomial.aeval (R := AlgNumbers) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full _).1 (hu x).1
    exact (AlgHom.mem_range _).1 h1
  choose TenVarPoly hPx using hrep
  have hMonomialMem : ∀ c ∈ m.χ, MvPolynomial.monomial c (1 : AlgNumbers) ∈
      (RingHom.ker (MvPolynomial.aeval (R := AlgNumbers) m.z) ⊔ Ideal.span (Set.range TenVarPoly)).radical := by
    intro c hc
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine MvPolynomial.mem_vanishingIdeal_iff.2 fun w hw => ?_
    rw [MvPolynomial.mem_zeroLocus_iff] at hw
    by_contra hNonzero
    have hsupp : ∀ i ∈ c.support, w i ≠ 0 := by
      intro i hi h0; apply hNonzero
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
      exact Finset.prod_eq_zero hi (by rw [h0, zero_pow (Finsupp.mem_support_iff.1 hi)])
    obtain ⟨x', hx'⟩ := (m.periodPoints2 w).2 ⟨⟨c, hc, hsupp⟩, fun P hP => hw P (Ideal.mem_sup_left (RingHom.mem_ker.2 hP))⟩
    have h0 := hw (TenVarPoly x') (Ideal.mem_sup_right (Ideal.subset_span ⟨x', rfl⟩))
    apply (hu x').2
    rw [← hPx x', ev_aeval_coords2, ← hx']
    exact h0
  have hc : ∀ c ∈ m.χ, ∃ (k : ℕ) (T' : Finset (MvPolynomial m.κ AlgNumbers)), (T' : Set _) ⊆ Set.range TenVarPoly ∧
      ∃ p ∈ RingHom.ker (MvPolynomial.aeval (R := AlgNumbers) m.z), ∃ q ∈ Submodule.span (MvPolynomial m.κ AlgNumbers) (T' : Set _),
        p + q = (MvPolynomial.monomial c (1 : AlgNumbers)) ^ k := by
    intro c hc
    obtain ⟨k, hk⟩ := hMonomialMem c hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hk
    obtain ⟨T', hT', hQMemSpan⟩ := Submodule.mem_span_finite_of_mem_span hq
    exact ⟨k, T', hT', p, hp, q, hQMemSpan, hpq⟩
  choose! hcAux7 InputCodeIndex hCountBound pc hpc qc hqc hRoots5 using hc
  let spanGenerators : Finset (MvPolynomial m.κ AlgNumbers) := m.χ.biUnion InputCodeIndex
  have hPreimageExists : ∀ t : spanGenerators, ∃ x, TenVarPoly x = t.1 := by
    intro t
    obtain ⟨c, hc, htc⟩ := Finset.mem_biUnion.1 t.2
    exact hCountBound c hc htc
  choose guardedPhi hxt using hPreimageExists
  refine ⟨spanGenerators.card, fun j => guardedPhi (spanGenerators.equivFin.symm j), fun c hc => ?_⟩
  have hq' : qc c ∈ Submodule.span (MvPolynomial m.κ AlgNumbers) (spanGenerators : Set _) :=
    Submodule.span_mono (fun t ht => Finset.mem_biUnion.2 ⟨c, hc, ht⟩) (hqc c hc)
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hq'
  refine ⟨hcAux7 c, fun j => MvPolynomial.aeval m.z (f (spanGenerators.equivFin.symm j).1), fun j => ?_, ?_⟩
  · exact (m.full _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ _)
  · have h1 := congrArg (MvPolynomial.aeval (R := AlgNumbers) m.z) (hRoots5 c hc)
    rw [map_add, RingHom.mem_ker.1 (hpc c hc), zero_add, ← hf, map_pow, MvPolynomial.aeval_monomial, map_one,
      one_mul, map_sum] at h1
    unfold AuxiliaryBounds.termModel.generatorMonomial
    rw [← h1, ← Finset.sum_coe_sort spanGenerators, ← (spanGenerators.equivFin.symm).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, map_mul]
    refine congrArg₂ (· * ·) rfl ?_
    show MvPolynomial.aeval m.z (spanGenerators.equivFin.symm j).1 = u (guardedPhi (spanGenerators.equivFin.symm j))
    rw [← hPx, hxt]

theorem chartUnit_invariant2 (m : T.termModel) {n : ℕ} (a : SubringExtensionData m n) : a.u ∈ T.fixedPoints m.Γ := by
  obtain ⟨-, c, -, u', hu, hsub⟩ := a.hu
  have hClosureLe3 : Subring.closure (algebraMap AlgNumbers T.R '' (a.cs : Set AlgNumbers) ∪ Set.range m.z) ≤
      (Algebra.adjoin AlgNumbers (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hu' : u' ∈ Algebra.adjoin AlgNumbers (Set.range m.z) := hClosureLe3 (hsub (Set.mem_insert _ _))
  have hIndexJ : m.J a.I ∈ Algebra.adjoin AlgNumbers (Set.range m.z) := hClosureLe3 (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hz : ∀ i, m.z i ∈ Algebra.adjoin AlgNumbers (Set.range m.z) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hMemAdjoin6 : m.generatorMonomial c ∈ Algebra.adjoin AlgNumbers (Set.range m.z) := by
    unfold AuxiliaryBounds.termModel.generatorMonomial; rw [Finsupp.prod]
    exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i) _
  rw [hu]
  exact (m.full _).2 (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hz _) hIndexJ) hMemAdjoin6) hu')

theorem chartAlgebra_le_regularAt (m : T.termModel) {n : ℕ} (a : SubringExtensionData m n) (x : T.X) (hx : T.ev x a.u ≠ 0)
    (hEvalNe22 : T.ev x (m.z (a.I 0)) ≠ 0) : a.A ≤ regularAtSubring T m.Γ x := by
  have hDataZ := iota_ne_zero_of_ev_ne_zero3 hEvalNe22
  have hfz : ∀ i, m.z i ∈ T.fixedPoints m.Γ := fun i γ hγ => rho_coord_of_mem_level m hγ i
  have hDegPow : T.extendedDegree a.e (m.z (a.I 0) ^ a.e) := by have h := isHomogeneous_pow3 (m.hOneLeZ2 (a.I 0)) a.e; rwa [one_mul] at h
  have hSubset34 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap AlgNumbers T.R q)) '' (a.cs : Set AlgNumbers) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆ ((regularAtSubring T m.Γ x).map T.φ : Set T.Ω) := by
    rintro y (rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨V, hV⟩ := RingHom.mem_range.1 ((T.mem_const_range_iff (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u)).2
        ⟨a.e, _, a.u, hDegPow, a.hu.1, by rw [map_pow]⟩)
      refine Subring.mem_map.2 ⟨V, ⟨T.ev x (m.z (a.I 0) ^ a.e) / T.ev x a.u, a.e, m.z (a.I 0) ^ a.e,
        invariant_pow2 (hfz _) _, a.u, chartUnit_invariant2 m a, hDegPow, a.hu.1, hx, ?_, div_mul_cancel₀ _ hx⟩, hV⟩
      rw [hV, div_mul_cancel₀ _ (iota_ne_zero_of_ev_ne_zero3 hx), map_pow]
    · exact Subring.mem_map.2 ⟨algebraicToField2 T q, ⟨T.ev x (algebraMap AlgNumbers T.R q), 0, algebraMap AlgNumbers T.R q,
        fun γ _ => AlgEquiv.commutes _ _, 1, invariant_one2, isHomogeneous_algebraMap q, isHomogeneous_one2, by simp,
        by rw [phi_algebraicToField2, map_one, mul_one], by rw [map_one, mul_one]⟩, phi_algebraicToField2 q⟩
    · exact Subring.mem_map.2 ⟨coordRatio2 m (a.I 0) i, ⟨T.ev x (m.z i) / T.ev x (m.z (a.I 0)), 1, m.z i, hfz i,
        m.z (a.I 0), hfz _, m.hOneLeZ2 i, m.hOneLeZ2 _, hEvalNe22, by rw [phi_coordRatio2, div_mul_cancel₀ _ hDataZ], div_mul_cancel₀ _ hEvalNe22⟩,
        phi_coordRatio2 m (a.I 0) i⟩
  intro f hf
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, hf, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 hSubset34) h1)
  rwa [← T.φ.injective hbf]

theorem exists_eval_of_unit_ne_zero (m : T.termModel) {n : ℕ} (a : SubringExtensionData m n) (x : T.X) (hx : T.ev x a.u ≠ 0) : ∃ ε, a.FieldInequalityAt x ε := by
  have hEvalNe22 : T.ev x (m.z (a.I 0)) ≠ 0 := by
    obtain ⟨-, c, -, u', hu, -⟩ := a.hu
    rw [hu, map_mul, map_mul, map_mul] at hx
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have hClosureSub3 := chartAlgebra_le_regularAt m a x hx hEvalNe22
  exact ⟨(evalAtHom T m.Γ x).comp (Subring.inclusion hClosureSub3), hx, fun f => val_evalAtHom (Subring.inclusion hClosureSub3 f)⟩

theorem chartAlgebra_finiteType (m : T.termModel) {n : ℕ} (a : SubringExtensionData m n) : Algebra.FiniteType ℤ a.A := by
  classical
  have hfin : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap AlgNumbers T.R q)) '' (a.cs : Set AlgNumbers) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))).Finite :=
    ((a.cs.finite_toSet.image _).union (Set.finite_range _)).insert _
  have hgr : ∀ y : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap AlgNumbers T.R q)) '' (a.cs : Set AlgNumbers) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0))) : Set T.Ω), ∃ b : a.A, T.φ b = y.1 := fun y => by
    have h1 : y.1 ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure y.2
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    exact ⟨⟨b, hb⟩, hby⟩
  choose g hg using hgr
  haveI := hfin.to_subtype
  refine ⟨⟨(Set.finite_range g).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  refine eq_top_iff.2 fun f _ => ?_
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, f.2, rfl⟩
  rw [a.hA] at h1
  have h2 := (Subring.closure_le (t := (Algebra.adjoin ℤ (Set.range g)).toSubring.map (T.φ.comp a.A.subtype))).2
    (fun y hy => Subring.mem_map.2 ⟨g ⟨y, hy⟩, Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩, hg ⟨y, hy⟩⟩) h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 h2
  have hBEqF : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← hBEqF]
  exact hb

theorem exists_lift_hom_of_integral {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (ε : R →+* ℂ) : ∃ η : S →+* ℂ, ∀ r, η (algebraMap R S r) = ε r := by
  haveI : (RingHom.ker ε).IsPrime := RingHom.ker_isPrime ε
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (RingHom.ker ε) ⊥ (by
    intro r hr
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hr
    rw [hinj (hr.trans (map_zero _).symm)]
    exact Ideal.zero_mem _)
  have hComapEqKer : Q.comap (algebraMap R S) = RingHom.ker ε := hQP
  let quotientMap : R ⧸ Q.comap (algebraMap R S) →+* ℂ :=
    Ideal.Quotient.lift _ ε (fun r hr => by rw [hComapEqKer] at hr; exact hr)
  have hQuotientMapInjective : Function.Injective quotientMap :=
    RingHom.lift_injective_of_ker_le_ideal _ _ (by rw [hComapEqKer])
  letI : Algebra (R ⧸ Q.comap (algebraMap R S)) ℂ := quotientMap.toAlgebra
  haveI : (Q.comap (algebraMap R S)).IsPrime := Ideal.comap_isPrime _ _
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hQuotientMapInjective
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.quotientMap_injective
  let g := IsAlgClosed.lift (R := R ⧸ Q.comap (algebraMap R S)) (S := S ⧸ Q) (M := ℂ)
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  rw [RingHom.comp_apply, h1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g.commutes]
  rfl

theorem exists_complex_auto_fixing_algebraic (τ : AlgNumbers →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ q : AlgNumbers, σ (τ q) = q := by
  have hmem : ∀ q : AlgNumbers, τ q ∈ AlgNumbers := fun q => by
    have h1 : IsAlgebraic ℚ (q : ℂ) := (mem_algebraicClosure_iff.1 q.2)
    have h2 : IsAlgebraic ℚ q := (Algebra.IsAlgebraic.isAlgebraic q)
    exact mem_algebraicClosure_iff.2 (h2.algHom τ.toRatAlgHom)
  let tauRestrict : AlgNumbers →+* AlgNumbers :=
    { toFun := fun q => ⟨τ q, hmem q⟩, map_one' := Subtype.ext (map_one τ), map_mul' := fun a b => Subtype.ext (map_mul τ a b),
      map_zero' := Subtype.ext (map_zero τ), map_add' := fun a b => Subtype.ext (map_add τ a b) }
  let f : AlgNumbers →ₐ[ℚ] AlgNumbers := tauRestrict.toRatAlgHom
  have hf : ∀ q, ((f q : AlgNumbers) : ℂ) = τ q := fun q => rfl
  let τ' : AlgNumbers ≃ₐ[ℚ] AlgNumbers := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis AlgNumbers ℂ
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis (K := ℂ) _ hs
  let adjoinEquiv : Algebra.adjoin AlgNumbers (Set.range ((↑) : s → ℂ)) ≃+* Algebra.adjoin AlgNumbers (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s τ'.symm.toRingEquiv).trans hs.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ adjoinEquiv, fun q => ?_⟩
  have h1 : τ q = algebraMap (Algebra.adjoin AlgNumbers (Set.range ((↑) : s → ℂ))) ℂ
      (algebraMap AlgNumbers (Algebra.adjoin AlgNumbers (Set.range ((↑) : s → ℂ))) (τ' q)) := by
    rw [← hf q]; rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
  have h2 : adjoinEquiv (algebraMap AlgNumbers _ (τ' q)) = algebraMap AlgNumbers (Algebra.adjoin AlgNumbers (Set.range ((↑) : s → ℂ))) q := by
    simp only [adjoinEquiv, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    congr 1
    exact τ'.symm_apply_apply q
  rw [h2]; rfl


theorem exists_homogeneous_poly_of_invariant2 (m : T.termModel) {j : ℕ} {f : T.R} (hf : f ∈ T.fixedPoints m.Γ) (hDegF2 : T.extendedDegree j f) :
    ∃ P : MvPolynomial m.κ AlgNumbers, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ AlgNumbers, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := AlgNumbers) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := homogeneous_sum_components2 hDegF2 (fun i => isHomogeneous_aeval3 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def dehomogenizeEval2 (m : T.termModel) (i0 : m.κ) : MvPolynomial m.κ AlgNumbers →+* T.F :=
  MvPolynomial.eval₂Hom (algebraicToField2 T) (fun l => coordRatio2 m i0 l)

theorem phi_dehomogenizeEval2 (m : T.termModel) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ AlgNumbers}
    (hP : P.IsHomogeneous j) : T.φ (dehomogenizeEval2 m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (algebraicToField2 T) = T.ι.comp (algebraMap AlgNumbers T.R) := RingHom.ext fun q => phi_algebraicToField2 q
  have hu' : (T.φ ∘ fun l => coordRatio2 m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, phi_coordRatio2, div_eq_inv_mul]
  rw [dehomogenizeEval2, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', eval_homogeneous_scale5 _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]



theorem exists_integral_specialization_model {F : Type} [Field F] (countable4 : AlgNumbers →+* F) (A : Subring F) (ε : A →+* ℂ) :
    ∃ (S : Type) (_ : CommRing S) (ι : S →+* F) (j : A →+* S) (θ : S →+* ℂ) (σ : ℂ ≃+* ℂ),
      Function.Injective ι ∧ (∀ a, ι (j a) = a.1) ∧ (∀ a, θ (j a) = σ (ε a)) ∧
      ∀ q : AlgNumbers, IsIntegral ℤ q → ∃ s, ι s = countable4 q ∧ θ s = q := by
  classical
  let C : Set F := countable4 '' {q | IsIntegral ℤ q}
  let S0 : Subalgebra A F := Algebra.adjoin A C
  have hIntegralOnC : ∀ y ∈ C, IsIntegral A y := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : IsIntegral ℤ (countable4 q) := hq.map countable4.toIntAlgHom
    exact h1.tower_top
  haveI : Algebra.IsIntegral A S0 := Algebra.IsIntegral.adjoin hIntegralOnC
  have hinj : Function.Injective (algebraMap A S0) := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  obtain ⟨η, hη⟩ := exists_lift_hom_of_integral (R := A) (S := S0) hinj ε
  let O := integralClosure ℤ AlgNumbers
  have hO : ∀ q : O, countable4 (algebraMap O AlgNumbers q) ∈ S0 := fun q => Algebra.subset_adjoin ⟨q.1, q.2, rfl⟩
  let restrictedMap : O →+* S0 := (countable4.comp (algebraMap O AlgNumbers)).codRestrict S0 hO
  let g : O →+* ℂ := η.comp restrictedMap
  have hk : RingHom.ker g = ⊥ := Ideal.eq_bot_of_under_eq_bot (R := ℤ) (by
    ext n
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot, eq_intCast, map_intCast,
      Int.cast_eq_zero])
  have hg : Function.Injective g := (RingHom.injective_iff_ker_eq_bot g).2 hk
  haveI : Algebra.IsAlgebraic ℤ AlgNumbers := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := AlgNumbers)).mpr inferInstance
  haveI : IsFractionRing O AlgNumbers := integralClosure.isFractionRing_of_algebraic (A := ℤ) (L := AlgNumbers)
    (fun x hx => by rwa [eq_intCast, Int.cast_eq_zero] at hx)
  let τ : AlgNumbers →+* ℂ := IsFractionRing.lift hg
  obtain ⟨σ, hσ⟩ := exists_complex_auto_fixing_algebraic τ
  refine ⟨S0, inferInstance, S0.val.toRingHom, algebraMap A S0, σ.toRingHom.comp η, σ, Subtype.val_injective,
    fun a => rfl, fun a => by simp [hη], fun q hq => ⟨⟨countable4 q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩, rfl, ?_⟩⟩
  have h1 : τ (algebraMap O AlgNumbers ⟨q, hq⟩) = g ⟨q, hq⟩ := IsFractionRing.lift_algebraMap hg _
  have h2 : g ⟨q, hq⟩ = η ⟨countable4 q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩ := rfl
  show σ (η _) = _
  rw [← h2, ← h1]
  exact hσ q

theorem algebraic_isAlgebraic_int : Algebra.IsAlgebraic ℤ AlgNumbers :=
  (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := AlgNumbers)).mpr inferInstance

theorem theta_eq_of_iota_eq {F S : Type} [Field F] [CommRing S] (countable4 : AlgNumbers →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hι : Function.Injective ι) (hint : ∀ q : AlgNumbers, IsIntegral ℤ q → ∃ s, ι s = countable4 q ∧ θ s = q)
    (q : AlgNumbers) (s : S) (hs : ι s = countable4 q) : θ s = q := by
  haveI := algebraic_isAlgebraic_int
  obtain ⟨y, hy, hMultipleIntegral⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) q).exists_integral_multiple
  obtain ⟨s', hs', hLiftSpec⟩ := hint _ hMultipleIntegral
  have h1 : ι ((y : S) * s) = ι s' := by rw [map_mul, map_intCast, hs, hs', zsmul_eq_mul, map_mul, map_intCast]
  have h2 := congrArg θ (hι h1)
  rw [map_mul, map_intCast, hLiftSpec, zsmul_eq_mul] at h2
  have h3 : (((y : AlgNumbers) * q : AlgNumbers) : ℂ) = (y : ℂ) * (q : ℂ) := by push_cast; rfl
  rw [h3] at h2
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 hy) h2

theorem exists_integer_multiple_eval {F S κ : Type} [Field F] [CommRing S] [Fintype κ] (countable4 : AlgNumbers →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hint : ∀ q : AlgNumbers, IsIntegral ℤ q → ∃ s, ι s = countable4 q ∧ θ s = q) (u : κ → S) (P : MvPolynomial κ AlgNumbers) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * MvPolynomial.eval₂ countable4 (ι ∘ u) P ∧
      θ s = N * MvPolynomial.aeval (θ ∘ u) P := by
  classical
  haveI := algebraic_isAlgebraic_int
  obtain ⟨N, hN, hCoeffsIntegral⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (P.support.image fun c => P.coeff c)
  choose! sf hMulSpec map_eq_of_mem using hint
  refine ⟨N, hN, ∑ c ∈ P.support, sf (N • P.coeff c) * ∏ l, u l ^ c l, ?_, ?_⟩
  · rw [MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := hCoeffsIntegral _ (Finset.mem_image_of_mem _ hc)
    rw [map_mul, hMulSpec _ hi]
    simp only [map_prod, map_pow, zsmul_eq_mul, map_mul, map_intCast, Function.comp_apply]
    ring
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := hCoeffsIntegral _ (Finset.mem_image_of_mem _ hc)
    have h3 : ((N • P.coeff c : AlgNumbers) : ℂ) = (N : ℂ) * algebraMap AlgNumbers ℂ (P.coeff c) := by
      rw [zsmul_eq_mul]; push_cast; rfl
    rw [map_mul, map_eq_of_mem _ hi, h3]
    simp only [map_prod, map_pow, Function.comp_apply]
    ring


theorem hom_ext_of_generators (m : T.termModel) {n : ℕ} (a : SubringExtensionData m n) (f1 f2 : a.A →+* ℂ)
    (hV : ∀ b : a.A, T.φ b = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u → f1 b = f2 b)
    (hc : ∀ q ∈ a.cs, ∀ b : a.A, T.φ b = T.ι (algebraMap AlgNumbers T.R q) → f1 b = f2 b)
    (hz : ∀ i, ∀ b : a.A, T.φ b = T.ι (m.z i) / T.ι (m.z (a.I 0)) → f1 b = f2 b) : f1 = f2 := by
  have hSubset34 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap AlgNumbers T.R q)) '' (a.cs : Set AlgNumbers) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆
      (((f1.eqLocus f2).map (T.φ.comp a.A.subtype) : Subring T.Ω) : Set T.Ω) := by
    intro y hy
    have h1 : y ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure hy
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    refine Subring.mem_map.2 ⟨⟨b, hb⟩, ?_, hby⟩
    show f1 ⟨b, hb⟩ = f2 ⟨b, hb⟩
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨i, rfl⟩
    · exact hV _ hby
    · exact hc q hq _ hby
    · exact hz i _ hby
  ext f
  have h1 : T.φ f.1 ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f.1, f.2, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 hSubset34) h1)
  have hBEqF : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← hBEqF]
  exact hb

theorem exists_point_of_conjugated_hom (m : T.termModel) {n : ℕ} (a : SubringExtensionData m n) (hu0 : a.u ≠ 0) (ε : a.A →+* ℂ) :
    ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.FieldInequalityAt x (σ.toRingHom.comp ε) := by
  classical
  obtain ⟨S, _, ι, j, θ, σ, hι, hIotaGenerators, hThetaSpec, hint⟩ := exists_integral_specialization_model (algebraicToField2 T) a.A ε
  have hcst := theta_eq_of_iota_eq (algebraicToField2 T) ι θ hι hint
  obtain ⟨factor, c, hc, u', hu, hsub⟩ := a.hu
  have hZBaseNeZero : m.z (a.I 0) ≠ 0 := by
    intro h; apply hu0; rw [hu, h, zero_mul, zero_mul, zero_mul]
  have hDataZ : T.ι (m.z (a.I 0)) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hZBaseNeZero
  have hU : T.ι a.u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hu0
  have hul : ∀ l, coordRatio2 m (a.I 0) l ∈ a.A := fun l => by
    have h1 : T.ι (m.z l) / T.ι (m.z (a.I 0)) ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨l, rfl⟩))
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective (hbe.trans (phi_coordRatio2 m (a.I 0) l).symm)]
  let uS : m.κ → S := fun l => j ⟨coordRatio2 m (a.I 0) l, hul l⟩
  let W : m.κ → ℂ := θ ∘ uS
  have hIotaCompUS : (ι ∘ uS) = fun l => coordRatio2 m (a.I 0) l := funext fun l => hIotaGenerators _
  have hSimultaneousLift : ∀ P, ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * dehomogenizeEval2 m (a.I 0) P ∧ θ s = N * MvPolynomial.aeval W P := by
    intro P
    obtain ⟨N, hN, s, h1, h2⟩ := exists_integer_multiple_eval (algebraicToField2 T) ι θ hint uS P
    exact ⟨N, hN, s, by rw [h1, hIotaCompUS]; rfl, h2⟩
  have hZero23 : ∀ P, dehomogenizeEval2 m (a.I 0) P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    obtain ⟨N, hN, s, h1, h2⟩ := hSimultaneousLift P
    rw [hP, mul_zero, ← map_zero ι] at h1
    rw [hι h1, map_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (Int.cast_ne_zero.2 hN)
  have hrel : ∀ P : MvPolynomial m.κ AlgNumbers, MvPolynomial.aeval m.z P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    have hsum : (0 : T.R) = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, -⟩ := homogeneous_sum_components2 (isHomogeneous_zero3 0)
      (fun i => isHomogeneous_aeval3 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun i hi => hZero23 _ ?_
    have h2 := h1 i hi
    rw [ite_self] at h2
    apply T.φ.injective
    rw [phi_dehomogenizeEval2 m (a.I 0) hDataZ (MvPolynomial.homogeneousComponent_isHomogeneous i P), h2, map_zero, zero_div, map_zero]
  obtain ⟨poly, hPe, hPolyEval⟩ := exists_homogeneous_poly_of_invariant2 m (chartUnit_invariant2 m a) factor
  obtain ⟨V, hVMem, hPhiV⟩ : ∃ V ∈ a.A, T.φ V = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u := by
    have h1 : T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert _ _)
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    exact ⟨b, hb, hbe⟩
  have hVMulEval : V * dehomogenizeEval2 m (a.I 0) poly = 1 := T.φ.injective (by
    rw [map_mul, hPhiV, phi_dehomogenizeEval2 m (a.I 0) hDataZ hPe, hPolyEval, map_one]
    field_simp)
  have hMulEvalOne : θ (j ⟨V, hVMem⟩) * MvPolynomial.aeval W poly = 1 := by
    obtain ⟨N, hN, s, h1, h2⟩ := hSimultaneousLift poly
    have h3 : ι (j ⟨V, hVMem⟩ * s) = ι (N : S) := by
      rw [map_mul, hIotaGenerators, h1, map_intCast]
      show V * ((N : T.F) * dehomogenizeEval2 m (a.I 0) poly) = N
      rw [mul_left_comm, hVMulEval, mul_one]
    have h4 := congrArg θ (hι h3)
    rw [map_mul, h2, map_intCast, mul_left_comm] at h4
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hN) (h4.trans (mul_one _).symm)
  have hEvalWNeZero : MvPolynomial.aeval W poly ≠ 0 := right_ne_zero_of_mul_eq_one hMulEvalOne
  have hClosureLe3 : Subring.closure (algebraMap AlgNumbers T.R '' (a.cs : Set AlgNumbers) ∪ Set.range m.z) ≤
      (Algebra.adjoin AlgNumbers (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hPolyRep : ∀ y ∈ Algebra.adjoin AlgNumbers (Set.range m.z), ∃ Q : MvPolynomial m.κ AlgNumbers, MvPolynomial.aeval m.z Q = y := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    exact (AlgHom.mem_range _).1 hy
  obtain ⟨rightPoly, hRightPolyEval⟩ := hPolyRep _ (hClosureLe3 (hsub (Set.mem_insert _ _)))
  obtain ⟨leftPoly, hLeftPolyEval⟩ := hPolyRep _ (hClosureLe3 (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hProductEvalZ : MvPolynomial.aeval m.z (MvPolynomial.X (a.I 0) * leftPoly * MvPolynomial.monomial c 1 * rightPoly) = a.u := by
    rw [hu, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, hRightPolyEval, hLeftPolyEval, MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl
  have hProductEvalW : MvPolynomial.aeval W (MvPolynomial.X (a.I 0) * leftPoly * MvPolynomial.monomial c 1 * rightPoly) =
      MvPolynomial.aeval W poly := by
    have h1 := hrel (MvPolynomial.X (a.I 0) * leftPoly * MvPolynomial.monomial c 1 * rightPoly - poly)
      (by rw [map_sub, hProductEvalZ, hPolyEval, sub_self])
    rwa [map_sub, sub_eq_zero] at h1
  have hMemAdjoin6 : ∀ i ∈ c.support, W i ≠ 0 := by
    have h1 := hProductEvalW ▸ hEvalWNeZero
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul] at h1
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    intro i hi h
    rw [Finsupp.prod_ne_zero_iff] at h2
    exact h2 i hi (by rw [h, zero_pow (Finsupp.mem_support_iff.1 hi)])
  obtain ⟨x, hx⟩ := (m.periodPoints2 W).2 ⟨⟨c, hc, hMemAdjoin6⟩, hrel⟩
  have hEvAeval : ∀ P, T.ev x (MvPolynomial.aeval m.z P) = MvPolynomial.aeval W P := fun P => by
    rw [ev_aeval_coords2, hx]
  have hxu : T.ev x a.u ≠ 0 := by rw [← hPolyEval, hEvAeval]; exact hEvalWNeZero
  have hWx : ∀ i, W i = T.ev x (m.z i) := fun i => congrFun hx i
  have hWBaseEqOne : W (a.I 0) = 1 := by
    have h1 : coordRatio2 m (a.I 0) (a.I 0) = 1 := T.φ.injective (by rw [phi_coordRatio2, div_self hDataZ, map_one])
    have h2 : (⟨coordRatio2 m (a.I 0) (a.I 0), hul _⟩ : a.A) = 1 := Subtype.ext h1
    show θ (j ⟨_, hul _⟩) = 1
    rw [h2, map_one, map_one]
  have hx0 : T.ev x (m.z (a.I 0)) = 1 := by rw [← hWx, hWBaseEqOne]
  have hEvalNe22 : T.ev x (m.z (a.I 0)) ≠ 0 := by rw [hx0]; exact one_ne_zero
  have hClosureSub3 := chartAlgebra_le_regularAt m a x hxu hEvalNe22
  have hfz : ∀ i, m.z i ∈ T.fixedPoints m.Γ := fun i γ hγ => rho_coord_of_mem_level m hγ i
  have key : ∀ b : a.A, Val m.Γ x b.1 (σ (ε b)) →
      ((evalAtHom T m.Γ x).comp (Subring.inclusion hClosureSub3)) b = (σ.toRingHom.comp ε) b :=
    fun b hb => val_unique2 (val_evalAtHom (Subring.inclusion hClosureSub3 b)) hb
  have heq : (evalAtHom T m.Γ x).comp (Subring.inclusion hClosureSub3) = σ.toRingHom.comp ε := by
    refine hom_ext_of_generators m a _ _ (fun b hb => key b ?_) (fun q hq b hb => key b ?_) (fun i b hb => key b ?_)
    · have hBEqV : b = ⟨V, hVMem⟩ := Subtype.ext (T.φ.injective (hb.trans hPhiV.symm))
      have hDegPow : T.extendedDegree a.e (m.z (a.I 0) ^ a.e) := by have h := isHomogeneous_pow3 (m.hOneLeZ2 (a.I 0)) a.e; rwa [one_mul] at h
      refine ⟨a.e, _, invariant_pow2 (hfz _) _, a.u, chartUnit_invariant2 m a, hDegPow, factor, hxu, ?_, ?_⟩
      · rw [hb, div_mul_cancel₀ _ hU, map_pow]
      · rw [← hThetaSpec, hBEqV, ← hPolyEval, hEvAeval, hMulEvalOne, map_pow, hx0, one_pow]
    · have hbq : b.1 = algebraicToField2 T q := T.φ.injective (hb.trans (phi_algebraicToField2 q).symm)
      have hθ : θ (j b) = q := hcst q (j b) (by rw [hIotaGenerators]; exact hbq)
      refine ⟨0, algebraMap AlgNumbers T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, invariant_one2, isHomogeneous_algebraMap q, isHomogeneous_one2,
        by rw [map_one]; exact one_ne_zero, by rw [hb, map_one, mul_one], ?_⟩
      rw [← hThetaSpec, hθ, map_one, mul_one, AlgHom.commutes]
      rfl
    · have hbu : b = ⟨coordRatio2 m (a.I 0) i, hul i⟩ :=
        Subtype.ext (T.φ.injective (hb.trans (phi_coordRatio2 m (a.I 0) i).symm))
      refine ⟨1, m.z i, hfz i, m.z (a.I 0), hfz _, m.hOneLeZ2 i, m.hOneLeZ2 _, hEvalNe22, by rw [hb, div_mul_cancel₀ _ hDataZ], ?_⟩
      rw [← hThetaSpec, hbu, hx0, mul_one]
      exact hWx i
  refine ⟨σ, x, hxu, fun f => ?_⟩
  have h := RingHom.congr_fun heq f
  rw [← h]
  exact val_evalAtHom (Subring.inclusion hClosureSub3 f)

end PolynomialEvaluation

theorem chart_points_realized_holds : DomainPointsHaveHermitianLifts := fun T m n =>
  ⟨fun a => ⟨chartAlgebra_finiteType m a, exists_eval_of_unit_ne_zero m a, fun hu0 ε => exists_point_of_conjugated_hom m a hu0 ε⟩, fun u hu => exists_power_in_span_of_units m u hu⟩

end PureShimura2.matrixSubring2
