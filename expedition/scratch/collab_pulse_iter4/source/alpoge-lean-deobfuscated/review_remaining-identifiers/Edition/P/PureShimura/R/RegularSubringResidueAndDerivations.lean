/- Reading edition
Develops homogeneous and invariant functions, the subring of function field elements with
a value at a point and its residue map, Galois actions on the field, and coordinate
derivations preserving regularity.
-/

import Mathlib
import P.PureShimura.D.DifferentialChartsAndFrameLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2

open MatrixGroup (AuxiliaryBounds AlgNumbers harm)

section Ambient
variable {T : AuxiliaryBounds}

theorem homogeneous_iff {j : ℕ} {f : T.R} : T.extendedDegree j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem homogeneous_zero (j : ℕ) : T.extendedDegree j 0 := homogeneous_iff.2 fun s x => by simp

theorem homogeneous_one4 : T.extendedDegree 0 1 := homogeneous_iff.2 fun s x => by simp

theorem homogeneous_algebraMap3 (q : AlgNumbers) : T.extendedDegree 0 (algebraMap AlgNumbers T.R q) := homogeneous_iff.2 fun s x => by simp

theorem homogeneous_mul3 {i j : ℕ} {f g : T.R} (hf : T.extendedDegree i f) (hg : T.extendedDegree j g) : T.extendedDegree (i + j) (f * g) :=
  homogeneous_iff.2 fun s x => by rw [map_mul, map_mul, homogeneous_iff.1 hf s x, homogeneous_iff.1 hg s x, pow_add]; ring

theorem homogeneous_add2 {j : ℕ} {f g : T.R} (hf : T.extendedDegree j f) (hg : T.extendedDegree j g) : T.extendedDegree j (f + g) :=
  homogeneous_iff.2 fun s x => by rw [map_add, map_add, homogeneous_iff.1 hf s x, homogeneous_iff.1 hg s x]; ring

theorem homogeneous_neg {j : ℕ} {f : T.R} (hf : T.extendedDegree j f) : T.extendedDegree j (-f) :=
  homogeneous_iff.2 fun s x => by rw [map_neg, map_neg, homogeneous_iff.1 hf s x]; ring

theorem homogeneous_pow5 {j : ℕ} {f : T.R} (hf : T.extendedDegree j f) (n : ℕ) : T.extendedDegree (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (homogeneous_one4 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact homogeneous_mul3 ih hf

theorem eq_zero_of_ev_zero {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgNumbers id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgNumbers).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem coeffs_of_monomial_identity (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem homogeneous_decomposition_unique {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.extendedDegree j f) (hg : ∀ i, T.extendedDegree i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply coeffs_of_monomial_identity N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := homogeneous_iff.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [homogeneous_iff.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => eq_zero_of_ev_zero fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply eq_zero_of_ev_zero; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply eq_zero_of_ev_zero; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem homogeneous_of_mul_homogeneous {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.extendedDegree j g) (hProdDeg3 : T.extendedDegree (l + j) (a * g)) : T.extendedDegree l a := by
  obtain ⟨N, c, hc, ha⟩ := T.inducedMap a
  have hCoeffZero : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi hIL
    have hm : c i * g = 0 := by
      apply eq_zero_of_ev_zero; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (coeffs_of_monomial_identity N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg hIL, zero_mul]
        · intro s hs
          have e1 := homogeneous_iff.1 hProdDeg3 (Units.mk0 s hs) x
          have e2 := homogeneous_iff.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have hEvalSmul : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [homogeneous_iff.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := hEvalSmul
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi hIL => hCoeffZero i hi hIL)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => hCoeffZero i hi (fun h => hl (h ▸ hi)))]
    exact homogeneous_zero l

theorem invariant_mul2 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.fixedPoints A) (hg : g ∈ T.fixedPoints A) : f * g ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem invariant_add2 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.fixedPoints A) (hg : g ∈ T.fixedPoints A) : f + g ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem invariant_neg2 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.fixedPoints A) : -f ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem invariant_one {A : Subgroup T.G} : (1 : T.R) ∈ T.fixedPoints A := fun γ _ => map_one _
theorem invariant_zero2 {A : Subgroup T.G} : (0 : T.R) ∈ T.fixedPoints A := fun γ _ => map_zero _
theorem invariant_pow {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.fixedPoints A) (n : ℕ) : f ^ n ∈ T.fixedPoints A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem mem_invariants_bot (f : T.R) : f ∈ T.fixedPoints ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem val_unique {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem val_add21 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, hNumHom, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hNumHomOther, hDenHomOther, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, invariant_add2 (invariant_mul2 hf hg') (invariant_mul2 hf' hg), g * g', invariant_mul2 hg hg',
    homogeneous_add2 (homogeneous_mul3 hNumHom hDenHomOther) (by rw [add_comm]; exact homogeneous_mul3 hNumHomOther third_joint_of_generation_and_bounds), homogeneous_mul3 third_joint_of_generation_and_bounds hDenHomOther,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem val_mul53 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, hNumHom, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', hNumHomOther, hDenHomOther, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', invariant_mul2 hf hf', g * g', invariant_mul2 hg hg', homogeneous_mul3 hNumHom hNumHomOther, homogeneous_mul3 third_joint_of_generation_and_bounds hDenHomOther,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem val_neg7 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, hNumHom, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  refine ⟨j, -f, invariant_neg2 hf, g, hg, homogeneous_neg hNumHom, third_joint_of_generation_and_bounds, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem val_zero14 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, invariant_zero2, 1, invariant_one, homogeneous_zero 0, homogeneous_one4, by simp, by simp, by simp⟩

theorem val_one8 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, invariant_one, 1, invariant_one, homogeneous_one4, homogeneous_one4, by simp, by simp, by simp⟩

theorem val_inv24 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, hNumHom, third_joint_of_generation_and_bounds, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have hIotaFNeZero : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply hIotaFNeZero; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, third_joint_of_generation_and_bounds, hNumHom, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end Ambient

def regularSubring (T : AuxiliaryBounds) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_mul53 h h'⟩
  one_mem' := ⟨1, val_one8⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_add21 h h'⟩
  zero_mem' := ⟨0, val_zero14⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, val_neg7 h⟩

theorem mem_regularSubring_iff {T : AuxiliaryBounds} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ regularSubring T A x ↔ ∃ c, Val A x a c := Iff.rfl

def residueMap11 (T : AuxiliaryBounds) (A : Subgroup T.G) (x : T.X) : regularSubring T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := val_unique (Classical.choose_spec (regularSubring T A x).one_mem) val_one8
  map_mul' a b := val_unique (Classical.choose_spec (a * b).2) (val_mul53 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := val_unique (Classical.choose_spec (regularSubring T A x).zero_mem) val_zero14
  map_add' a b := val_unique (Classical.choose_spec (a + b).2) (val_add21 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem val_residueMap {T : AuxiliaryBounds} {A : Subgroup T.G} {x : T.X} (a : regularSubring T A x) : Val A x a.1 (residueMap11 T A x a) :=
  Classical.choose_spec a.2

theorem exists_local_subring_residue (T : AuxiliaryBounds) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨regularSubring T A x, residueMap11 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, val_unique (val_residueMap ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact val_residueMap ⟨a, ha⟩
  · intro a ha; exact ⟨_, val_inv24 (val_residueMap a) ha⟩

def rangePreimage2 {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem phi_rangePreimage2 {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (rangePreimage2 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def liftThroughRange {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := rangePreimage2 T Ψ h
  map_one' := T.φ.injective (by rw [phi_rangePreimage2, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [phi_rangePreimage2, map_mul, map_mul, phi_rangePreimage2, phi_rangePreimage2])
  map_zero' := T.φ.injective (by rw [phi_rangePreimage2, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [phi_rangePreimage2, map_add, map_add, phi_rangePreimage2, phi_rangePreimage2])

theorem phi_liftThroughRange {S : Type} [Ring S] (T : AuxiliaryBounds) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (liftThroughRange T Ψ h s) = Ψ s := phi_rangePreimage2 T Ψ h s

section Evaluation3
variable {T : AuxiliaryBounds}

def fractionAction2 (T : AuxiliaryBounds) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem fractionAction_algebraMap (g : T.G) (r : T.R) : fractionAction2 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem rho_inv_cancel (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem fractionAction_inv_cancel2 (g : T.G) (y : T.Ω) : fractionAction2 T g (fractionAction2 T g⁻¹ y) = y := by
  have : ((fractionAction2 T g).toRingHom.comp (fractionAction2 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [fractionAction_algebraMap, fractionAction_algebraMap, rho_inv_cancel]
  exact congrArg (fun ψ => ψ y) this

theorem ev_rho_eq_ev_inv_smul (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.ev_smul_action g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem homogeneous_rho2 {j : ℕ} {f : T.R} (g : T.G) (hf : T.extendedDegree j f) : T.extendedDegree j (T.ρ g f) :=
  homogeneous_iff.2 fun s x => by rw [ev_rho_eq_ev_inv_smul, ev_rho_eq_ev_inv_smul, T.stabilizer_proj_eq_of_cond_indep, homogeneous_iff.1 hf]

theorem fractionAction_mem_range (g : T.G) (a : T.F) : fractionAction2 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.mem_const_range_iff (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.mem_const_range_iff _).2 ⟨j, T.ρ g f, T.ρ g h, homogeneous_rho2 g hf, homogeneous_rho2 g hh, ?_⟩
  rw [ha, map_div₀, fractionAction_algebraMap, fractionAction_algebraMap]

def fieldAction2 (T : AuxiliaryBounds) (g : T.G) : T.F →+* T.F :=
  liftThroughRange T ((fractionAction2 T g).toRingHom.comp T.φ) (fun a => fractionAction_mem_range g a)

theorem phi_fieldAction2 (g : T.G) (a : T.F) : T.φ (fieldAction2 T g a) = fractionAction2 T g (T.φ a) :=
  phi_liftThroughRange T _ _ a

theorem exists_field_action_val_compat (T : AuxiliaryBounds) : ∀ g : T.G, ∃ π, encodedChartWitness g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨fieldAction2 T g⁻¹, fun a => phi_fieldAction2 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, hNumHom, hDenHom2, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, mem_invariants_bot _, T.ρ g h, mem_invariants_bot _, homogeneous_rho2 g hNumHom, homogeneous_rho2 g hDenHom2,
      by rwa [T.ev_smul_action], ?_, by rw [T.ev_smul_action, T.ev_smul_action]; exact hc⟩
    rw [phi_fieldAction2] at ha
    have := congrArg (fractionAction2 T g) ha
    rwa [map_mul, fractionAction_inv_cancel2, fractionAction_algebraMap, fractionAction_algebraMap] at this
  · rintro ⟨j, f, -, h, -, hNumHom, hDenHom2, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, mem_invariants_bot _, T.ρ g⁻¹ h, mem_invariants_bot _, homogeneous_rho2 g⁻¹ hNumHom, homogeneous_rho2 g⁻¹ hDenHom2,
      by rwa [ev_rho_eq_ev_inv_smul, inv_inv], ?_, by rw [ev_rho_eq_ev_inv_smul, ev_rho_eq_ev_inv_smul, inv_inv]; exact hc⟩
    rw [phi_fieldAction2, ← fractionAction_algebraMap, ← fractionAction_algebraMap, ← map_mul, ha]

theorem iota_ne_zero_of_ev_ne_zero {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem coordinate_ratio_mem_range (m : T.termModel) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.mem_const_range_iff _).2 ⟨1, m.z l, m.z i0, m.hOneLeZ2 l, m.hOneLeZ2 i0, rfl⟩

def coordinateRatio6 (m : T.termModel) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (coordinate_ratio_mem_range m i0 l))

theorem phi_coordinateRatio (m : T.termModel) (i0 l : m.κ) : T.φ (coordinateRatio6 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (coordinate_ratio_mem_range m i0 l))

theorem derivation_finset_sum_apply8 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem derivation_basis_expansion (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [derivation_finset_sum_apply8]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem derivation_eq_sum_coordinates {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, derivation_basis_expansion (d i) (t b)]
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
        rw [derivation_basis_expansion D (t j), derivation_basis_expansion (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (derivation_basis_expansion D a).symm

theorem exists_chart_at_point (m : T.termModel) (x : T.X) : ∃ c : complementDigitSum m T.n, c.Support2 x := by
  obtain ⟨I, hI, -⟩ := m.theta_tangent_eq_zero_of_proportional x
  let t : Fin T.n → T.F := fun b => coordinateRatio6 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => phi_coordinateRatio m (I 0) (I b.succ))
    rw [AuxiliaryBounds.detPowerForm, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨phi_coordinateRatio m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [derivation_finset_sum_apply8]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem derivation_algebraic_number_zero {K : Type} [Field K] (ψ : AlgNumbers →+* K) (D : Derivation ℤ K K) (q : AlgNumbers) : D (ψ q) = 0 := by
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

theorem rho_fixes_coordinate (m : T.termModel) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem fieldAction_fixes_coordinateRatio (m : T.termModel) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : fieldAction2 T γ (coordinateRatio6 m i0 l) = coordinateRatio6 m i0 l :=
  T.φ.injective (by rw [phi_fieldAction2, phi_coordinateRatio, map_div₀, fractionAction_algebraMap, fractionAction_algebraMap, rho_fixes_coordinate m hγ, rho_fixes_coordinate m hγ])

theorem fieldAction_inv_cancel2 (γ : T.G) (a : T.F) : fieldAction2 T γ (fieldAction2 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [phi_fieldAction2, phi_fieldAction2, fractionAction_inv_cancel2])

theorem fieldAction_commutes_derivation (m : T.termModel) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : fieldAction2 T γ⁻¹ a = a) : fieldAction2 T γ (d i a) = d i a := by
  have hTFixed : ∀ b, fieldAction2 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [phi_fieldAction2, ht, map_div₀, fractionAction_algebraMap, fractionAction_algebraMap, rho_fixes_coordinate m (inv_mem hγ), rho_fixes_coordinate m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => fieldAction2 T γ (d i (fieldAction2 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show fieldAction2 T γ (d i (fieldAction2 T γ⁻¹ (a * b))) = a • fieldAction2 T γ (d i (fieldAction2 T γ⁻¹ b)) + b • fieldAction2 T γ (d i (fieldAction2 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, fieldAction_inv_cancel2, fieldAction_inv_cancel2,
        smul_eq_mul, smul_eq_mul])
  have hDerivT : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show fieldAction2 T γ (d i (fieldAction2 T γ⁻¹ (t b))) = _
    rw [hTFixed, hdt]
    split_ifs <;> simp
  have h := derivation_eq_sum_coordinates rfl t d hdt D' a
  simp only [hDerivT, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = fieldAction2 T γ (d i a) := by show fieldAction2 T γ (d i (fieldAction2 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem derivation_coordinateRatio_regular (m : T.termModel) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : d i (coordinateRatio6 m (I 0) l) ∈ regularSubring T m.Γ x := by
  set u := coordinateRatio6 m (I 0) l with hu
  have hEvJNe : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have hDerivExpand : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => derivation_eq_sum_coordinates rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have hPhiUpdate : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact phi_coordinateRatio m (I 0) l
    · rw [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (Fin.succ_injective _ h))]; exact ht b
  have hM' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)) = (Matrix.of fun a b => T.d a (t b)) * Matrix.updateCol 1 i (fun j => d j u) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, hDerivExpand a]; simp only [Matrix.updateCol_self, Matrix.of_apply]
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
    rw [← fractionAction_algebraMap, hr0, map_mul, fractionAction_algebraMap, m.hJMem5 I γ hγ, ← phi_fieldAction2,
      fieldAction_commutes_derivation m I t d ht hdt hγ i u (fieldAction_fixes_coordinateRatio m (inv_mem hγ) (I 0) l)]
  have hPhiDetNeZero : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply hEvJNe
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
  have hJDegree : T.extendedDegree (T.k * (T.n + 1) + 1) (m.J I) := by
    apply homogeneous_of_mul_homogeneous hg10 hg1
    rw [hJacobianMulG, show T.k * (T.n + 1) + 1 + commonDegree2 = 1 * (T.k * (T.n + 1)) + (1 + commonDegree2) by ring]
    exact homogeneous_mul3 (homogeneous_pow5 (m.hOneLeZ2 (I 0)) _) (homogeneous_mul3 T.hNeZeroUnit.2 hf1)
  have hExtendedDegree : T.extendedDegree (T.k * (T.n + 1) + 1) integralPreimage := by
    obtain ⟨commonDegree, f2, g2, hf2, hg2, hDerivFraction⟩ := (T.mem_const_range_iff _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases hG2Zero : g2 = 0
    · have h0 : integralPreimage = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, hDerivFraction, hG2Zero, map_zero, div_zero, mul_zero]
      rw [h0]; exact homogeneous_zero _
    · apply homogeneous_of_mul_homogeneous hG2Zero hg2
      have h1 : integralPreimage * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, hDerivFraction, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hG2Zero)]
      rw [h1]; exact homogeneous_mul3 hJDegree hf2
  exact ⟨T.ev x integralPreimage / T.ev x (m.J I), T.k * (T.n + 1) + 1, integralPreimage, hInvariantMem, m.J I, m.hJMem5 I, hExtendedDegree, hJDegree, hEvJNe,
    by rw [hr0, mul_comm], div_mul_cancel₀ _ hEvJNe⟩

theorem eval_homogeneous_scaled {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hSumExponents : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hSumExponents]
  ring

theorem ev_aeval_coordinates (m : T.termModel) (x : T.X) (Q : MvPolynomial m.κ AlgNumbers) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem homogeneous_aeval_coordinates (m : T.termModel) {Q : MvPolynomial m.κ AlgNumbers} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.extendedDegree i (MvPolynomial.aeval m.z Q) := homogeneous_iff.2 fun s x => by
  rw [ev_aeval_coordinates, ev_aeval_coordinates]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [homogeneous_iff.1 (m.hOneLeZ2 l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval_homogeneous_scaled _ _ _ hQ]

def algebraicConstants (T : AuxiliaryBounds) : AlgNumbers →+* T.F :=
  liftThroughRange T (T.ι.comp (algebraMap AlgNumbers T.R)) (fun q => (T.mem_const_range_iff _).2 ⟨0, algebraMap AlgNumbers T.R q, 1, homogeneous_algebraMap3 q, homogeneous_one4,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem phi_algebraicConstants (q : AlgNumbers) : T.φ (algebraicConstants T q) = T.ι (algebraMap AlgNumbers T.R q) := phi_liftThroughRange T _ _ q

theorem derivation_preserves_regular (m : T.termModel) {n : ℕ} (c : complementDigitSum m n) (x : T.X) (hx : c.Support2 x) (i : Fin n) (a : T.F) (z : ℂ)
    (ha : Val m.Γ x a z) : ∃ z', Val m.Γ x (c.d i a) z' := by
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have hPhiT : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have hEvZNe : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have hIotaNe : T.ι (m.z (I 0)) ≠ 0 := iota_ne_zero_of_ev_ne_zero hEvZNe
  have hZInvariant : ∀ l, m.z l ∈ T.fixedPoints m.Γ := fun l γ hγ => rho_fixes_coordinate m hγ l
  have hu : ∀ l, coordinateRatio6 m (I 0) l ∈ regularSubring T m.Γ x := fun l =>
    ⟨T.ev x (m.z l) / T.ev x (m.z (I 0)), 1, m.z l, hZInvariant l, m.z (I 0), hZInvariant _, m.hOneLeZ2 l, m.hOneLeZ2 _, hEvZNe,
      by rw [phi_coordinateRatio, div_mul_cancel₀ _ hIotaNe], div_mul_cancel₀ _ hEvZNe⟩
  have hMemQ : ∀ q, algebraicConstants T q ∈ regularSubring T m.Γ x := fun q =>
    ⟨T.ev x (algebraMap AlgNumbers T.R q), 0, algebraMap AlgNumbers T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, invariant_one,
      homogeneous_algebraMap3 q, homogeneous_one4, by simp, by rw [phi_algebraicConstants, map_one, mul_one], by rw [map_one, mul_one]⟩
  have hψ : ∀ P : MvPolynomial m.κ AlgNumbers, MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) P ∈ regularSubring T m.Γ x ∧
      d i (MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) P) ∈ regularSubring T m.Γ x := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C q =>
      rw [MvPolynomial.eval₂Hom_C, derivation_algebraic_number_zero (algebraicConstants T) (d i) q]
      exact ⟨hMemQ q, (regularSubring T m.Γ x).zero_mem⟩
    | add p q hp hq =>
      rw [map_add, map_add]
      exact ⟨(regularSubring T m.Γ x).add_mem hp.1 hq.1, (regularSubring T m.Γ x).add_mem hp.2 hq.2⟩
    | mul_X p l hp =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨(regularSubring T m.Γ x).mul_mem hp.1 (hu l), (regularSubring T m.Γ x).add_mem
        ((regularSubring T m.Γ x).mul_mem hp.1 (derivation_coordinateRatio_regular m I t d hPhiT hdt x hx' i l)) ((regularSubring T m.Γ x).mul_mem (hu l) hp.2)⟩
  have hPolyRep : ∀ {j : ℕ} {f : T.R}, f ∈ T.fixedPoints m.Γ → T.extendedDegree j f → ∃ P : MvPolynomial m.κ AlgNumbers,
      T.φ (MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) P) * T.ι (m.z (I 0)) ^ j = T.ι f := by
    intro j f hf hNumHom
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ AlgNumbers, MvPolynomial.aeval m.z P = f := by
      have h1 : f ∈ (MvPolynomial.aeval (R := AlgNumbers) m.z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
      exact (AlgHom.mem_range _).1 h1
    have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, h2⟩ := homogeneous_decomposition_unique hNumHom (fun i => homogeneous_aeval_coordinates m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    have hFEq : f = MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent j P) := by
      by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
      · have := h1 j hj
        rw [if_pos rfl] at this
        exact this.symm
      · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
        simpa [Finset.mem_range, not_lt] using hj
    refine ⟨MvPolynomial.homogeneousComponent j P, ?_⟩
    have hc : T.φ.comp (algebraicConstants T) = T.ι.comp (algebraMap AlgNumbers T.R) := RingHom.ext fun q => phi_algebraicConstants q
    have hu' : (T.φ ∘ fun l => coordinateRatio6 m (I 0) l) = fun l => (T.ι (m.z (I 0)))⁻¹ * (T.ι ∘ m.z) l :=
      funext fun l => by simp only [Function.comp, phi_coordinateRatio, div_eq_inv_mul]
    rw [hFEq, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu',
      eval_homogeneous_scaled _ _ _ (MvPolynomial.homogeneousComponent_isHomogeneous j P), MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero _ hIotaNe)]
  obtain ⟨j, f, hf, g, hg, hNumHom, third_joint_of_generation_and_bounds, hgx, ha', hc⟩ := ha
  obtain ⟨P, hP⟩ := hPolyRep hf hNumHom
  obtain ⟨Q, hQ⟩ := hPolyRep hg third_joint_of_generation_and_bounds
  have hEvPowNe : T.ev x (m.z (I 0) ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hEvZNe
  have hValEval : Val m.Γ x (MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) Q)
      (T.ev x g / T.ev x (m.z (I 0) ^ j)) :=
    ⟨j, g, hg, m.z (I 0) ^ j, invariant_pow (hZInvariant _) j, third_joint_of_generation_and_bounds, by have h := homogeneous_pow5 (m.hOneLeZ2 (I 0)) j; rwa [one_mul] at h, hEvPowNe,
      by rw [map_pow]; exact hQ, div_mul_cancel₀ _ hEvPowNe⟩
  have hEvalNe : MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) Q ≠ 0 := by
    intro h0; apply iota_ne_zero_of_ev_ne_zero hgx; rw [← hQ, h0, map_zero, zero_mul]
  have hinv : (MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) Q)⁻¹ ∈ regularSubring T m.Γ x :=
    ⟨_, val_inv24 hValEval (div_ne_zero hgx hEvPowNe)⟩
  have ha_mem : a ∈ regularSubring T m.Γ x := ⟨z, j, f, hf, g, hg, hNumHom, third_joint_of_generation_and_bounds, hgx, ha', hc⟩
  have key : a * MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) Q =
      MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) P := T.φ.injective (by
    apply mul_right_cancel₀ (pow_ne_zero j hIotaNe)
    rw [map_mul, mul_assoc, hQ, hP, ha'])
  have hda : d i a = (d i (MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) P) -
      a * d i (MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) Q)) *
      (MvPolynomial.eval₂Hom (algebraicConstants T) (fun l => coordinateRatio6 m (I 0) l) Q)⁻¹ := by
    have h := congrArg (d i) key
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [eq_mul_inv_iff_mul_eq₀ hEvalNe]
    linear_combination h
  show d i a ∈ regularSubring T m.Γ x
  rw [hda]
  exact (regularSubring T m.Γ x).mul_mem ((regularSubring T m.Γ x).sub_mem (hψ P).2 ((regularSubring T m.Γ x).mul_mem ha_mem (hψ Q).2)) hinv

end Evaluation3

theorem discrete_value_height_bounds_holds : DiscreteValueAndLogHeightBounds := by
  intro T
  refine ⟨exists_local_subring_residue T, exists_field_action_val_compat T, fun m n => ⟨fun hn x => ?_, fun c => ⟨fun D a => ?_,
    fun x hx i a z ha => derivation_preserves_regular m c x hx i a z ha⟩⟩⟩
  · subst hn; exact exists_chart_at_point m x
  · obtain ⟨I, hn, t, d, ht⟩ := c
    subst hn
    exact derivation_eq_sum_coordinates rfl t d (fun i b => (ht b).2 i) D a

end PureShimura2.matrixSubring2
