/- Reading edition
Constructs translation automorphisms indexed by (ℤ/M²ℤ)^{2g} from rational period shifts,
proving additivity, a root-of-unity cocycle tied to the symplectic pairing, nonvanishing
coordinates, and hence existence of a compatible theta level structure.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace ThetaLevelStructureExists
open Matrix Complex

variable {g M : ℕ}

def integerLabelLift2 (a : LevelSquaredLabel g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem quotientRep_cast (hM : 0 < M) (a : LevelSquaredLabel g M) (j : Fin g ⊕ Fin g) :
    ((integerLabelLift2 a j : ℤ) : ZMod (M ^ 2)) = a j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  simp [integerLabelLift2]

theorem cast_integer_label_lift (hM : 0 < M) (a : LevelSquaredLabel g M) :
    (fun j => ((integerLabelLift2 a j : ℤ) : ZMod (M ^ 2))) = a :=
  funext (quotientRep_cast hM a)

theorem sq_dvd_quotientRep_sub (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ integerLabelLift2 (M := M) (fun j => (n j : ZMod (M ^ 2))) j - n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [quotientRep_cast hM]
  simp

theorem sq_dvd_quotientRep_add_sub (hM : 0 < M) (a b : LevelSquaredLabel g M) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ integerLabelLift2 (a + b) j - (integerLabelLift2 a j + integerLabelLift2 b j) := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [quotientRep_cast hM]

theorem periodMap_add2 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    remaining_condition τ (q + q') = remaining_condition τ q + remaining_condition τ q' := by
  unfold remaining_condition
  rw [← mulVec_add]
  congr 1
  funext j
  simp

theorem periodMap_sub (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    remaining_condition τ (q - q') = remaining_condition τ q - remaining_condition τ q' := by
  unfold remaining_condition
  rw [← mulVec_sub]
  congr 1
  funext j
  simp

theorem periodMap_neg2 (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) :
    remaining_condition τ (-q) = -remaining_condition τ q := by
  unfold remaining_condition
  rw [← mulVec_neg]
  congr 1
  funext j
  simp

theorem inLattice_of_sq_dvd_sub (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {a n : Fin g ⊕ Fin g → ℤ}
    (h : ∀ j, ((M ^ 2 : ℕ) : ℤ) ∣ a j - n j) :
    IsComplexStructure τ M (remaining_condition τ (fun j => (a j : ℚ) / M) - remaining_condition τ (fun j => (n j : ℚ) / M)) := by
  choose k hk using h
  refine ⟨k, ?_⟩
  rw [← periodMap_sub]
  congr 1
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : (a j : ℚ) - n j = (M : ℚ) * ((M : ℚ) * k j) := by
    have := hk j
    push_cast at this
    rw [← Int.cast_sub, this]
    push_cast
    ring
  simp only [Pi.sub_apply]
  rw [div_sub_div_same, e, mul_div_cancel_left₀ _ hM']

theorem labelOfInt_eq_of_dvd_sub (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j - n' j) :
    labelOfInt hM n = labelOfInt hM n' := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have e : ∀ m m' : ℤ, ((k + 1 : ℕ) : ℤ) ∣ m - m' → (Fin.intCast m : Fin (k + 1)) = Fin.intCast m' :=
    fun m m' hm => ((ZMod.intCast_eq_intCast_iff_dvd_sub m' m (k + 1)).2 hm).symm
  simp only [labelOfInt, Prod.mk.injEq]
  exact ⟨funext fun i => e _ _ (h _), funext fun i => e _ _ (h _)⟩

theorem labelOfInt_eq_zero_of_dvd (hM : 0 < M) {n : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j) :
    labelOfInt hM n = zeroCharacteristic hM := by
  rw [labelOfInt_eq_of_dvd_sub hM (n' := 0) (by simpa using h)]
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  simp only [labelOfInt, zeroCharacteristic, Pi.zero_apply, Prod.mk.injEq]
  constructor <;> funext i <;> apply Fin.ext <;> simp [Fin.intCast_def'] <;>
    exact (Int.cast_zero : ((0 : ℤ) : ZMod (k + 1)) = 0)

theorem symp_antisymm (a b : Fin g ⊕ Fin g → ℚ) : symplecticPairing4 a b = -symplecticPairing4 b a := by
  simp only [symplecticPairing4, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem symp_div_swap (a b : Fin g ⊕ Fin g → ℤ) :
    symplecticPairing4 (fun j => (a j : ℚ) / M) (fun j => (b j : ℚ)) =
      -symplecticPairing4 (fun j => (b j : ℚ) / M) (fun j => (a j : ℚ)) := by
  simp only [symplecticPairing4, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem int_coords_of_integral_pairing (v : Fin g ⊕ Fin g → ℚ)
    (h : ∀ e : Fin g ⊕ Fin g → ℤ, ∃ k : ℤ, symplecticPairing4 v (fun j => (e j : ℚ)) = k) (j : Fin g ⊕ Fin g) :
    ∃ k : ℤ, v j = k := by
  rcases j with i | i
  · obtain ⟨k, hk⟩ := h fun j => if j = .inr i then 1 else 0
    refine ⟨k, ?_⟩
    simpa [symplecticPairing4] using hk
  · obtain ⟨k, hk⟩ := h fun j => if j = .inl i then 1 else 0
    refine ⟨-k, ?_⟩
    simp [symplecticPairing4] at hk
    push_cast
    linarith

theorem exists_root_of_unity_exp [Algebra AlgebraicNumbers3 ℂ] (q : ℚ) :
    ∃ ζ : AlgebraicNumbers3, algebraMap AlgebraicNumbers3 ℂ ζ = exp (2 * Real.pi * I * q) := by
  have hw : exp (2 * Real.pi * I * q) ^ q.den = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    have : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    linear_combination (2 * Real.pi * I) * this
  haveI : NeZero q.den := ⟨q.den_nz⟩
  haveI : NeZero ((q.den : ℕ) : AlgebraicNumbers3) := ⟨by exact_mod_cast q.den_nz⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic q.den AlgebraicNumbers3)
    (Polynomial.degree_cyclotomic_pos q.den AlgebraicNumbers3 q.den_pos).ne'
  have hprim : IsPrimitiveRoot ζ q.den := Polynomial.isRoot_cyclotomic_iff.mp hζ
  obtain ⟨i, -, hi⟩ := (hprim.map_of_injective (algebraMap AlgebraicNumbers3 ℂ).injective).eq_pow_of_pow_eq_one hw
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

def mTorsionSubgroup (g M : ℕ) : AddSubgroup (LevelSquaredLabel g M) where
  carrier := {a | M • a = 0}
  add_mem' {a b} ha hb := by
    show M • (a + b) = 0
    rw [smul_add, show M • a = 0 from ha, show M • b = 0 from hb, add_zero]
  zero_mem' := smul_zero _
  neg_mem' {a} ha := by
    show M • -a = 0
    rw [smul_neg, show M • a = 0 from ha, neg_zero]

theorem mem_mTorsion_iff_dvd (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) :
    (fun j => (n j : ZMod (M ^ 2))) ∈ mTorsionSubgroup g M ↔ ∀ j, (M : ℤ) ∣ n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  show M • (fun j => (n j : ZMod (M ^ 2))) = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [show ((M : ZMod (M ^ 2)) * (n j : ZMod (M ^ 2))) = (((M : ℤ) * n j : ℤ) : ZMod (M ^ 2)) by
      push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (((M ^ 2 : ℕ) : ℤ)) = (M : ℤ) * M by push_cast; ring]
  exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hM.ne')

section Field

variable [Algebra AlgebraicNumbers3 ℂ] {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E] [Algebra AlgebraicNumbers3 E]
  {x : ThetaCharacteristic g M → E}

def evalSquaredLabel (hM : 0 < M) (x : ThetaCharacteristic g M → E) (a : LevelSquaredLabel g M) : E :=
  x (labelOfInt hM (integerLabelLift2 a))

theorem theta_series_eq_base_mul_eval (hM : 0 < M) (hx : x (zeroCharacteristic hM) = 1) {z : Fin g → ℂ}
    (hθ : thetaSeries M τ z ≠ 0) {ev : E →ₐ[AlgebraicNumbers3] ℂ} (h : IsScaledThetaEvaluation τ x z ev) :
    thetaSeries M τ z (zeroCharacteristic hM) ≠ 0 ∧
      ∀ c, thetaSeries M τ z c = thetaSeries M τ z (zeroCharacteristic hM) * ev (x c) := by
  obtain ⟨κ, hκ⟩ := h
  have hc : ∀ c, thetaSeries M τ z c = κ * ev (x c) := fun c => by
    simpa using congrFun hκ c
  have h0 : thetaSeries M τ z (zeroCharacteristic hM) = κ := by rw [hc, hx, map_one, mul_one]
  refine ⟨?_, fun c => by rw [h0]; exact hc c⟩
  rw [h0]
  rintro rfl
  exact hθ (funext fun c => by rw [hc]; simp)

theorem translation_aut_unique {z₀ : Fin g → ℂ} {baseEval2 : E →ₐ[AlgebraicNumbers3] ℂ}
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev → ∀ evalHom15, IsScaledThetaEvaluation τ x z evalHom15 → evalHom15 = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev → ∀ w, IsScaledThetaEvaluation τ x w ev ↔ IsComplexStructure τ M (z - w))
    {s s' : E ≃ₐ[AlgebraicNumbers3] E} {p p' : Fin g → ℂ}
    (hs : IsScaledThetaEvaluation τ x (z₀ + p) (baseEval2.comp (s : E →ₐ[AlgebraicNumbers3] E)))
    (hs' : IsScaledThetaEvaluation τ x (z₀ + p') (baseEval2.comp (s' : E →ₐ[AlgebraicNumbers3] E))) (hp : IsComplexStructure τ M (p - p')) : s = s' := by
  have h1 : IsScaledThetaEvaluation τ x (z₀ + p') (baseEval2.comp (s : E →ₐ[AlgebraicNumbers3] E)) :=
    (hper _ _ hs _).2 (by rwa [add_sub_add_left_eq_sub])
  have h2 := huniq _ _ h1 _ hs'
  ext y
  have h3 := congrArg (fun f : E →ₐ[AlgebraicNumbers3] ℂ => f y) h2
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at h3
  exact (baseEval2.toRingHom.injective h3).symm

variable (t : (Fin g ⊕ Fin g → ℚ) → E ≃ₐ[AlgebraicNumbers3] E)

def translationAut (a : LevelSquaredLabel g M) : E ≃ₐ[AlgebraicNumbers3] E := t fun j => (integerLabelLift2 a j : ℚ) / M

theorem translationAut_value (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev →
      IsScaledThetaEvaluation τ x (z + remaining_condition τ q) (ev.comp (t q : E →ₐ[AlgebraicNumbers3] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev → ∀ w, IsScaledThetaEvaluation τ x w ev ↔ IsComplexStructure τ M (z - w))
    (n : Fin g ⊕ Fin g → ℤ) {z : Fin g → ℂ} {ev : E →ₐ[AlgebraicNumbers3] ℂ} (h : IsScaledThetaEvaluation τ x z ev) :
    IsScaledThetaEvaluation τ x (z + remaining_condition τ fun j => n j / M)
      (ev.comp (translationAut t (fun j => (n j : ZMod (M ^ 2))) : E →ₐ[AlgebraicNumbers3] E)) := by
  have h1 := ht (fun j => (integerLabelLift2 (M := M) (fun j => (n j : ZMod (M ^ 2))) j : ℚ) / M) z ev h
  refine (hper _ _ h1 _).2 ?_
  rw [add_sub_add_left_eq_sub]
  exact inLattice_of_sq_dvd_sub hM τ (sq_dvd_quotientRep_sub hM n)

theorem translationAut_add (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev →
      IsScaledThetaEvaluation τ x (z + remaining_condition τ q) (ev.comp (t q : E →ₐ[AlgebraicNumbers3] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev → ∀ w, IsScaledThetaEvaluation τ x w ev ↔ IsComplexStructure τ M (z - w))
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev → ∀ evalHom15, IsScaledThetaEvaluation τ x z evalHom15 → evalHom15 = ev)
    {z₀ : Fin g → ℂ} {baseEval2 : E →ₐ[AlgebraicNumbers3] ℂ} (h₀ : IsScaledThetaEvaluation τ x z₀ baseEval2) (a b : LevelSquaredLabel g M) (y : E) :
    translationAut t (a + b) y = translationAut t a (translationAut t b y) := by
  set aScaled : Fin g ⊕ Fin g → ℚ := fun j => (integerLabelLift2 a j : ℚ) / M
  set bScaled : Fin g ⊕ Fin g → ℚ := fun j => (integerLabelLift2 b j : ℚ) / M
  have key : translationAut t (a + b) = (translationAut t b).trans (translationAut t a) := by
    have h1 := ht bScaled _ _ (ht aScaled z₀ baseEval2 h₀)
    have e : baseEval2.comp ((translationAut t b).trans (translationAut t a) : E →ₐ[AlgebraicNumbers3] E) =
        (baseEval2.comp (t aScaled : E →ₐ[AlgebraicNumbers3] E)).comp (t bScaled : E →ₐ[AlgebraicNumbers3] E) := by
      ext y
      rfl
    refine translation_aut_unique huniq hper (ht (fun j => (integerLabelLift2 (a + b) j : ℚ) / M) z₀ baseEval2 h₀)
      (p' := remaining_condition τ aScaled + remaining_condition τ bScaled) (by rw [e, ← add_assoc]; exact h1) ?_
    have e2 : aScaled + bScaled = fun j => ((integerLabelLift2 a j + integerLabelLift2 b j : ℤ) : ℚ) / M := by
      funext j
      simp only [aScaled, bScaled, Pi.add_apply]
      push_cast
      ring
    rw [← periodMap_add2, e2]
    exact inLattice_of_sq_dvd_sub hM τ (sq_dvd_quotientRep_add_sub hM a b)
  rw [key]
  rfl

theorem translationAut_shift_cocycle (hM : 0 < M) (hτ : sourceSiegel τ) (hx : x (zeroCharacteristic hM) = 1)
    (hθ : ∀ z, thetaSeries M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev →
      IsScaledThetaEvaluation τ x (z + remaining_condition τ q) (ev.comp (t q : E →ₐ[AlgebraicNumbers3] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev → ∀ w, IsScaledThetaEvaluation τ x w ev ↔ IsComplexStructure τ M (z - w))
    (hshift : ThetaShiftCocycle) {z₀ : Fin g → ℂ} {baseEval2 : E →ₐ[AlgebraicNumbers3] ℂ} (h₀ : IsScaledThetaEvaluation τ x z₀ baseEval2)
    (n n' : Fin g ⊕ Fin g → ℤ) : ∃ (q : ℚ) (ζ : AlgebraicNumbers3), algebraMap AlgebraicNumbers3 ℂ ζ = exp (2 * Real.pi * I * q) ∧
      x (labelOfInt hM n') * translationAut t (fun j => (n' j : ZMod (M ^ 2))) (x (labelOfInt hM n)) =
        algebraMap AlgebraicNumbers3 E ζ * x (labelOfInt hM (n + n')) ∧
      ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) →
        ∃ k : ℤ, q = symplecticPairing4 (fun j => n j / M) (fun j => l j) + k := by
  obtain ⟨q, hq, hq'⟩ := hshift g M hM τ hτ n n'
  obtain ⟨ζ, hζ⟩ := exists_root_of_unity_exp q
  refine ⟨q, ζ, hζ, ?_, hq'⟩
  have v₁ := theta_series_eq_base_mul_eval hM hx (hθ z₀) h₀
  have v₂ := theta_series_eq_base_mul_eval hM hx (hθ _) (translationAut_value t hM ht hper n' h₀)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at v₂
  apply baseEval2.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, AlgHom.commutes, hζ]
  have e := hq z₀
  rw [v₂.2 (labelOfInt hM n), v₁.2 (labelOfInt hM n'), v₁.2 (labelOfInt hM (n + n'))] at e
  apply mul_left_cancel₀ (mul_ne_zero v₁.1 v₂.1)
  linear_combination e

theorem thetaValue_ne_zero3 (hM : 0 < M) (hx : x (zeroCharacteristic hM) = 1)
    (hθ : ∀ z, thetaSeries M τ z ≠ 0) (hDense2 : DenseRange (remaining_condition τ))
    (hcont : ∀ c, Continuous fun z => thetaSeries M τ z c) (hsupp : ∀ c, ∃ z, thetaSeries M τ z c ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev →
      IsScaledThetaEvaluation τ x (z + remaining_condition τ q) (ev.comp (t q : E →ₐ[AlgebraicNumbers3] E)))
    {z₀ : Fin g → ℂ} {baseEval2 : E →ₐ[AlgebraicNumbers3] ℂ} (h₀ : IsScaledThetaEvaluation τ x z₀ baseEval2) (c : ThetaCharacteristic g M) : x c ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := hsupp c
  have hU : IsOpen ((fun w => z₀ + w) ⁻¹' {z | thetaSeries M τ z c ≠ 0}) :=
    (isOpen_compl_singleton.preimage (hcont c)).preimage (continuous_const.add continuous_id)
  obtain ⟨q, hq⟩ := hDense2.exists_mem_open hU ⟨z₁ - z₀, by
    show thetaSeries M τ (z₀ + (z₁ - z₀)) c ≠ 0
    rwa [add_sub_cancel]⟩
  have v := theta_series_eq_base_mul_eval hM hx (hθ _) (ht q z₀ baseEval2 h₀)
  intro h0
  exact hq (by rw [v.2 c]; simp [h0])

theorem translationAut_fix_iff_integral (hM : 0 < M) (hτ : sourceSiegel τ) (hx : x (zeroCharacteristic hM) = 1)
    (hθ : ∀ z, thetaSeries M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev →
      IsScaledThetaEvaluation τ x (z + remaining_condition τ q) (ev.comp (t q : E →ₐ[AlgebraicNumbers3] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev → ∀ w, IsScaledThetaEvaluation τ x w ev ↔ IsComplexStructure τ M (z - w))
    (hshift : ThetaShiftCocycle) {z₀ : Fin g → ℂ} {baseEval2 : E →ₐ[AlgebraicNumbers3] ℂ} (h₀ : IsScaledThetaEvaluation τ x z₀ baseEval2)
    (hNonzero : ∀ c, x c ≠ 0) (n l : Fin g ⊕ Fin g → ℤ) :
    translationAut t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (x (labelOfInt hM n)) = x (labelOfInt hM n) ↔
      ∃ k : ℤ, symplecticPairing4 (fun j => n j / M) (fun j => l j) = k := by
  obtain ⟨q, ζ, hζ, hZetaSpec13, hq⟩ := translationAut_shift_cocycle t hM hτ hx hθ ht hper hshift h₀ n (fun j => M * l j)
  obtain ⟨k₀, hk₀⟩ := hq l fun j => rfl
  rw [labelOfInt_eq_zero_of_dvd hM (n := fun j => (M : ℤ) * l j) (fun j => dvd_mul_right _ _), hx, one_mul,
    labelOfInt_eq_of_dvd_sub hM (n := n + fun j => (M : ℤ) * l j) (n' := n) (fun j => by simp)] at hZetaSpec13
  rw [hZetaSpec13]
  have e1 : algebraMap AlgebraicNumbers3 E ζ * x (labelOfInt hM n) = x (labelOfInt hM n) ↔ ζ = 1 := by
    constructor
    · intro h
      have h2 : (algebraMap AlgebraicNumbers3 E ζ - 1) * x (labelOfInt hM n) = 0 := by
        rw [sub_mul, h, one_mul, sub_self]
      have h3 := (mul_eq_zero.1 h2).resolve_right (hNonzero _)
      exact (algebraMap AlgebraicNumbers3 E).injective (by rw [map_one]; exact sub_eq_zero.1 h3)
    · rintro rfl
      simp
  have e2 : ζ = 1 ↔ ∃ k : ℤ, q = k := by
    rw [← (algebraMap AlgebraicNumbers3 ℂ).injective.eq_iff, map_one, hζ, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have h3 : (q : ℂ) = k := mul_left_cancel₀ h2 (by linear_combination hk)
      exact ⟨k, by exact_mod_cast h3⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
  rw [e1, e2, hk₀]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - k₀, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + k₀, by push_cast; linarith⟩

theorem exists_theta_level_structure (hM : 0 < M) (hτ : sourceSiegel τ) (hx : x (zeroCharacteristic hM) = 1)
    (hθ : ∀ z, thetaSeries M τ z ≠ 0) (hinj : Function.Injective (remaining_condition τ)) (hDense2 : DenseRange (remaining_condition τ))
    (hcont : ∀ c, Continuous fun z => thetaSeries M τ z c) (hsupp : ∀ c, ∃ z, thetaSeries M τ z c ≠ 0)
    {z₀ : Fin g → ℂ} {baseEval2 : E →ₐ[AlgebraicNumbers3] ℂ} (h₀ : IsScaledThetaEvaluation τ x z₀ baseEval2)
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev → ∀ evalHom15, IsScaledThetaEvaluation τ x z evalHom15 → evalHom15 = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev → ∀ w, IsScaledThetaEvaluation τ x w ev ↔ IsComplexStructure τ M (z - w))
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicNumbers3] ℂ), IsScaledThetaEvaluation τ x z ev →
      IsScaledThetaEvaluation τ x (z + remaining_condition τ q) (ev.comp (t q : E →ₐ[AlgebraicNumbers3] E)))
    (hshift : ThetaShiftCocycle) : ∃ Θ : ThetaGroup E (LevelSquaredLabel g M), HasTwistedApprox τ x Θ := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hNonzero := thetaValue_ne_zero3 t hM hx hθ hDense2 hcont hsupp ht h₀
  have hfix := translationAut_fix_iff_integral t hM hτ hx hθ ht hper hshift h₀ hNonzero
  have hDvdSq : (M : ℤ) ∣ ((M ^ 2 : ℕ) : ℤ) := ⟨M, by push_cast; ring⟩
  have hr : ∀ n : Fin g ⊕ Fin g → ℤ, evalSquaredLabel hM x (fun j => (n j : ZMod (M ^ 2))) = x (labelOfInt hM n) :=
    fun n => congrArg x (labelOfInt_eq_of_dvd_sub hM fun j => hDvdSq.trans (sq_dvd_quotientRep_sub hM n j))
  have hIntegral : ∀ v : Fin g ⊕ Fin g → ℤ, (∀ e : Fin g ⊕ Fin g → ℤ,
      ∃ k : ℤ, symplecticPairing4 (fun j => (v j : ℚ) / M) (fun j => (e j : ℚ)) = k) → ∀ j, (M : ℤ) ∣ v j := by
    intro v hWitness j
    obtain ⟨k, hk⟩ := int_coords_of_integral_pairing _ hWitness j
    rw [div_eq_iff hM'] at hk
    exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
  have hrep : ∀ a ∈ mTorsionSubgroup g M, ∀ j, (M : ℤ) ∣ integerLabelLift2 a j := fun a ha =>
    (mem_mTorsion_iff_dvd hM _).1 (by rw [cast_integer_label_lift hM a]; exact ha)
  refine ⟨⟨translationAut t, mTorsionSubgroup g M, evalSquaredLabel hM x, translationAut_add t hM ht hper huniq h₀, ?_, fun m => hNonzero _, ?_, ?_, ?_,
    ?_⟩, ⟨fun n z ev h => translationAut_value t hM ht hper n h, ?_, ?_⟩⟩
  ·
    intro a ha
    have h1 := ht (fun j => (integerLabelLift2 a j : ℚ) / M) z₀ baseEval2 h₀
    have e : baseEval2.comp (t (fun j => (integerLabelLift2 a j : ℚ) / M) : E →ₐ[AlgebraicNumbers3] E) = baseEval2 := by
      ext y
      exact congrArg baseEval2 (ha y)
    rw [e] at h1
    obtain ⟨k, hk⟩ := (hper z₀ baseEval2 h₀ _).1 h1
    rw [sub_add_cancel_left, ← periodMap_neg2] at hk
    funext j
    have h2 := congrFun (hinj hk) j
    simp only [Pi.neg_apply] at h2
    have h3 : (integerLabelLift2 a j : ℚ) = -((M : ℚ) * M) * k j := by
      have h4 := congrArg (· * (M : ℚ)) h2
      simp only [neg_mul, div_mul_cancel₀ _ hM'] at h4
      linear_combination -h4
    have h5 : integerLabelLift2 a j = -((M : ℤ) * M) * k j := by exact_mod_cast h3
    show a j = 0
    rw [← quotientRep_cast hM a j, h5, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-k j, by push_cast; ring⟩
  ·
    intro m m'
    obtain ⟨q, ζ, hζ, hZetaSpec13, -⟩ :=
      translationAut_shift_cocycle t hM hτ hx hθ ht hper hshift h₀ (integerLabelLift2 m) (integerLabelLift2 m')
    rw [cast_integer_label_lift hM m'] at hZetaSpec13
    have hZetaNeZero : ζ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hζ
      exact Complex.exp_ne_zero _ hζ.symm
    refine ⟨ζ⁻¹, ?_⟩
    show x (labelOfInt hM (integerLabelLift2 (m + m'))) =
      ζ⁻¹ • (x (labelOfInt hM (integerLabelLift2 m')) * translationAut t m' (x (labelOfInt hM (integerLabelLift2 m))))
    rw [hZetaSpec13, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hZetaNeZero, map_one, one_mul]
    exact congrArg x (labelOfInt_eq_of_dvd_sub hM fun j => hDvdSq.trans (sq_dvd_quotientRep_add_sub hM m m' j))
  ·
    intro l hl
    refine ⟨1, ?_⟩
    show algebraMap AlgebraicNumbers3 E 1 = x (labelOfInt hM (integerLabelLift2 l))
    rw [labelOfInt_eq_zero_of_dvd hM (hrep l hl), hx, map_one]
  ·
    intro l hl modularReduction
    have hl₁ : ∀ j, ∃ c, integerLabelLift2 l j = M * c := hrep l hl
    choose u hu using hl₁
    have hl' : (fun j => ((M * u j : ℤ) : ZMod (M ^ 2))) = l := by
      funext j
      rw [← hu j, quotientRep_cast hM]
    have hu' : ∀ j, (M : ℤ) ∣ u j := hIntegral u fun e => by
      have h1 := modularReduction (fun j => (e j : ZMod (M ^ 2)))
      rw [hr e, ← hl'] at h1
      obtain ⟨k, hk⟩ := (hfix e u).1 h1
      rw [symp_div_swap] at hk
      exact ⟨-k, by push_cast; linarith⟩
    rw [← hl']
    funext j
    obtain ⟨w, hw⟩ := hu' j
    show ((M * u j : ℤ) : ZMod (M ^ 2)) = 0
    rw [hw, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨w, by push_cast; ring⟩
  ·
    intro m hm
    rw [← cast_integer_label_lift hM m]
    refine (mem_mTorsion_iff_dvd hM _).2 (hIntegral _ fun e => (hfix (integerLabelLift2 m) e).1 ?_)
    have h1 := hm _ ((mem_mTorsion_iff_dvd hM (fun j => (M : ℤ) * e j)).2 fun j => dvd_mul_right _ _)
    exact h1
  ·
    intro z
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨fun j => M * m j, ?_, (mem_mTorsion_iff_dvd hM _).2 fun j => dvd_mul_right _ _⟩
      congr 1
      funext j
      push_cast
      field_simp
    · rintro ⟨n, rfl, hn⟩
      have hn₁ : ∀ j, ∃ c, n j = M * c := (mem_mTorsion_iff_dvd hM n).1 hn
      choose m hm using hn₁
      refine ⟨m, ?_⟩
      congr 1
      funext j
      rw [hm j]
      push_cast
      field_simp
  ·
    intro l n
    show translationAut t _ (evalSquaredLabel hM x _) = evalSquaredLabel hM x _ ↔ _
    rw [hr n, hfix n l, symp_antisymm]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩

end Field

end ThetaLevelStructureExists

open ThetaLevelStructureExists in
public theorem theta_level_structure_exists_proof : thetaTorsionStep := by
  intro hTop hRepr hVLoc hTE hTS
  unfold ThetaLevelStructureExists forGenericThetaPoints forEvenLevelAlgebraic
  intro inst g M hM τ hE hτ E _ _ x hx
  obtain ⟨hθ, -, -, hDense2, hinj, hTopAux⟩ := hTop g M hM τ hE hτ
  obtain ⟨-, hgen⟩ := hRepr g M hM τ hE hτ E x hx
  obtain ⟨z, ev, hWitness, -⟩ := (dense_of_mem_residual (hgen Unit)).nonempty
  have hPointAux4 := hVLoc g M hM τ hE hτ E x hx
  choose t ht using hTE g M hM τ hE hτ E x hx
  exact exists_theta_level_structure t hM hτ.1 hx.2.1 hθ hinj hDense2 (fun c => (hTopAux c).1.continuous) (fun c => (hTopAux c).2)
    (hWitness ()) (fun z ev h => (hPointAux4 z ev h).1) (fun z ev h => (hPointAux4 z ev h).2.2.1) ht hTS

end ArithmeticCore.AbelianHeights2.Dual
