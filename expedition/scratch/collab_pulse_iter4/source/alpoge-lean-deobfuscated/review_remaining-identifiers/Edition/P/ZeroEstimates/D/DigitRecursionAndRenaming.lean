/- Reading edition
Develops the base-q digit reconstruction recursion, proves its range bounds, congruence
and casting identities, and produces a measure-preserving renaming matching digit
coordinates up to small failure probability.
-/

module
public import P.ZeroEstimates.L.LevelDataAndModularRecursions

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace LevelData
variable (L : LevelData)

private def digitLiftRec (t : ℤ) (y : ∀ k : ℕ, ZMod (L.stepModulus k)) : ℕ → ℤ
  | 0 => t
  | j + 1 => (((((y (L.n - (j + 1))).val : ℕ) : ℤ) + (L.q₀ : ℤ) * digitLiftRec t y j : ℤ) :
      ZMod (L.stepModulus (L.n - (j + 1)))).val

private theorem low_eq_digitLiftRec (top : SampleDomain → ℤ) (ω : SampleDomain) (j : ℕ) :
    L.smallRec top j ω = L.digitLiftRec (top ω) (fun k => L.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [smallRec, digitLiftRec, ih, lift2]

private theorem digitLiftRec_congr (t : ℤ) {y y' : ∀ k : ℕ, ZMod (L.stepModulus k)} {j : ℕ} (hj : j ≤ L.n)
    (h : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m) : L.digitLiftRec t y j = L.digitLiftRec t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [digitLiftRec, ih (by omega) h', h (L.n - (j + 1)) le_rfl (by omega)]

private theorem digitLiftRec_step (t : ℤ) (y : ∀ k : ℕ, ZMod (L.stepModulus k)) {k : ℕ} (hk : k < L.n) :
    L.digitLiftRec t y (L.n - k) =
      (((((y k).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.digitLiftRec t y (L.n - (k + 1)) : ℤ) : ZMod (L.stepModulus k)).val := by
  obtain ⟨j, hj⟩ : ∃ j, L.n - k = j + 1 := ⟨L.n - k - 1, by omega⟩
  have hk' : k = L.n - (j + 1) := by omega
  have hj' : L.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem digitLiftRec_nonneg_lt (t : ℤ) (y : ∀ k : ℕ, ZMod (L.stepModulus k)) {k : ℕ} (hk : k < L.n) :
    0 ≤ L.digitLiftRec t y (L.n - k) ∧ L.digitLiftRec t y (L.n - k) < L.stepModulus k := by
  rw [L.digitLiftRec_step t y hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

private theorem digitLiftRec_cast_eq (t : ℤ) (y : ∀ k : ℕ, ZMod (L.stepModulus k)) {k : ℕ} (hk : k < L.n) :
    ((L.digitLiftRec t y (L.n - k) : ℤ) : ZMod (L.stepModulus k)) =
      y k + (L.q₀ : ZMod (L.stepModulus k)) * ((L.digitLiftRec t y (L.n - (k + 1)) : ℤ) : ZMod (L.stepModulus k)) := by
  rw [L.digitLiftRec_step t y hk]
  push_cast
  simp [ZMod.natCast_zmod_val]

private abbrev prob_mono7 : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

private def jointCoords (ω : SampleDomain) : L.prob_mono7 := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.modulus5 j ω, L.baseCondition3 j ω))

private def extendDigits (x : (k : Fin L.n) → ZMod (L.stepModulus k)) : ∀ k : ℕ, ZMod (L.stepModulus k) :=
  fun k => if h : k < L.n then x ⟨k, h⟩ else 0

private def exists_nondegenerate_small_reduction (t : L.prob_mono7) : L.prob_mono7 :=
  ((fun k : Fin L.n => ((L.digitLiftRec 0 (L.extendDigits t.1) (L.n - k) : ℤ) : ZMod (L.stepModulus k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem digitRemap_injective : Function.Injective L.exists_nondegenerate_small_reduction := by
  rintro ⟨x, z, r, c⟩ ⟨x', z', r', c'⟩ h
  simp only [exists_nondegenerate_small_reduction, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin L.n, L.digitLiftRec 0 (L.extendDigits x) (L.n - k) = L.digitLiftRec 0 (L.extendDigits x') (L.n - k) := by
    intro k
    have e := congrFun hx k
    obtain ⟨h0, h1⟩ := L.digitLiftRec_nonneg_lt 0 (L.extendDigits x) k.2
    obtain ⟨hSmallNonneg2, hDistConeLe⟩ := L.digitLiftRec_nonneg_lt 0 (L.extendDigits x') k.2
    rw [ZMod.intCast_eq_intCast_iff'] at e
    rwa [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt hSmallNonneg2 hDistConeLe] at e
  have hReverseIndexEq : ∀ k : Fin L.n,
      L.digitLiftRec 0 (L.extendDigits x) (L.n - (k + 1)) = L.digitLiftRec 0 (L.extendDigits x') (L.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < L.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : L.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [L.digitLiftRec_cast_eq 0 (L.extendDigits x) k.2, L.digitLiftRec_cast_eq 0 (L.extendDigits x') k.2, hReverseIndexEq k] at e
  have e' := add_right_cancel e
  simpa [extendDigits, k.2] using e'

private theorem small_succ_rec (top : SampleDomain → ℤ) {i : ℕ} (hi : i < L.n) (ω : SampleDomain) :
    L.small top i ω =
      (((((L.X i ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small top (i + 1) ω : ℤ) : ZMod (L.stepModulus i)).val := by
  simp only [small, L.low_eq_digitLiftRec]
  exact L.digitLiftRec_step (top ω) (fun k => L.X k ω) hi

private theorem small_nonneg_lt (top : SampleDomain → ℤ) {i : ℕ} (hi : i < L.n) (ω : SampleDomain) :
    0 ≤ L.small top i ω ∧ L.small top i ω < L.stepModulus i := by
  simp only [small, L.low_eq_digitLiftRec]
  exact L.digitLiftRec_nonneg_lt _ _ hi

private theorem small_top_eq (top : SampleDomain → ℤ) (ω : SampleDomain) : L.small top L.n ω = top ω := by
  simp [small, smallRec]

private theorem small_shift_add_top_eq (ω : SampleDomain) : ∀ d k, L.n - k = d → k ≤ L.n →
    (∀ i, k ≤ i → i < L.n →
      L.small (lift2 L.R) i ω = lift2 (L.X i) ω + (L.q₀ : ℤ) * L.small (lift2 L.R) (i + 1) ω) →
    L.small (fun _ => 0) k ω + (L.q₀ : ℤ) ^ (L.n - k) * lift2 L.R ω = L.small (lift2 L.R) k ω ∧
      0 ≤ L.small (fun _ => 0) k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have hUpper13 : k = L.n := by omega
    subst hUpper13
    simp [small_top_eq]
  | succ d ih =>
    intro k hd hk hno
    have hUpper13 : k < L.n := by omega
    obtain ⟨h1, h2⟩ := ih (k + 1) (by omega) (by omega) (fun i hi1 hiLtN => hno i (by omega) hiLtN)
    have hw := hno k le_rfl hUpper13
    obtain ⟨-, hSmallUpper⟩ := L.small_nonneg_lt (lift2 L.R) hUpper13 ω
    have hR : 0 ≤ lift2 L.R ω := by unfold lift2; positivity
    have hPowSplit : (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) * (L.q₀ : ℤ) ^ (L.n - (k + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have ha0 : 0 ≤ (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) h2)
    have hSmallExpansion : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω +
        (L.q₀ : ℤ) ^ (L.n - k) * lift2 L.R ω = L.small (lift2 L.R) k ω := by
      rw [hw, hPowSplit, ← h1]
      simp only [lift2]
      ring
    have hq : 0 ≤ (L.q₀ : ℤ) ^ (L.n - k) * lift2 L.R ω := mul_nonneg (by positivity) hR
    have halt : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω < L.stepModulus k := by
      linarith
    have hs0 : L.small (fun _ => 0) k ω =
        (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω := by
      rw [L.small_succ_rec _ hUpper13, ZMod.val_intCast, Int.emod_eq_of_lt ha0 halt]
    rw [hs0]
    exact ⟨hSmallExpansion, ha0⟩

private theorem base_mul_le_topModulus {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem FullSpace (s : Finset ℕ) (A : ℕ → SampleDomain → Prop) :
    prob (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, prob (A i) := by
  unfold prob
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem q_mul_modulus_succ_le {i : ℕ} (hi : i + 1 < L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.stepModulus (i + 1) : ℕ) : ℝ) * ((L.u : ℕ) : ℝ) ≤ ((L.stepModulus i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [stepModulus, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  obtain ⟨t, ht⟩ : ∃ t, L.n - i - 1 = t + 1 := ⟨L.n - i - 2, by omega⟩
  have ht' : L.n - (i + 1) - 1 = t := by omega
  rw [ht, ht']
  nlinarith [L.hOneLeB10]

private theorem normalizeFirst {i : ℕ} (hi : i + 1 = L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ * ((L.u : ℕ) : ℝ) ≤ ((L.stepModulus i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [stepModulus, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  have h0 : L.n - i - 1 = 0 := by omega
  rw [h0]
  nlinarith [L.hb0Large, L.hOneLeB10]

private theorem small_eq_shift_lift {i : ℕ} (hi : i < L.n) (ω : SampleDomain) :
    L.small (lift2 L.R) i ω = lift2 (shift2 (L.X i) (fun ω => (L.q₀ : ℤ) * L.small (lift2 L.R) (i + 1) ω)) ω := by
  rw [L.small_succ_rec _ hi]
  simp only [lift2, shift2]
  congr 2
  push_cast
  simp [ZMod.natCast_zmod_val]

private theorem prob_small_ne_step_le {i : ℕ} (hi : i < L.n) :
    prob (fun ω => L.small (lift2 L.R) i ω ≠ lift2 (L.X i) ω + (L.q₀ : ℤ) * L.small (lift2 L.R) (i + 1) ω) ≤
      1 / ((L.u : ℕ) : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin L.n)
      (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))).prodCongr
      (Equiv.refl (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))).trans (Equiv.prodAssoc _ _ _)
  have hPairNondegenerate : Uniform2 fun ω => e (L.jointCoords ω) := Locality.nondegenerate_comp_equiv L.exists_uniform_multiplier_of_lifts e
  obtain ⟨hFstNondegenerate, -, hind⟩ :=
    (nondegenerate_pair_iff (E := fun ω => (e (L.jointCoords ω)).1) (E' := fun ω => (e (L.jointCoords ω)).2)).mp hPairNondegenerate
  set V : SampleDomain → ℤ := fun ω => (L.q₀ : ℤ) * L.small (lift2 L.R) (i + 1) ω with hV
  have hF : determinedBy V (fun ω => (e (L.jointCoords ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : L.R ω = L.R ω' := h2
    simp only [hV]
    congr 1
    simp only [small, L.low_eq_digitLiftRec]
    rw [show lift2 L.R ω = lift2 L.R ω' by simp only [lift2, hR]]
    apply L.digitLiftRec_congr _ (by omega)
    intro m hm1 hOneLeMSq
    exact congrFun h1 ⟨⟨m, hOneLeMSq⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have hXNondegenerate : Uniform2 (L.X i) := hFstNondegenerate
  have hXIndepV : Indep (L.X i) V := hind.mono (fun _ _ h => h) hF
  have hpos : (0 : ℝ) < ((L.stepModulus i : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have hu : (0 : ℝ) < ((L.u : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have hRecurrenceFailureEq : (fun ω => L.small (lift2 L.R) i ω ≠ lift2 (L.X i) ω + (L.q₀ : ℤ) * L.small (lift2 L.R) (i + 1) ω) =
      fun ω => lift2 (shift2 (L.X i) V) ω ≠ lift2 (L.X i) ω + V ω := by
    funext ω
    rw [L.small_eq_shift_lift hi ω]
  rw [hRecurrenceFailureEq]
  rcases Nat.lt_or_ge (i + 1) L.n with hlt | hSumLe23
  · have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.stepModulus (i + 1) : ℕ) : ℝ) := by
      intro ω
      obtain ⟨h0, h1⟩ := L.small_nonneg_lt (lift2 L.R) hlt ω
      have hSmallNonneg2 : (0 : ℝ) ≤ (L.small (lift2 L.R) (i + 1) ω : ℝ) := by exact_mod_cast h0
      have hDistConeLe : (L.small (lift2 L.R) (i + 1) ω : ℝ) ≤ ((L.stepModulus (i + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
      simp only [hV]
      push_cast at hDistConeLe ⊢
      rw [abs_of_nonneg (mul_nonneg (by positivity) hSmallNonneg2)]
      exact mul_le_mul_of_nonneg_left hDistConeLe (by positivity)
    refine (shift_wraparound_prob_le hXNondegenerate hXIndepV hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.q_mul_modulus_succ_le hlt
  · have hSuccEqN : i + 1 = L.n := by omega
    have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      intro ω
      simp only [hV]
      rw [hSuccEqN, L.small_top_eq]
      have h0 : (0 : ℝ) ≤ (lift2 L.R ω : ℝ) := by unfold lift2; positivity
      have h1 : (lift2 L.R ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
        unfold lift2
        have := ZMod.val_lt (L.R ω)
        exact_mod_cast this.le
      push_cast
      rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (shift_wraparound_prob_le hXNondegenerate hXIndepV hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.normalizeFirst hSuccEqN

theorem exists_renaming_small_digits : ∃ γ : RenamingGroup,
    (∀ k < L.n, rename2 γ (L.X k) = project2 (L.stepModulus k) (L.small (fun _ => 0) k)) ∧ rename2 γ L.R = L.R ∧
      rename2 γ L.Z = L.Z ∧ (∀ j < L.N, rename2 γ (L.modulus5 j) = L.modulus5 j ∧ rename2 γ (L.baseCondition3 j) = L.baseCondition3 j) ∧
      ∀ k < L.n, prob (fun ω => lift2 (rename2 γ (shift2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift2 L.R ω)) ω ≠
        L.small (lift2 L.R) k ω) ≤ L.n / (L.u : ℝ) := by
  classical
  let e : L.prob_mono7 ≃ L.prob_mono7 := Equiv.ofBijective L.exists_nondegenerate_small_reduction L.digitRemap_injective.bijective_of_finite
  have hU : Uniform2 fun ω => e (L.jointCoords ω) := Locality.nondegenerate_comp_equiv L.exists_uniform_multiplier_of_lifts e
  obtain ⟨γ, hγ⟩ := conj' L.exists_uniform_multiplier_of_lifts.1 hU.1 (Locality.same_law_of_nondegenerate L.exists_uniform_multiplier_of_lifts hU)
  have hc : ∀ ω, L.jointCoords (γ.1.symm ω) = L.exists_nondegenerate_small_reduction (L.jointCoords ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < L.n, rename2 γ (L.X k) = project2 (L.stepModulus k) (L.small (fun _ => 0) k) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : L.prob_mono7 => t.1 ⟨k, hk⟩) (hc ω)
    change L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.stepModulus k))
    refine h1.trans ?_
    change ((L.digitLiftRec 0 (L.extendDigits (fun k : Fin L.n => L.X k ω)) (L.n - k) : ℤ) : ZMod (L.stepModulus k)) = _
    congr 1
    simp only [small, L.low_eq_digitLiftRec]
    exact L.digitLiftRec_congr 0 (by omega) (fun m _ hOneLeMSq => by simp [extendDigits, hOneLeMSq])
  have hR : rename2 γ L.R = L.R := funext fun ω => congrArg (fun t : L.prob_mono7 => t.2.2.1) (hc ω)
  have hRenameZ : rename2 γ L.Z = L.Z := funext fun ω => congrArg (fun t : L.prob_mono7 => t.2.1) (hc ω)
  have hcop : ∀ j < L.N, rename2 γ (L.modulus5 j) = L.modulus5 j ∧ rename2 γ (L.baseCondition3 j) = L.baseCondition3 j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : L.prob_mono7 => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : L.prob_mono7 => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, hRenameZ, hcop, ?_⟩
  intro k hk
  have hSmallRecursion : ∀ ω, (∀ i, k ≤ i → i < L.n →
      L.small (lift2 L.R) i ω = lift2 (L.X i) ω + (L.q₀ : ℤ) * L.small (lift2 L.R) (i + 1) ω) →
      lift2 (rename2 γ (shift2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift2 L.R ω)) ω = L.small (lift2 L.R) k ω := by
    intro ω hno
    obtain ⟨h1, -⟩ := L.small_shift_add_top_eq ω (L.n - k) k rfl hk.le hno
    have hXInvEqSmall : L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.stepModulus k)) :=
      congrFun (hX k hk) ω
    have hRInvEq : L.R (γ.1.symm ω) = L.R ω := congrFun hR ω
    obtain ⟨hSmallLower, hSmallUpper2⟩ := L.small_nonneg_lt (lift2 L.R) hk ω
    change ((((L.X k (γ.1.symm ω) +
      (((L.q₀ : ℤ) ^ (L.n - k) * lift2 L.R (γ.1.symm ω) : ℤ) : ZMod (L.stepModulus k))).val : ℕ) : ℤ)) = _
    rw [hXInvEqSmall, show lift2 L.R (γ.1.symm ω) = lift2 L.R ω by simp only [lift2, hRInvEq], ← Int.cast_add, h1,
      ZMod.val_intCast, Int.emod_eq_of_lt hSmallLower hSmallUpper2]
  calc prob (fun ω => lift2 (rename2 γ (shift2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift2 L.R ω)) ω ≠
        L.small (lift2 L.R) k ω)
      ≤ prob (fun ω => ∃ i ∈ Finset.Ico k L.n,
          L.small (lift2 L.R) i ω ≠ lift2 (L.X i) ω + (L.q₀ : ℤ) * L.small (lift2 L.R) (i + 1) ω) := by
        apply base_mul_le_topModulus
        intro ω hω
        by_contra hno
        push_neg at hno
        exact hω (hSmallRecursion ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k L.n, prob (fun ω =>
          L.small (lift2 L.R) i ω ≠ lift2 (L.X i) ω + (L.q₀ : ℤ) * L.small (lift2 L.R) (i + 1) ω) :=
        FullSpace _ _
    _ ≤ ∑ i ∈ Finset.Ico k L.n, 1 / ((L.u : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i hi => L.prob_small_ne_step_le (Finset.mem_Ico.mp hi).2
    _ ≤ L.n / (L.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le _ _

end LevelData
end ZeroEstimates
