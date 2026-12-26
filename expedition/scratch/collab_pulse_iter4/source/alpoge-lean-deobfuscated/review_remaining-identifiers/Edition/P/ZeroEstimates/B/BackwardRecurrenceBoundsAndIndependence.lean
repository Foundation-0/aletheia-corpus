/- Reading edition
Establishes backward-recurrence, divisibility, and coordinate-range identities for paired
modular sequences, proves that each step is determined by tail variables, and derives
nondegeneracy and independence of each input from subsequent states.
-/

module
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace ChainGluingData
namespace RecurrenceIndependence
variable {b : Module.Basis D ℤ (𝓞 L)}

theorem repr_natCast_mul (s : ℕ) (t : 𝓞 L) (j : D) : b.repr ((s : 𝓞 L) * t) j = s * b.repr t j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem repr_equivFun_symm (f : D → ℤ) (j : D) : b.repr (b.equivFun.symm f) j = f j := by
  simpa [Module.Basis.equivFun_apply] using congrFun (b.equivFun.apply_symm_apply f) j

theorem integerLift_coordReduce_of_repr_lt {q : ℕ} [NeZero q] {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) :
    lift2 b (coordReduce b q t) = t := by
  apply b.repr.injective
  ext j
  rw [repr_integerLift b]
  simp only [coordReduce]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem coordReduce_integerLift_apply {q m : ℕ} (x : ResidueVector D q) (j : D) :
    coordReduce b m (lift2 b x) j = (((x j).val : ℕ) : ZMod m) := by
  simp only [coordReduce]
  rw [repr_integerLift b, Int.cast_natCast]

variable {c : ℝ} (G : ChainGluingData b c)

theorem digit_top_eq_integerLift_Z (ω : SampleDomain) : G.largeRecursionAtLevel G.n ω = lift2 b (G.Z ω) := by
  simp [ChainGluingData.largeRecursionAtLevel, ChainGluingData.largeRec]

theorem digit_eq_integerLift_coordReduce {k : ℕ} (hk : k < G.n) (ω : SampleDomain) :
    G.largeRecursionAtLevel k ω = lift2 b (coordReduce b (G.M k) (lift2 b (G.X k ω) + (G.s : 𝓞 L) * G.largeRecursionAtLevel (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [ChainGluingData.largeRecursionAtLevel, h, ChainGluingData.largeRec]
  rw [h']

theorem small_top_eq_top (top : SampleDomain → 𝓞 L) : G.small top G.n = top := by
  simp [ChainGluingData.small, ChainGluingData.descendFromTop]

theorem small_eq_integerLift_coordReduce_step (top : SampleDomain → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : SampleDomain) :
    G.small top k ω = lift2 b (coordReduce b (G.stepModulus k) (lift2 b (G.X k ω) + G.π k * G.small top (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [ChainGluingData.small, h, ChainGluingData.descendFromTop]
  rw [h']

theorem M_n_eq_B0 : G.M G.n = G.B₀ := by
  simp [ChainGluingData.M]

theorem modulus_eq_step_mul_succ_of_lt {k : ℕ} (hk : k < G.n) : G.M k = G.s * G.M (k + 1) := by
  simp only [ChainGluingData.M, ChainGluingData.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k = G.n - (k + 1) + 1 := by omega
  rw [this]
  ring_nf

theorem topModulus_eq_mul_succ (k : ℕ) : G.stepModulus k = G.u * G.M (k + 1) := by
  simp only [ChainGluingData.stepModulus, ChainGluingData.M, ChainGluingData.u]
  rw [← mul_assoc, ← pow_add, Nat.sub_sub]

theorem smallMod_step {k : ℕ} (hk : k + 1 < G.n) : G.stepModulus k = G.s * G.stepModulus (k + 1) := by
  simp only [ChainGluingData.stepModulus, ChainGluingData.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k - 1 = G.n - (k + 1) - 1 + 1 := by omega
  rw [this]
  ring_nf

theorem smallMod_last {k : ℕ} (hk : k + 1 = G.n) : G.stepModulus k = G.u * G.B₀ := by
  simp only [ChainGluingData.stepModulus, ChainGluingData.u]
  rw [show G.n - k - 1 = 0 by omega]
  simp

theorem s_eq_base_factor_mul_q0 : G.s = G.u * G.u := by
  simp only [ChainGluingData.s, ChainGluingData.u]
  ring

theorem u_dvd_M (k : ℕ) : G.u ∣ G.M k := Dvd.dvd.mul_left G.hQZeroPowDvdBZero _

theorem step_dvd_topModulus (k : ℕ) : G.s ∣ G.stepModulus k := by
  rw [topModulus_eq_mul_succ G k, s_eq_base_factor_mul_q0 G]
  exact mul_dvd_mul_left _ (u_dvd_M G _)

theorem u_pos : 0 < G.u := pow_pos G.q₀.2.pos _

theorem step_pos : 0 < G.s := pow_pos G.q₀.2.pos _

theorem repr_digit_mem_range {k : ℕ} (hk : k ≤ G.n) (ω : SampleDomain) (j : D) :
    0 ≤ b.repr (G.largeRecursionAtLevel k ω) j ∧ b.repr (G.largeRecursionAtLevel k ω) j < G.M k := by
  rcases Nat.lt_or_ge k G.n with h | h
  · rw [digit_eq_integerLift_coordReduce G h ω, repr_integerLift b]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = G.n := le_antisymm hk h
    subst hk'
    rw [digit_top_eq_integerLift_Z G ω, repr_integerLift b, M_n_eq_B0 G]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem integerLift_coordReduce_iter {k : ℕ} (hk : k ≤ G.n) (ω : SampleDomain) : lift2 b (coordReduce b (G.M k) (G.largeRecursionAtLevel k ω)) = G.largeRecursionAtLevel k ω :=
  integerLift_coordReduce_of_repr_lt fun j => repr_digit_mem_range G hk ω j

theorem repr_iter_eq_coordReduce_val {k : ℕ} (hk : k ≤ G.n) (ω : SampleDomain) (j : D) :
    b.repr (G.largeRecursionAtLevel k ω) j = ((coordReduce b (G.M k) (G.largeRecursionAtLevel k ω) j).val : ℤ) := by
  conv_lhs => rw [← integerLift_coordReduce_iter G hk ω]
  rw [repr_integerLift b]

theorem repr_small_mem_range (top : SampleDomain → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : SampleDomain) (j : D) :
    0 ≤ b.repr (G.small top k ω) j ∧ b.repr (G.small top k ω) j < G.stepModulus k := by
  rw [small_eq_integerLift_coordReduce_step G top hk ω, repr_integerLift b]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem largeRec_congr_of_tail {j : ℕ} (hj : j ≤ G.n) {ω ω' : SampleDomain}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (hDataZ : G.Z ω = G.Z ω') :
    G.largeRec j ω = G.largeRec j ω' := by
  induction j with
  | zero => simp [ChainGluingData.largeRec, hDataZ]
  | succ j ih =>
    simp only [ChainGluingData.largeRec]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem descendFromTop_congr_of_tail (top : SampleDomain → 𝓞 L) {j : ℕ} (hj : j ≤ G.n) {ω ω' : SampleDomain}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (ht : top ω = top ω') :
    G.descendFromTop top j ω = G.descendFromTop top j ω' := by
  induction j with
  | zero => simp [ChainGluingData.descendFromTop, ht]
  | succ j ih =>
    simp only [ChainGluingData.descendFromTop]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem digit_determinedBy_tail {k : ℕ} (hk : k ≤ G.n) :
    determinedBy (G.largeRecursionAtLevel k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  exact largeRec_congr_of_tail G (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem small_determinedBy_tail (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    determinedBy (G.small (G.scaledTop c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hR : G.R ω = G.R ω' := congrArg Prod.snd h
  refine descendFromTop_congr_of_tail G _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [ChainGluingData.scaledTop, hR]

def erase2 {k : ℕ} (hk : k < G.n) :=
  fun ω : SampleDomain => ((fun j : {j : Fin G.n // j ≠ ⟨k, hk⟩} => G.X j ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.modulus5 j ω, G.baseCondition3 j ω))

theorem nondegenerate_pair_X_erase {k : ℕ} (hk : k < G.n) : Uniform2 (pair2 (G.X k) (erase2 G hk)) := by
  have h := Locality.nondegenerate_comp_equiv G.exists_uniform_multiplier_of_lifts
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n) fun j : Fin G.n =>
      ResidueVector D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (j : ℕ) - 1)) * G.B₀)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem nondegenerate_coord6 {k : ℕ} (hk : k < G.n) : Uniform2 (G.X k) := (nondegenerate_pair_iff.1 (nondegenerate_pair_X_erase G hk)).1

theorem indep_X_erase {k : ℕ} (hk : k < G.n) : Indep (G.X k) (erase2 G hk) :=
  (nondegenerate_pair_iff.1 (nondegenerate_pair_X_erase G hk)).2.2

theorem nondegenerate_z : Uniform2 G.Z :=
  Locality.nondegenerate_fst_of_pair (nondegenerate_pair_iff.1 G.exists_uniform_multiplier_of_lifts).2.1

theorem nondegenerate_R2 : Uniform2 G.R :=
  Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair (nondegenerate_pair_iff.1 G.exists_uniform_multiplier_of_lifts).2.1)

theorem modulus_eq_step_mul_succ {Γ Δ Θ : Type} {A : SampleDomain → Γ} {B : SampleDomain → Δ} {C : SampleDomain → Θ} (h : determinedBy A B) (h' : determinedBy B C) :
    determinedBy A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem tail_determinedBy_erase_fst {k : ℕ} (hk : k < G.n) :
    determinedBy (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.Z ω)) (erase2 G hk) := by
  intro ω ω' h
  simp only [erase2, Prod.mk.injEq] at h
  obtain ⟨hX, hDataZ, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hDataZ
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem tail_determinedBy_erase {k : ℕ} (hk : k < G.n) :
    determinedBy (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.R ω)) (erase2 G hk) := by
  intro ω ω' h
  simp only [erase2, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem indep_X_coordReduce_digit_succ {k : ℕ} (hk : k < G.n) :
    Indep (G.X k) (fun ω => coordReduce b (G.M (k + 1)) (G.largeRecursionAtLevel (k + 1) ω)) :=
  (indep_X_erase G hk).mono (Locality.factors_through_self _)
    (modulus_eq_step_mul_succ (Locality.determined_comp (G.largeRecursionAtLevel (k + 1)) (coordReduce b (G.M (k + 1))))
      (modulus_eq_step_mul_succ (digit_determinedBy_tail G (by omega)) (tail_determinedBy_erase_fst G hk)))

theorem indep_X_small_succ (c₀ : ℤ) {k : ℕ} (hk : k < G.n) : Indep (G.X k) (G.small (G.scaledTop c₀) (k + 1)) :=
  (indep_X_erase G hk).mono (Locality.factors_through_self _)
    (modulus_eq_step_mul_succ (small_determinedBy_tail G c₀ (by omega)) (tail_determinedBy_erase G hk))

end RecurrenceIndependence
end ChainGluingData
end ZeroEstimates.Field
