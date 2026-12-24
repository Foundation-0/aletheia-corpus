/- Reading edition
Constructs renamings that shift modular digits and uses bounds on wraparound probabilities
to approximate renamed integer quotients by jointly nondegenerate residue variables.
-/

module
public import P.ZeroEstimates.L.LevelDataAndModularRecursions
public import P.ZeroEstimates.R.RecursiveLevelDigitExpansion
public import P.ZeroEstimates.L.LevelEndpointNondegeneracy

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace LevelData
variable (L : LevelData)

theorem event_measure_mono {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact MeasureTheory.measureReal_mono fun ω hω => h ω hω

theorem measure_finset_exists_le_sum (s : Finset ℕ) (A : ℕ → SampleDomain → Prop) :
    prob (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, prob (A k) := by
  unfold prob
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem emod_mul_ediv_eq_ediv_emod (a : ℤ) {c d : ℤ} (hc : 0 < c) (hd : 0 < d) : a % (c * d) / c = a / c % d := by
  conv_rhs => rw [← Int.mul_ediv_add_emod a (c * d)]
  rw [show c * d * (a / (c * d)) + a % (c * d) = a % (c * d) + c * (d * (a / (c * d))) by ring,
    Int.add_mul_ediv_left _ _ hc.ne', Int.add_mul_emod_self_left]
  have h0 : 0 ≤ a % (c * d) / c := Int.ediv_nonneg (Int.emod_nonneg _ (mul_pos hc hd).ne') hc.le
  have h1 : a % (c * d) / c < d := by
    apply Int.ediv_lt_of_lt_mul hc
    have := Int.emod_lt_of_pos a (mul_pos hc hd)
    linarith [mul_comm c d]
  exact (Int.emod_eq_of_lt h0 h1).symm

theorem rename_quotient_eq_lift {j : ℕ} (hj : j < L.N) : ∃ g : RenamingGroup,
    (∀ k < L.n, rename2 g (L.X k) = shift2 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift2 (L.modulus5 j) ω)) ∧
      rename2 g L.Z = L.baseCondition3 j := by
  let V' : SampleDomain → L.DigitSpace × L.BaseResidue := fun ω =>
    ((fun k : Fin L.n => shift2 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift2 (L.modulus5 j) ω) ω), L.baseCondition3 j ω)
  have hV := L.nondegenerate_pair_X_Z
  have hV' : Uniform2 V' := by
    obtain ⟨hE, -, hi⟩ := nondegenerate_pair_iff.mp (L.nondegenerate_triple_X_Zj_Rj hj)
    have := (Indep.shearMatrix hE hi fun r : L.AuxResidue => Equiv.addRight
      ((fun k : Fin L.n => (((L.q₀ : ℤ) ^ (L.n - k) * (r.val : ℤ) : ℤ) :
        ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))), (0 : L.BaseResidue))).1
    convert this using 1
    funext ω
    refine Prod.ext ?_ ?_
    · rfl
    · exact (add_zero _).symm
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (Locality.same_law_of_nondegenerate hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

def V (j k : ℕ) : SampleDomain → ℤ := fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift2 (L.modulus5 j) ω

theorem s_eq_base_factor_mul_q0 : (L.s : ℤ) = (L.boundedStep_sum : ℤ) * (L.q₀ : ℤ) := by
  have := L.hOneLeB10
  simp only [s, boundedStep_sum]
  push_cast
  rw [← pow_succ]
  congr 1
  omega

theorem s_pow_mul_q_pow_eq_q_pow_mul_factor {k : ℕ} (hk : k ≤ L.n) :
    (L.s : ℤ) ^ k * (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) ^ L.n * (L.boundedStep_sum : ℤ) ^ k := by
  rw [L.s_eq_base_factor_mul_q0, mul_pow, mul_assoc, ← pow_add, show k + (L.n - k) = L.n by omega]
  ring

theorem M_zero_eq_q_pow_mul_quotient_modulus : (L.M 0 : ℤ) = (L.q₀ : ℤ) ^ L.n * (L.packedModulus : ℤ) := by
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.hOneLeB10; omega)
  have he : 2 * L.b * (L.n - 0) + L.b₀ = L.n + (2 * L.b * L.n + L.b₀ - L.n) := by
    rw [Nat.sub_zero]
    omega
  simp only [M, packedModulus]
  rw [he, pow_add]
  push_cast
  ring

theorem toFullSpace2 {j : ℕ} {g : RenamingGroup} (hg : (∀ k < L.n, rename2 g (L.X k) = shift2 (L.X k) (L.V j k)) ∧ rename2 g L.Z = L.baseCondition3 j)
    (ω : SampleDomain) (hω : ∀ k ∈ Finset.range L.n, lift2 (shift2 (L.X k) (L.V j k)) ω = lift2 (L.X k) ω + L.V j k ω) :
    rename2 g (fun ω => L.largeRecursionAtLevel 0 ω / (L.q₀ : ℤ) ^ L.n) ω = lift2 (L.packedResidue j) ω := by
  have hQZeroIntPos : (0 : ℤ) < (L.q₀ : ℤ) := by exact_mod_cast L.q₀.2.pos
  have hX : ∀ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lift2 (L.X k) (g.1.symm ω) =
      (L.s : ℤ) ^ k * lift2 (L.X k) ω + (L.q₀ : ℤ) ^ L.n * ((L.boundedStep_sum : ℤ) ^ k * lift2 (L.modulus5 j) ω) := by
    intro k hk
    have h1 := congrFun (hg.1 k (Finset.mem_range.mp hk)) ω
    have h2 : lift2 (L.X k) (g.1.symm ω) = lift2 (shift2 (L.X k) (L.V j k)) ω := by
      simp only [lift2]
      rw [← h1]
      rfl
    rw [h2, hω k hk]
    simp only [V]
    rw [mul_add, ← mul_assoc, L.s_pow_mul_q_pow_eq_q_pow_mul_factor (Finset.mem_range.mp hk).le]
    ring
  have hLiftSymmEq : lift2 L.Z (g.1.symm ω) = lift2 (L.baseCondition3 j) ω := by
    have h1 := congrFun hg.2 ω
    simp only [lift2]
    rw [← h1]
    rfl
  show L.largeRecursionAtLevel 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n = _
  have hsum : ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lift2 (L.X k) (g.1.symm ω) +
      (L.s : ℤ) ^ L.n * lift2 L.Z (g.1.symm ω) =
      ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lift2 (L.X k) ω +
        (L.q₀ : ℤ) ^ L.n * (L.ρ * lift2 (L.modulus5 j) ω + (L.boundedStep_sum : ℤ) ^ L.n * lift2 (L.baseCondition3 j) ω) := by
    rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hLiftSymmEq]
    have hs := L.s_pow_mul_q_pow_eq_q_pow_mul_factor (le_refl L.n)
    rw [Nat.sub_self, pow_zero, mul_one] at hs
    rw [hs]
    simp only [ρ]
    ring
  set W := ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lift2 (L.X k) ω with hCast2
  have hConjugationPos : (0 : ℤ) < (L.packedModulus : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L.packedModulus)
  have lhs : L.largeRecursionAtLevel 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * lift2 (L.modulus5 j) ω + (L.boundedStep_sum : ℤ) ^ L.n * lift2 (L.baseCondition3 j) ω)) % (L.packedModulus : ℤ) := by
    rw [L.level_zero_eq_digit_sum_mod, hsum, L.M_zero_eq_q_pow_mul_quotient_modulus, emod_mul_ediv_eq_ediv_emod _ (pow_pos hQZeroIntPos _) hConjugationPos,
      Int.add_mul_ediv_left _ _ (pow_pos hQZeroIntPos _).ne']
  have hW : L.unpackDigits (L.stepUnit ω) = W / (L.q₀ : ℤ) ^ L.n := by
    unfold unpackDigits
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (L.s : ℤ) ^ i * lift2 (L.X i) ω) L.n
  have rhs : lift2 (L.packedResidue j) ω =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * lift2 (L.modulus5 j) ω + (L.boundedStep_sum : ℤ) ^ L.n * lift2 (L.baseCondition3 j) ω)) % (L.packedModulus : ℤ) := by
    show (((L.packedResidue j ω).val : ℕ) : ℤ) = _
    rw [show L.packedResidue j ω = ((L.unpackDigits (L.stepUnit ω) + L.ρ * lift2 (L.modulus5 j) ω + (L.boundedStep_sum : ℤ) ^ L.n * lift2 (L.baseCondition3 j) ω : ℤ) :
      ZMod L.packedModulus) from rfl, ZMod.val_intCast, hW, add_assoc]
  exact lhs.trans rhs.symm

theorem digit_shift_wrap_measure_le {j k : ℕ} (hj : j < L.N) (hk : k < L.n) :
    prob (fun ω => lift2 (shift2 (L.X k) (L.V j k)) ω ≠ lift2 (L.X k) ω + L.V j k ω) ≤ 1 / (L.u : ℝ) := by
  obtain ⟨hXNondegenerate, -, hi⟩ := nondegenerate_pair_iff.mp L.nondegenerate_pair_X_endpoints
  have hU : Uniform2 (L.X k) := (nondegenerate_family_iff.mp hXNondegenerate).1 ⟨k, hk⟩
  have hI : Indep (L.X k) (L.V j k) := hi.mono (fun ω ω' h => congrFun h ⟨k, hk⟩) fun ω ω' h => by
    have := congrFun h ⟨j, hj⟩
    simp only [toAuxResidueFamily2, Prod.mk.injEq] at this
    simp only [V, lift2, this.1]
  have hOneLeQZero : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  have hQZeroRealPos : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) := by linarith
  have hb : ∀ ω, |((L.V j k ω : ℤ) : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) ^ (L.n - k) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
    intro ω
    have h := integer_lift_bounds (L.modulus5 j) ω
    have h0 : (0 : ℝ) ≤ (lift2 (L.modulus5 j) ω : ℝ) := by exact_mod_cast h.1
    have h1 : (lift2 (L.modulus5 j) ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by exact_mod_cast h.2.le
    simp only [V]
    push_cast
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hQZeroRealPos.le _) h0)]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hQZeroRealPos.le _)
  refine (shift_wraparound_prob_le hU hI hb).trans ?_
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.hOneLeB10; omega)
  have h3 := L.hb0Large
  rw [div_le_div_iff₀ (by push_cast; exact pow_pos hQZeroRealPos _) (by push_cast; exact pow_pos hQZeroRealPos _), one_mul]
  push_cast
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ hOneLeQZero (by omega)

theorem renamed_quotient_mismatch_measure_le {j : ℕ} (hj : j < L.N) {g : RenamingGroup}
    (hg : (∀ k < L.n, rename2 g (L.X k) = shift2 (L.X k) (L.V j k)) ∧ rename2 g L.Z = L.baseCondition3 j) :
    prob (fun ω => rename2 g (fun ω => L.largeRecursionAtLevel 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lift2 (L.packedResidue j) ω) ≤
      ((L.n : ℝ) + 2) / L.u := by
  have h1 : prob (fun ω => rename2 g (fun ω => L.largeRecursionAtLevel 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lift2 (L.packedResidue j) ω) ≤
      prob (fun ω => ∃ k ∈ Finset.range L.n, lift2 (shift2 (L.X k) (L.V j k)) ω ≠ lift2 (L.X k) ω + L.V j k ω) := by
    refine event_measure_mono fun ω hOmega => ?_
    by_contra hno
    push_neg at hno
    exact hOmega (L.toFullSpace2 hg ω hno)
  refine h1.trans ((measure_finset_exists_le_sum _ _).trans ?_)
  calc ∑ k ∈ Finset.range L.n, prob (fun ω => lift2 (shift2 (L.X k) (L.V j k)) ω ≠ lift2 (L.X k) ω + L.V j k ω)
      ≤ ∑ _k ∈ Finset.range L.n, 1 / (L.u : ℝ) :=
        Finset.sum_le_sum fun k hk => L.digit_shift_wrap_measure_le hj (Finset.mem_range.mp hk)
    _ = (L.n : ℝ) / L.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((L.n : ℝ) + 2) / L.u := by gcongr <;> linarith

theorem exists_disjoint_support_swaps : ∃ (g : ℕ → RenamingGroup) (Y : ℕ → SampleDomain → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n))),
    (∀ j < L.N, (∀ k < L.n, rename2 (g j) (L.X k) =
        shift2 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift2 (L.modulus5 j) ω)) ∧ rename2 (g j) L.Z = L.baseCondition3 j) ∧
      Uniform2 (fun ω (j : Fin L.N) => Y j ω) ∧
      ∀ j < L.N, prob (fun ω => rename2 (g j) (fun ω => L.largeRecursionAtLevel 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lift2 (Y j) ω) ≤
        ((L.n : ℝ) + 2) / L.u := by
  have hg : ∀ j : ℕ, ∃ g : RenamingGroup, j < L.N →
      (∀ k < L.n, rename2 g (L.X k) = shift2 (L.X k) (L.V j k)) ∧ rename2 g L.Z = L.baseCondition3 j := by
    intro j
    by_cases hj : j < L.N
    · obtain ⟨g, hg⟩ := L.rename_quotient_eq_lift hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  exact ⟨g, L.packedResidue, fun j hj => hg j hj, L.nondegenerate_frameVariables, fun j hj => L.renamed_quotient_mismatch_measure_le hj (hg j hj)⟩

end LevelData
end ZeroEstimates
