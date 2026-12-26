/- Reading edition
Expands the recursive integer lifts into weighted digit sums modulo the corresponding
moduli and identifies the initial output with the lift of the full reduced sum.
-/

module
public import P.ZeroEstimates.W.WeightedDigitsAndTopResidues
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.DisjointSwapHelpers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem coordReduce_mul_eq_of_modulus_mul {q q' : ℕ} (s : ℕ) (hq : q' = s * q) {y y' : 𝓞 L}
    (h : coordReduce b q y = coordReduce b q y') : coordReduce b q' ((s : 𝓞 L) * y) = coordReduce b q' ((s : 𝓞 L) * y') := by
  subst hq
  funext j
  have hj := congrFun h j
  simp only [coordReduce] at hj ⊢
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply,
    nsmul_eq_mul, nsmul_eq_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hj ⊢
  push_cast
  rw [← mul_sub]
  exact mul_dvd_mul_left _ hj

theorem integerLift_reduce_lift_of_eq {p q : ℕ} [NeZero p] (h : p = q) (x : ResidueVector D p) :
    lift2 b (coordReduce b q (lift2 b x)) = lift2 b x := by
  subst h
  rw [coordReduce_integerLift]

theorem largeRec_eq_lift_reduce (ω : SampleDomain) (m : ℕ) :
    G.largeRec m ω = lift2 b (coordReduce b (G.M (G.n - m)) (G.largeRec m ω)) := by
  cases m with
  | zero => exact (integerLift_reduce_lift_of_eq (by simp [ChainGluingData.M]) (G.Z ω)).symm
  | succ m =>
    simp only [ChainGluingData.largeRec]
    rw [coordReduce_integerLift]

theorem coordReduce_largeRec_eq_sum (ω : SampleDomain) {m : ℕ} (hm : m ≤ G.n) :
    coordReduce b (G.M (G.n - m)) (G.largeRec m ω) =
      coordReduce b (G.M (G.n - m)) (∑ k ∈ Finset.Ico (G.n - m) G.n,
        (G.s : 𝓞 L) ^ (k - (G.n - m)) * lift2 b (G.X k ω) + (G.s : 𝓞 L) ^ m * lift2 b (G.Z ω)) := by
  induction m with
  | zero => simp [ChainGluingData.largeRec]
  | succ m ih =>
    have ih := ih (by omega)
    have hM : G.M (G.n - (m + 1)) = G.s * G.M (G.n - m) := by
      simp only [ChainGluingData.M, ChainGluingData.s]
      rw [show G.n - (G.n - (m + 1)) = G.n - (G.n - m) + 1 by omega, mul_add, mul_one, pow_add]
      ring
    have hlt : G.n - (m + 1) < G.n := by omega
    have hk : G.n - (m + 1) + 1 = G.n - m := by omega
    simp only [ChainGluingData.largeRec]
    rw [coordReduce_integerLift, coordReduce_add, coordReduce_mul_eq_of_modulus_mul G.s hM ih, ← coordReduce_add,
      Finset.sum_eq_sum_Ico_succ_bot hlt, hk]
    congr 1
    rw [Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum, pow_succ' (G.s : 𝓞 L) m,
      mul_assoc (G.s : 𝓞 L), add_assoc (lift2 b (G.X (G.n - (m + 1)) ω))]
    congr 2
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [Finset.mem_Ico] at hk'
    rw [← mul_assoc (G.s : 𝓞 L), ← pow_succ' (G.s : 𝓞 L), show k - (G.n - (m + 1)) = k - (G.n - m) + 1 by omega]

theorem initial_eq_lift_reduce_lam_add (ω : SampleDomain) :
    G.largeRecursionAtLevel 0 ω = lift2 b (coordReduce b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lift2 b (G.Z ω))) := by
  have hM : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ t : 𝓞 L,
      lift2 b (coordReduce b (G.M k₁) t) = lift2 b (coordReduce b (G.M k₂) t) := by
    rintro k₁ k₂ rfl t
    rfl
  have hS : ((G.S : ℕ) : 𝓞 L) = (G.s : 𝓞 L) ^ G.n := by
    simp only [ChainGluingData.S, ChainGluingData.s]
    push_cast
    ring
  have hsum : ∑ k ∈ Finset.Ico (G.n - G.n) G.n, (G.s : 𝓞 L) ^ (k - (G.n - G.n)) * lift2 b (G.X k ω) +
      (G.s : 𝓞 L) ^ G.n * lift2 b (G.Z ω) = lam G ω + (G.S : 𝓞 L) * lift2 b (G.Z ω) := by
    simp only [Nat.sub_self, Nat.sub_zero, lam, ← Finset.range_eq_Ico, hS]
  show G.largeRec (G.n - 0) ω = _
  rw [Nat.sub_zero, largeRec_eq_lift_reduce G ω G.n, coordReduce_largeRec_eq_sum G ω le_rfl, hsum]
  exact hM (Nat.sub_self _) _

end ZeroEstimates.Field.DisjointSwapHelpers
