module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Tripod
public import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.Limit

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AbcFoundations.JetTheory.TripodContact
open HarderNarasimhan FiniteLengthSystem HCone
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem rat_zero : rat (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem rat_one : rat (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem rat_infty : rat (K := K) p OnePoint.infty = OnePoint.infty := rfl

variable {L : OnePoint K → FiberFiltration M}

open Classical in
theorem hInf_smul_one (hL : Tripod p L) (e : ℕ) :
    hInf p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (rat p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, rat_zero, rat_one, rat_infty]
  have h := hInf_smul p L (rat p (1 : ZMod p))
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rwa [(root_rat p e _).1, nodes, hL.unstable₂, rat_one] at h

theorem dist_fib_le (hL : Tripod p L) (e : ℕ) (T : TripodIntegerLabels M) : dist (T.data.hn.fib (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → FiberFiltration M := fun v => v.elim T.x' fun a => if a = 0 then T.x₀ else T.x₁
  have fib : hInf p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.data.hn.fib (1, 1) := by
    refine hInf_eq_fib p _ z _ T.data ![(0 : K), OnePoint.infty, (1 : K)] (fun v => ?_) (fun v => ?_) fun v => ?_
    · simp
      tauto
    · fin_cases v <;> simp [Data.lin, TripodIntegerLabels.data, TripodIntegerLabels.nodes, pt]
    · fin_cases v <;> simp [TripodIntegerLabels.data, z]
  rw [← fib]
  conv_lhs => rw [← hInf_smul_one p hL e]
  refine (hInf_lip p _ _ _ _).trans_eq ?_
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
  simp [z]

end AbcFoundations.JetTheory.TripodContact
