/- Reading edition
Establishes that each top digit with index below the prescribed family size is a
nondegenerate random variable.
-/

module
public import P.ZeroEstimates.W.WeightedDigitsAndTopResidues
public import P.ZeroEstimates.R.RecursiveDigitExpansion
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.DisjointSwapHelpers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem nondegenerate_top {j : ℕ} (hj : j < G.N) : Uniform2 (top G j) := by
  classical
  let jFin : Fin G.N := ⟨j, hj⟩
  have h1 := (nondegenerate_pair_iff (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.modulus5 i ω, G.baseCondition3 i ω)))).mp G.exists_uniform_multiplier_of_lifts
  have h2 := (nondegenerate_pair_iff (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.modulus5 i ω, G.baseCondition3 i ω)))).mp h1.2.1
  have h3 := (nondegenerate_pair_iff (E := G.R) (E' := fun ω (i : Fin G.N) => (G.modulus5 i ω, G.baseCondition3 i ω))).mp h2.2.1
  have hW : Uniform2 fun ω => (G.modulus5 j ω, G.baseCondition3 j ω) :=
    ((nondegenerate_family_iff (E := fun (i : Fin G.N) ω => (G.modulus5 i ω, G.baseCondition3 i ω))).mp h3.2.1).1 jFin
  have hIndepXY : Indep (fun ω (k : Fin G.n) => G.X k ω) (fun ω => (G.modulus5 j ω, G.baseCondition3 j ω)) :=
    h1.2.2.mono (Locality.factors_through_self _) (fun ω ω' h => congrArg (fun p => p.2.2 jFin) h)
  have hP : Uniform2 fun ω => ((fun k : Fin G.n => G.X k ω), (G.modulus5 j ω, G.baseCondition3 j ω)) :=
    nondegenerate_pair_iff.mpr ⟨h1.1, hW, hIndepXY⟩
  have hQ : Uniform2 fun ω => (((fun k : Fin G.n => G.X k ω), G.baseCondition3 j ω), G.modulus5 j ω) :=
    Locality.nondegenerate_comp_equiv hP
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  obtain ⟨hFstNondeg2, -, hIndepQ⟩ := nondegenerate_pair_iff.mp hQ
  have hXZ : Uniform2 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
    nondegenerate_pair_iff.mpr ⟨h1.1, h2.1, h1.2.2.mono (Locality.factors_through_self _) (fun ω ω' h => congrArg Prod.fst h)⟩
  obtain ⟨g, hg⟩ := conj' hXZ.1 hFstNondeg2.1 (Locality.same_law_of_nondegenerate hXZ hFstNondeg2)
  have hXInvariant : ∀ ω, ∀ k < G.n, G.X k (g.1.symm ω) = G.X k ω := fun ω k hk =>
    congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  have hZEq : ∀ ω, G.Z (g.1.symm ω) = G.baseCondition3 j ω := fun ω => congrArg Prod.snd (congrFun hg ω)
  have hLamInvariant : ∀ ω, lam G (g.1.symm ω) = lam G ω := fun ω =>
    Finset.sum_congr rfl fun k hk => by rw [hXInvariant ω k (Finset.mem_range.mp hk)]
  have hB := G.reduce_level_nondegenerate (Nat.zero_le _)
  have hB' : (fun ω => coordReduce b (G.M 0) (G.largeRecursionAtLevel 0 ω)) =
      fun ω => coordReduce b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lift2 b (G.Z ω)) :=
    funext fun ω => by rw [initial_eq_lift_reduce_lam_add G ω, coordReduce_integerLift]
  rw [hB'] at hB
  have hT : Uniform2 fun ω => coordReduce b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lift2 b (G.baseCondition3 j ω)) := by
    have h := hB.rename2 g
    have he : rename2 g (fun ω => coordReduce b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lift2 b (G.Z ω))) =
        fun ω => coordReduce b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lift2 b (G.baseCondition3 j ω)) := by
      funext ω
      show coordReduce b (G.M 0) (lam G (g.1.symm ω) + (G.S : 𝓞 L) * lift2 b (G.Z (g.1.symm ω))) = _
      rw [hLamInvariant, hZEq]
    rwa [he] at h
  have hIndepLam : Indep (fun ω => coordReduce b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lift2 b (G.baseCondition3 j ω))) (G.modulus5 j) :=
    hIndepQ.mono (fun ω ω' h => by
      have hx : ∀ k < G.n, G.X k ω = G.X k ω' := fun k hk => congrFun (congrArg Prod.fst h) ⟨k, hk⟩
      have hz : G.baseCondition3 j ω = G.baseCondition3 j ω' := congrArg Prod.snd h
      have hl : lam G ω = lam G ω' :=
        Finset.sum_congr rfl fun k hk => by rw [hx k (Finset.mem_range.mp hk)]
      show coordReduce b _ (lam G ω + _ * lift2 b (G.baseCondition3 j ω)) = coordReduce b _ (lam G ω' + _ * lift2 b (G.baseCondition3 j ω'))
      rw [hl, hz]) (Locality.factors_through_self _)
  have hS := (Indep.shearMatrix hT hIndepLam fun r => Equiv.addRight (coordReduce b (G.M 0) (G.totalLift * lift2 b r))).1
  have htop : top G j = fun ω => Equiv.addRight (coordReduce b (G.M 0) (G.totalLift * lift2 b (G.modulus5 j ω)))
      (coordReduce b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lift2 b (G.baseCondition3 j ω))) := by
    funext ω
    simp only [top, Equiv.coe_addRight, coordReduce_add]
    abel
  rw [htop]
  exact hS

end ZeroEstimates.Field.DisjointSwapHelpers
