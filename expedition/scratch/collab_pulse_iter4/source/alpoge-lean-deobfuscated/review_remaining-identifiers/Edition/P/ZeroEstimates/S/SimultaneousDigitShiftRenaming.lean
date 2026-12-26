/- Reading edition
Constructs a single renaming that shifts every digit by a suffix product times an
auxiliary integer lift and sends the terminal variable to its prescribed replacement.
-/

module
public import P.ZeroEstimates.W.WeightedDigitsAndTopResidues

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.DisjointSwapHelpers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem exists_rename_shift_and_closure {j : ℕ} (hj : j < G.N) : ∃ g : RenamingGroup,
    (∀ k < G.n, rename2 g (G.X k) = fun ω => shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j ω))) ∧ rename2 g G.Z = G.baseCondition3 j := by
  classical
  let coordVec : SampleDomain → ((k : Fin G.n) → ResidueVector D (G.stepModulus k)) := fun ω k => G.X k ω
  let W : SampleDomain → ResidueVector D G.topModulus × ResidueVector D G.B₀ := fun ω => (G.modulus5 j ω, G.baseCondition3 j ω)
  obtain ⟨hPairFst, hSetAux, hI⟩ := nondegenerate_pair_iff.mp G.exists_uniform_multiplier_of_lifts
  obtain ⟨hFibreInterp, hSndNondeg3, -⟩ := nondegenerate_pair_iff.mp hSetAux
  obtain ⟨-, hCs, -⟩ := nondegenerate_pair_iff.mp hSndNondeg3
  have hW : Uniform2 W :=
    ((nondegenerate_family_iff (E := fun i : Fin G.N => fun ω => (G.modulus5 i ω, G.baseCondition3 i ω))).mp hCs).1 ⟨j, hj⟩
  have hXZ : Indep coordVec G.Z :=
    hI.mono (Locality.factors_through_self _) fun ω ω' h => congrArg Prod.fst h
  have hIndep : Indep coordVec W :=
    hI.mono (Locality.factors_through_self _) fun ω ω' h => congrArg (fun p => p.2.2 ⟨j, hj⟩) h
  have hV : Uniform2 fun ω => (coordVec ω, G.Z ω) := nondegenerate_pair_iff.mpr ⟨hPairFst, hFibreInterp, hXZ⟩
  obtain ⟨hS, hSI⟩ := Indep.shearMatrix hPairFst hIndep fun w : ResidueVector D G.topModulus × ResidueVector D G.B₀ =>
    Equiv.addRight (fun k : Fin G.n => coordReduce b (G.stepModulus k) (G.piSuffixProd k * lift2 b w.1))
  have hZc : Uniform2 (G.baseCondition3 j) := Locality.nondegenerate_snd_of_pair hW
  have hSndIndep := hSI.mono (Locality.factors_through_self _)
    (show determinedBy (G.baseCondition3 j) W from fun ω ω' h => congrArg Prod.snd h)
  have hV' := nondegenerate_pair_iff.mpr ⟨hS, hZc, hSndIndep⟩
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (Locality.same_law_of_nondegenerate hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

end ZeroEstimates.Field.DisjointSwapHelpers
