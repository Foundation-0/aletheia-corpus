module

public import AbcConjecture.Foundations.Places.Pointed.Defs
import AbcConjecture.Foundations.Places.PointedProduct.Approximation
import AbcConjecture.Foundations.Places.PointedProduct.Words

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations
open HCone FiniteLengthSystem

namespace ModelOn
variable {m : ModelOn Name} {J : SysFun Name} {Δ : ℕ → SysFun Name} (hJ : m.IsPointed J) (h : IsModel LeveledPartitionParty.Plus J Δ)
  {M : FiniteLengthSystem.{0} ℚ} {F : LeveledPartitionParty Name → M.F} (r : Rep LeveledPartitionParty.Plus J M F)
include hJ h r

theorem IsPointed.prod_of_nonempty {I I' : Finset Name} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : PP.Word (stepsOn LeveledPartitionParty.Plus F I) ι S)
    (hT : PP.Word (stepsOn LeveledPartitionParty.Plus F I') κ T) : lg (M := M) (S.tens T) = lg S * lg T := by
  have B : ∀ n : ℕ, Bigr (m.words I) (m.words I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n =>
    (nonempty_bigr m.mass (m.prod.indep hd) (PP.closed_word _) (PP.closed_word _) (m.stepsIn_top I)
      (m.stepsIn_top I') (m.mean_top I) (m.mean_top I') (m.law_top hI) (m.law_top hI') n (by positivity)).some
  let Q : LeveledPartitionParty Name → Prop := fun x => x.IsOn I ∨ x.IsOn I'
  have chain : ∀ {x : LeveledPartitionParty Name} {I₀}, x.IsOn I₀ → ∀ᶠ n : ℕ in atTop, (x.lift (n : ℝ≥0) I₀).Chain :=
    fun hx => tendsto_natCast_atTop_atTop.eventually hx.eventually_chain_lift
  refine length_tensor_of_tendsto (l := atTop) (U := fun n => leveledPartitionPartyStepAtom Q (approx (B n))) (V := leveledPartitionPartyStepAtom Q F)
    (r.tendsto_word isLeveledPartitionPartyClass_plus h atTop Q (fun x hx => hx.elim (⟨I, ·⟩) (⟨I', ·⟩)) (.inl LeveledPartitionParty.isOn_zero)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => approx_zero (B n))
      (hJ.tendsto_approx hd B))
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep)
    (p := fun a => a.1.1.IsOn I) (p' := fun a => a.1.1.IsOn I')
    (fun a ha => (chain ha).mono fun n hn => stepsIn_approx (B n) ha hn a.2)
    (fun a ha => (chain ha).mono fun n hn => stepsIn_approx' (B n) hd ha hn a.2) (hS.mono ?_) (hT.mono ?_)
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, a), hx⟩, rfl⟩
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, a), hx⟩, rfl⟩

theorem IsPointed.productLaw : ProductLaw LeveledPartitionParty.Plus F := by
  intro I I' hd ι κ _ _ S T hS hT
  have : Infinite Name := inferInstanceAs (Infinite (ℕ × ℕ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I ∪ I')
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (insert n (I ∪ I'))
  have grow : ∀ (I : Finset Name) (n : Name), ∀ U ∈ stepsOn LeveledPartitionParty.Plus F I,
      PP.Word (stepsOn LeveledPartitionParty.Plus F (insert n I)) Unit U := by
    rintro I n _ ⟨x, a, hx, hI, rfl⟩
    exact .gen ⟨x, a, hx, hI.mono_set (Finset.subset_insert n I), rfl⟩
  refine hJ.prod_of_nonempty h r ?_ (Finset.insert_nonempty n I) (Finset.insert_nonempty n' I')
    (hS.mono (grow I n)) (hT.mono (grow I' n'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn hn'
  simp [hd, hn.2, hn'.1, hn'.2.1]

end ModelOn
end AbcFoundations
