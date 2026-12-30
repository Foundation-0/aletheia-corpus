module

public import AbcConjecture.Foundations.Tiling.ModelAtZeroLaws
public import AbcConjecture.Foundations.Tiling.Words
import AbcConjecture.Foundations.Tiling.ProductRealization.FourProducts

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling
variable {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)}

open ProductColumnRowCalculus in
theorem basic_products (h : Level0 r) {ρ : LengthRealization r} (m : Model0 ρ) {I I' : Finset Bit} (hd : Disjoint I I')
    (w : SymbolProductModel r I I') {ι κ : Type} [Fintype ι] [Fintype κ] (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : Basic (stepsOn LeveledPartitionParty.Chain m.F I) ι S) (hT : Basic (stepsOn LeveledPartitionParty.Chain m.F I') κ T) :
    FiniteLengthSystem.lg (M := m.W.N) (S.tens T) = FiniteLengthSystem.lg S * FiniteLengthSystem.lg T := by
  obtain ⟨ρ'⟩ := w.r.exists_windowRealization
  obtain ⟨W⟩ : Nonempty (RealizationSubquotient ρ' (w.A.pc LeveledPartitionParty.zero, w.B.pc LeveledPartitionParty.zero) (w.A.pr LeveledPartitionParty.zero, w.B.pr LeveledPartitionParty.zero)) :=
    exists_window _ _ _ le_sup_right (by rw [ρ'.M.rel_sup_left, ρ'.rel_one]; exact ENNReal.ofReal_ne_top)
  have L := link ρ ρ'
  obtain ⟨S', eS, _, _, U, hU, fS⟩ := exists_same_fst_factor W m h hS
  obtain ⟨T', eT, _, _, U', hU', fT⟩ := exists_same_snd_factor W m h hT
  exact (L.lg_eq (L.tens eS eT)).trans ((length_tensor_of_realized W hU hU' fS fT).trans
    (congrArg₂ (· * ·) (L.lg_eq eS).symm (L.lg_eq eT).symm))

theorem productLaw (h : Level0 r) {ρ : LengthRealization r} (m : Model0 ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (SymbolProductModel r I I')) : ProductLaw LeveledPartitionParty.Chain m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    words_of_basic _ _ (fun S T hS hT => basic_products h m hd w S T hS hT) S T hS hT

end AbcFoundations.Tiling
