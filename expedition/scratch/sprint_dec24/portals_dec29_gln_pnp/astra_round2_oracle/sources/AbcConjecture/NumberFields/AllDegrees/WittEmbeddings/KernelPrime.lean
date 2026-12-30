import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.Unramified
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.LiftUnique

noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module Polynomial

theorem pairPrime : PairPrime := fun _ _ _ P =>
  ⟨fun τ => natCast_notMem_ker_res_sq P τ, fun τ τ' h => eq_of_coeff_zero_eq P τ τ' h⟩

end AbcNumberFields.DegreeFree
