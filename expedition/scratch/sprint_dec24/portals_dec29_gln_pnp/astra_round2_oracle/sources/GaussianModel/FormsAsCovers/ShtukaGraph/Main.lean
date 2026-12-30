import GaussianModel.FormsAsCovers.ShtukaGraph.DiagonalEquation
import GaussianModel.FormsAsCovers.ShtukaGraph.Symmetry
import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.Main
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings

namespace FormsAsCovers.Graph
open GaussianFoundations Grand NumberField InfinitePlace

instance IsGauss.onePlace (F : Type) [Field F] [NumberField F] [IsGauss F] : Subsingleton (InfinitePlace F) := by
  have := card_add_two_mul_card_eq_rank F
  rw [← Fintype.card_le_one_iff_subsingleton, card_eq_nrRealPlaces_add_nrComplexPlaces]
  obtain e | e := IsGauss.out F
  · omega
  have a := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 4) F (by simp)
  have b : Module.finrank ℚ F = 2 := IsCyclotomicExtension.finrank (n := 4) F (Polynomial.cyclotomic.irreducible_rat (by simp))
  omega

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

theorem Joined.equation (J : Joined L n) (two : 2 ≤ frank n) :
    LivesOn J.numbers (Pair.val '' tropical n) ∧ ∃ (P : Type) (_ : PairPlaces n P), Realises P J.numbers (tropical n) :=
  J.discard fun P _ => almost_tropical P two

end FormsAsCovers.Graph
