import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.EmbeddingUpperBound
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.NormCount
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.EmbeddingLowerBound

noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module Polynomial

theorem pairCountOf : PairCountOf := fun prime lift _ _ _ =>
  ⟨fun P s => card_ringHom_witt_le_finrank P s, fun P => exists_finset_finrank_le lift P,
    fun P a s ha hs => card_le_padicValInt_norm prime P a s ha hs⟩

end AbcNumberFields.DegreeFree
