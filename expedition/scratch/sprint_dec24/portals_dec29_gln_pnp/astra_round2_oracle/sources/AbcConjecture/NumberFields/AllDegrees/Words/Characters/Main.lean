import AbcConjecture.NumberFields.AllDegrees.Words.Characters.ArtinHasseFactor
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.IntegerPoint
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.ConstantCoefficient
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.GeneratorCharacter
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.TruncatedDistributions
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Distributions
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.BlockGenerators
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.CorrectionWeight
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.CorrectionProduct
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.BlockCharacter
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.TowerGenerators
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.DistributionLift
import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Assembly

namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcNumberFields.DegreeFree

theorem charactersExist : CharactersExist :=
  charactersExist_of (fatAtPoints (levelAtPoints (genCharacter evFac)) characterAtInt characterConst)
    (liftAtPoints (valAtBlocks evFac) corrAtMem prodMulCorrAt (evChrAt evFac) (pointAt evFac))

end AbcNumberFields.DegreeFree.Words.Chars
