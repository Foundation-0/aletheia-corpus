import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Main
import AbcConjecture.NumberFields.AllDegrees.Words.Translations.Main
import AbcConjecture.NumberFields.AllDegrees.Words.Frame.Main
import AbcConjecture.NumberFields.AllDegrees.Words.BlockOperators.Main
import AbcConjecture.NumberFields.AllDegrees.Words.Letter.Main
import AbcConjecture.NumberFields.AllDegrees.Words.LetterCorrespondence
import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Main

namespace AbcNumberFields.DegreeFree.Words

theorem dictionary_stages_hold :
    CharactersExist ∧ ModuleMoves ∧ FrameLengths ∧ BlockOperators ∧ MovedLetterOf ∧ SituationLawOf ∧
      DictionaryWithIntegerConstants :=
  ⟨Chars.charactersExist, Moves.moduleMoves, frameLengths, WittPointBlockOperators.blockOperators, movedLetter_of_estimates,
    situationLawOf, WittPointDictionary.dictionaryWithIntegerConstants_holds⟩

end AbcNumberFields.DegreeFree.Words
