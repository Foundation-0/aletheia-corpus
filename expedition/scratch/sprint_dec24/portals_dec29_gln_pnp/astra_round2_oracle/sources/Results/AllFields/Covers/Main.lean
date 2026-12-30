import Results.AllFields.Covers.Operations
import Results.AllFields.Covers.LogarithmOfModulus
import Results.AllFields.Covers.RealTwists
import Results.AllFields.Covers.LocalParameters
import Results.AllFields.Covers.ClassFieldTheory
import Results.AllFields.Covers.Families
import Results.AllFields.Covers.CuspForms
import Results.AllFields.Covers.BorelJacquetMain

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.AllSums

theorem given (D : LocalLanglandsTheory.Datum) (h : D.IsLanglands) (c : GeneralLinearForms.Langlands.Compact D) : ∃ pos, Given D pos :=
  (s_pos D (Pairs.base h) c).imp fun pos p => ⟨s_polar, s_character, h, p, s_core s_polar s_local s_character s_weilDeligne D pos h p⟩

theorem groups : Groups := by
  obtain ⟨_, D, _, -, -, -, -, a, b, -⟩ := langlandsGroupDefinitionsAgree_holds.2.2.2
  refine ⟨⟨D, a, b⟩, s_families.1, fun D h c k _ => ?_⟩
  obtain ⟨pos, G⟩ := given D h c
  have o := s_operations D pos G k
  have e := s_characters D pos G k o.1
  exact ⟨⟨(G.2.2.2.2 k).2, o.1, o.2, e.1, e.2⟩, s_families.2 D pos G k⟩

theorem covers : Covers := s_covers given

end MainClauses.ArithmeticGeometry.AllSums
