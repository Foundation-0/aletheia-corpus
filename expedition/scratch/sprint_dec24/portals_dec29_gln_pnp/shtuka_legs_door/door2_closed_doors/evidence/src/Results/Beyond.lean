import GaussianModel.ArthurParameters.Main
import GaussianModel.ArthurParameters.Ramified.Main
import Results.AllFields.SplitGroups.Main

set_option autoImplicit false

namespace Results

theorem arthurForm : ArthurParameters.ArthurRamanujanSplitReductive ∧ SectionsAndComplements.Close.SplitReductiveGroups.Result ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : ArthurParameters.Cartan ι),
    (∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), Nonempty (ArthurParameters.Chevalley C n)) ∧ (type_of% (ArthurParameters.DualLieAlgebra.exists_dual C)) ∧
    ∀ (n E : Type) [Fintype n] [DecidableEq n] [Field E] [NumberField E] (G : ArthurParameters.Chevalley C n) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))
      (g : ι → ℂˣ), (∀ i, ‖(g i : ℂ)‖ = 1) → G.InSpectrum v g :=
  ⟨ArthurParameters.ramanujan_conjecture_arthur_form, SectionsAndComplements.Close.SplitReductiveGroups.result, fun _ _ _ C => ⟨⟨_, _, _, ⟨C.standard⟩⟩, ArthurParameters.DualLieAlgebra.exists_dual C, fun _ _ _ _ _ _ G v _ => G.inSpectrum_of_tempered v⟩⟩

theorem genericTempered : ArthurParameters.GenericIwahoriTemperedness := ArthurParameters.generic_tempered_of_iwahori_fixed

end Results
