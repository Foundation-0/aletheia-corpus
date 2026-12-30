module
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
public import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures

@[expose] public section
namespace AbcFoundations.WittJets

def ExactX : ExactnessPredicate := fun _ _ _ _ _ ζ κ => Exact ζ κ

end AbcFoundations.WittJets
