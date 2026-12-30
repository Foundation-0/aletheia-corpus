module

public import AbcConjecture.Foundations.DiagonalArgument.Main
public import AbcConjecture.Foundations.Spectral.RatedClass

@[expose] public section

namespace AbcFoundations.Diagonal

theorem noRingIdentity : NoRingIdentity :=
  Classical.byContradiction fun h => diagonal (Spectral.ratedCrossingExpansion_of h) (Spectral.ratedCayleyRouting_of h)

end AbcFoundations.Diagonal
