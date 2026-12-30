import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag

namespace AbcNumberFields.DegreeFree

structure RemovalStages : Prop where
  code : CodeFrame
  multiplier : RandomMultiplier
  denominator : CommonDenominator
  finite : FiniteDigits
  infinite : InfiniteDigits
  kernel : KernelCovering
  system : NumberSystemOf
  norms : NormFacts
  extend : SystemExtend
  value : ValueLift
  generators : KernelGeneratorsOf
  different : DifferentRelationOf
  conductor : JetConductor
  maximal : MaximalGenerators
  localGenerators : LocalGeneratorsOf
  power : PowerOfRelationsOf
  symbol : SymbolLiftOf
  nearSection : NearSectionOf
  jet : JetLiftOf
  cyclic : CyclicDifferential
  normal : ExistsNormalForm
  inverse : InverseCoordinates
  parameter : CurveParameter
  small : SmallRepresentativesOf
  monomial : MonomialCoordinates
  shift : ShiftJetOf
  order : OrderFacts
  flag : ExistsPolyFlagOf
  polarise : Polarise
  presentation : ExistsPresentationOf
  data : RemovalDataOf

theorem existsRemovalData_of (h : RemovalStages) : ExistsRemovalData :=
  have different := h.different h.norms h.value
  h.data (h.presentation (h.system h.code h.multiplier h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.value
    different h.cyclic
    (h.flag h.conductor
      (h.jet h.norms (h.symbol h.norms h.value (h.generators h.norms h.value) different
        (h.power (h.localGenerators h.maximal))) (h.nearSection h.norms))
      h.normal h.inverse (h.shift (h.small h.parameter) h.monomial) h.order)
    h.polarise

end AbcNumberFields.DegreeFree
