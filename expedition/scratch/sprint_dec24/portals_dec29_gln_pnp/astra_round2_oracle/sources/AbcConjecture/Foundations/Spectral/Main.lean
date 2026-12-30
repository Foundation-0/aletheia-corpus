module

public import AbcConjecture.Foundations.Spectral.Liouville
public import AbcConjecture.Foundations.Spectral.RingIdentity
public import AbcConjecture.Foundations.Spectral.HalfPerimeter

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

theorem NoRingIdentity.liouvilleClass (h : NoRingIdentity) : Nonempty LiouvilleClass :=
  PlaneMod.liouvilleClass h.nonTree.plane

end AbcFoundations
