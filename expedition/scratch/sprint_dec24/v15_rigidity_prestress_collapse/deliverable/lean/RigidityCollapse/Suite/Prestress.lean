import RigidityCollapse.Checker
/-
Certificates about prestress.
Rendered from certificates.json by verify_rigidity_collapse.py --render. Do not edit by hand.
-/
namespace RigidityCollapse.Suite

/-- Two cables in line, held taut by a strut: the tension stiffens the flex. -/
def tautChain : PrestressCert 2 3 3 1 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (0, 2)]
      pos := #v[#v[0, 0], #v[1, 0], #v[2, 0]]
      flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1]]]
      stress := #v[#v[2, 2, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1]]]
      dualStress := #v[#v[0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, 1, 0], #v[0, 0, 0]]]
      flexes := 1
      stresses := 1
      index := 0 }
  kind := #v[.cable, .cable, .strut]
  prestress := #v[2, 2, -1]
  stable := true
  low := #v[#v[1]]
  pivots := #v[1]
theorem tautChain_faults : tautChain.faults = [] := by decide +kernel
theorem tautChain_claim : tautChain.Claim := tautChain.sound tautChain_faults

/-- The same line with every force reversed: the flex releases energy. -/
def pushedChain : PrestressCert 2 3 3 1 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (0, 2)]
      pos := #v[#v[0, 0], #v[1, 0], #v[2, 0]]
      flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1]]]
      stress := #v[#v[2, 2, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1]]]
      dualStress := #v[#v[0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, 1, 0], #v[0, 0, 0]]]
      flexes := 1
      stresses := 1
      index := 0 }
  kind := #v[.strut, .strut, .cable]
  prestress := #v[-2, -2, 1]
  stable := false
  low := #v[#v[1]]
  pivots := #v[1]
theorem pushedChain_faults : pushedChain.faults = [] := by decide +kernel
theorem pushedChain_claim : pushedChain.Claim := pushedChain.sound pushedChain_faults

/-- Three cables in line under tension: two flexes, both stiffened. -/
def tautChainThree : PrestressCert 2 4 4 2 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (2, 3), (0, 3)]
      pos := #v[#v[0, 0], #v[1, 0], #v[2, 0], #v[3, 0]]
      flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1], #v[0, 0]], #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 1]]]
      stress := #v[#v[3, 3, 3, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1], #v[0, 0]], #v[#v[0, 2], #v[0, -3], #v[0, 0], #v[0, 1]]]
      dualStress := #v[#v[0, 0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0, 0], #v[0, 0, 0, 0]], #v[#v[1, 0, 0, 0], #v[0, 0, 0, 0]],
          #v[#v[1, 1, 0, 0], #v[0, 0, 0, 0]], #v[#v[1, 1, 1, 0], #v[0, 0, 0, 0]]]
      flexes := 2
      stresses := 1
      index := 1 }
  kind := #v[.cable, .cable, .cable, .strut]
  prestress := #v[3, 3, 3, -1]
  stable := true
  low := #v[#v[1, 0], #v[-1/2, 1]]
  pivots := #v[6, 1/2]
theorem tautChainThree_faults : tautChainThree.faults = [] := by decide +kernel
theorem tautChainThree_claim : tautChainThree.Claim := tautChainThree.sound tautChainThree_faults

/-- Three links in line under compression: both flexes release energy. -/
def pushedChainThree : PrestressCert 2 4 4 2 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (2, 3), (0, 3)]
      pos := #v[#v[0, 0], #v[1, 0], #v[2, 0], #v[3, 0]]
      flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1], #v[0, 0]], #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 1]]]
      stress := #v[#v[3, 3, 3, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1], #v[0, 0]], #v[#v[0, 2], #v[0, -3], #v[0, 0], #v[0, 1]]]
      dualStress := #v[#v[0, 0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0, 0], #v[0, 0, 0, 0]], #v[#v[1, 0, 0, 0], #v[0, 0, 0, 0]],
          #v[#v[1, 1, 0, 0], #v[0, 0, 0, 0]], #v[#v[1, 1, 1, 0], #v[0, 0, 0, 0]]]
      flexes := 2
      stresses := 1
      index := 1 }
  kind := #v[.strut, .strut, .strut, .cable]
  prestress := #v[-3, -3, -3, 1]
  stable := false
  low := #v[#v[1, 0], #v[-1/2, 1]]
  pivots := #v[6, 1/2]
theorem pushedChainThree_faults : pushedChainThree.faults = [] := by decide +kernel
theorem pushedChainThree_claim : pushedChainThree.Claim := pushedChainThree.sound pushedChainThree_faults

/-- A flat square of cables with two crossing struts, in space: the prestress stiffens the fold out of the plane. -/
def crossInSpace : PrestressCert 3 4 6 1 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
      pos := #v[#v[1, 1, 0], #v[-1, 1, 0], #v[-1, -1, 0], #v[1, -1, 0]]
      flex := #v[#v[#v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 1]]]
      stress := #v[#v[1, 1, 1, 1, -1, -1]]
      dualTriv := #v[#v[#v[#v[1, 1/2, 0], #v[0, -1/2, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, -1/2, 0], #v[0, 1/2, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, 0, -1/2], #v[0, 0, 1/2], #v[0, 0, 0], #v[0, 0, 0]]],
          #v[#v[#v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, 1/2, 0], #v[0, 1/2, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, 0, 0], #v[0, 0, -1/2], #v[0, 0, 1/2], #v[0, 0, 0]]],
          #v[#v[#v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, 0, 1/2], #v[0, 0, 0], #v[0, 0, 1/2], #v[0, 0, 0]]]]
      dualFlex := #v[#v[#v[0, 0, -1], #v[0, 0, 1], #v[0, 0, -1], #v[0, 0, 1]]]
      dualStress := #v[#v[0, 0, 0, 0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]],
          #v[#v[-1/2, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]],
          #v[#v[0, 1/2, 0, 0, -1/2, 0], #v[0, -1/2, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]],
          #v[#v[0, 1/2, 1/2, 0, -1/2, 0], #v[0, 0, 0, -1/2, 0, 0], #v[0, 0, 0, 0, 0, 0]]]
      flexes := 1
      stresses := 1
      index := 0 }
  kind := #v[.cable, .cable, .cable, .cable, .strut, .strut]
  prestress := #v[1, 1, 1, 1, -1, -1]
  stable := true
  low := #v[#v[1]]
  pivots := #v[1]
theorem crossInSpace_faults : crossInSpace.faults = [] := by decide +kernel
theorem crossInSpace_claim : crossInSpace.Claim := crossInSpace.sound crossInSpace_faults

/-- Struts and cables exchanged: the same fold releases energy. -/
def crossInSpaceReversed : PrestressCert 3 4 6 1 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
      pos := #v[#v[1, 1, 0], #v[-1, 1, 0], #v[-1, -1, 0], #v[1, -1, 0]]
      flex := #v[#v[#v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 1]]]
      stress := #v[#v[1, 1, 1, 1, -1, -1]]
      dualTriv := #v[#v[#v[#v[1, 1/2, 0], #v[0, -1/2, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, -1/2, 0], #v[0, 1/2, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, 0, -1/2], #v[0, 0, 1/2], #v[0, 0, 0], #v[0, 0, 0]]],
          #v[#v[#v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, 1/2, 0], #v[0, 1/2, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, 0, 0], #v[0, 0, -1/2], #v[0, 0, 1/2], #v[0, 0, 0]]],
          #v[#v[#v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0], #v[0, 0, 0]],
            #v[#v[0, 0, 1/2], #v[0, 0, 0], #v[0, 0, 1/2], #v[0, 0, 0]]]]
      dualFlex := #v[#v[#v[0, 0, -1], #v[0, 0, 1], #v[0, 0, -1], #v[0, 0, 1]]]
      dualStress := #v[#v[0, 0, 0, 0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]],
          #v[#v[-1/2, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]],
          #v[#v[0, 1/2, 0, 0, -1/2, 0], #v[0, -1/2, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]],
          #v[#v[0, 1/2, 1/2, 0, -1/2, 0], #v[0, 0, 0, -1/2, 0, 0], #v[0, 0, 0, 0, 0, 0]]]
      flexes := 1
      stresses := 1
      index := 0 }
  kind := #v[.strut, .strut, .strut, .strut, .cable, .cable]
  prestress := #v[-1, -1, -1, -1, 1, 1]
  stable := false
  low := #v[#v[1]]
  pivots := #v[1]
theorem crossInSpaceReversed_faults : crossInSpaceReversed.faults = [] := by decide +kernel
theorem crossInSpaceReversed_claim : crossInSpaceReversed.Claim := crossInSpaceReversed.sound crossInSpaceReversed_faults

/-- K(3,3) on the circle: its self-stress stiffens its flex. -/
def k33CirclePrestressed : PrestressCert 2 6 9 1 1 where
  frame := {
      ends := #v[(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
      pos := #v[#v[1, 0], #v[0, 1], #v[-1, 0], #v[3/5, 4/5], #v[-3/5, 4/5], #v[0, -1]]
      flex := #v[#v[#v[0, 0], #v[0, 5], #v[-5, 5], #v[-2, -1], #v[1, 2], #v[-5, 5]]]
      stress := #v[#v[10, -5, 4, 20, 20, -4, -5, 10, 4]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]],
            #v[#v[-1, 0], #v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]],
            #v[#v[-1, 1], #v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[1/5, -1/5], #v[-1/5, 1/5], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]]
      dualStress := #v[#v[0, 0, 0, 0, 0, 0, 0, 0, 1/4]]
      inverse := #v[#v[#v[0, 0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0, 0]],
          #v[#v[0, 0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0, 0]],
          #v[#v[5/3, -5/12, 0, 10/3, 5/3, 0, -5/6, 5/6, 0], #v[-5/6, 5/6, 0, -5/3, -10/3, 0, 5/12, -5/3, 0]],
          #v[#v[1/2, 0, 0, 2, 0, 0, 0, 0, 0], #v[3/2, 0, 0, 1, 0, 0, 0, 0, 0]],
          #v[#v[0, -1/4, 0, 0, -1, 0, 0, 0, 0], #v[0, 3/4, 0, 0, -2, 0, 0, 0, 0]],
          #v[#v[0, 0, -1, 0, 0, 1/2, 0, 0, 0], #v[0, 0, 0, 0, 0, -1/2, 0, 0, 0]]]
      flexes := 1
      stresses := 1
      index := 0 }
  kind := #v[.bar, .bar, .bar, .bar, .bar, .bar, .bar, .bar, .bar]
  prestress := #v[10, -5, 4, 20, 20, -4, -5, 10, 4]
  stable := true
  low := #v[#v[1]]
  pivots := #v[1350]
theorem k33CirclePrestressed_faults : k33CirclePrestressed.faults = [] := by decide +kernel
theorem k33CirclePrestressed_claim : k33CirclePrestressed.Claim := k33CirclePrestressed.sound k33CirclePrestressed_faults

/-- Square of cables with crossing struts: every admissible placement in any dimension is congruent to it. -/
def crossGlobal : GlobalCert 2 4 6 1 where
  ends := #v[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
  pos := #v[#v[1, 1], #v[-1, 1], #v[-1, -1], #v[1, -1]]
  kind := #v[.cable, .cable, .cable, .cable, .strut, .strut]
  prestress := #v[1, 1, 1, 1, -1, -1]
  weights := #v[1]
  squares := #v[#v[1, -1, 1, -1]]
  lift := #v[#v[1/4], #v[-1/4], #v[1/4], #v[-1/4]]
  affine0 := #v[1/4, 1/4, 1/4, 1/4]
  affine := #v[#v[1/4, -1/4, -1/4, 1/4], #v[1/4, 1/4, -1/4, -1/4]]
  conic := #v[#v[#v[1/4, 0, 0, 0, 0, 0], #v[-1/8, -1/8, 0, 0, 1/8, 0]],
      #v[#v[-1/8, -1/8, 0, 0, 1/8, 0], #v[0, 1/4, 0, 0, 0, 0]]]
theorem crossGlobal_faults : crossGlobal.faults = [] := by decide +kernel
theorem crossGlobal_claim : crossGlobal.Claim := crossGlobal.sound crossGlobal_faults

/-- Two cables and a strut on a line. -/
def lineGlobal : GlobalCert 1 3 3 1 where
  ends := #v[(0, 1), (1, 2), (0, 2)]
  pos := #v[#v[0], #v[1], #v[3]]
  kind := #v[.cable, .cable, .strut]
  prestress := #v[6, 3, -2]
  weights := #v[4]
  squares := #v[#v[1, -3/2, 1/2]]
  lift := #v[#v[2/7], #v[-3/7], #v[1/7]]
  affine0 := #v[5/7, 3/7, -1/7]
  affine := #v[#v[-2/7, -1/14, 5/14]]
  conic := #v[#v[#v[1, 0, 0]]]
theorem lineGlobal_faults : lineGlobal.faults = [] := by decide +kernel
theorem lineGlobal_claim : lineGlobal.Claim := lineGlobal.sound lineGlobal_faults

/-- A convex pentagon with cables on the outline and three struts inside. -/
def pentagonGlobal : GlobalCert 2 5 8 2 where
  ends := #v[(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 2), (1, 3), (1, 4)]
  pos := #v[#v[0, 0], #v[4, 0], #v[5, 3], #v[2, 5], #v[-1, 3]]
  kind := #v[.cable, .cable, .cable, .cable, .cable, .strut, .strut, .strut]
  prestress := #v[627, 722, 456, 264, 418, -418, -288, -242]
  weights := #v[627, 192]
  squares := #v[#v[1, -1, 2/3, 0, -2/3], #v[0, 1, -19/12, 3/2, -11/12]]
  lift := #v[#v[475/1222, 4/47], #v[-371/1222, 4/47], #v[76/611, -10/47], #v[6/47, 12/47], #v[-206/611, -10/47]]
  affine0 := #v[747/1222, 371/1222, -76/611, -6/47, 206/611]
  affine := #v[#v[-1/13, 1/13, 3/26, 0, -3/26], #v[-11/94, -11/94, 2/47, 7/47, 2/47]]
  conic := #v[#v[#v[1/16, 0, 0, 0, 0, 0, 0, 0], #v[7/192, 1/33, -3/44, 0, 0, 0, 0, 0]],
      #v[#v[7/192, 1/33, -3/44, 0, 0, 0, 0, 0], #v[-1/32, 1/11, 1/22, 0, 0, 0, 0, 0]]]
theorem pentagonGlobal_faults : pentagonGlobal.faults = [] := by decide +kernel
theorem pentagonGlobal_claim : pentagonGlobal.Claim := pentagonGlobal.sound pentagonGlobal_faults

/-- Three struts crossing in space inside an octahedron of twelve cables. -/
def octahedronGlobal : GlobalCert 3 6 15 2 where
  ends := #v[(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (0, 1),
      (2, 3), (4, 5)]
  pos := #v[#v[1, 0, 0], #v[-1, 0, 0], #v[0, 1, 0], #v[0, -1, 0], #v[0, 0, 1], #v[0, 0, -1]]
  kind := #v[.cable, .cable, .cable, .cable, .cable, .cable, .cable, .cable, .cable, .cable, .cable, .cable, .strut,
      .strut, .strut]
  prestress := #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2]
  weights := #v[2, 3/2]
  squares := #v[#v[1, 1, -1/2, -1/2, -1/2, -1/2], #v[0, 0, 1, 1, -1, -1]]
  lift := #v[#v[1/3, 0], #v[1/3, 0], #v[-1/6, 1/4], #v[-1/6, 1/4], #v[-1/6, -1/4], #v[-1/6, -1/4]]
  affine0 := #v[1/6, 1/6, 1/6, 1/6, 1/6, 1/6]
  affine := #v[#v[1/2, -1/2, 0, 0, 0, 0], #v[0, 0, 1/2, -1/2, 0, 0], #v[0, 0, 0, 0, 1/2, -1/2]]
  conic := #v[#v[#v[1/4, 1/4, 1/4, 1/4, 0, 0, 0, 0, -1/4, -1/4, 0, 0, 0, 0, 0],
        #v[-1/4, 1/4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, -1/4, 1/4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
      #v[#v[-1/4, 1/4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        #v[1/4, 1/4, -1/4, -1/4, 0, 0, 0, 0, 1/4, 1/4, 0, 0, 0, 0, 0],
        #v[0, 0, 0, 0, 0, 0, 0, 0, -1/4, 1/4, 0, 0, 0, 0, 0]],
      #v[#v[0, 0, -1/4, 1/4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0, -1/4, 1/4, 0, 0, 0, 0, 0],
        #v[-1/4, -1/4, 1/4, 1/4, 0, 0, 0, 0, 1/4, 1/4, 0, 0, 0, 0, 0]]]
theorem octahedronGlobal_faults : octahedronGlobal.faults = [] := by decide +kernel
theorem octahedronGlobal_claim : octahedronGlobal.Claim := octahedronGlobal.sound octahedronGlobal_faults

/-- The compressed line claimed stable. -/
def pushedClaimedStable : PrestressCert 2 3 3 1 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (0, 2)]
      pos := #v[#v[0, 0], #v[1, 0], #v[2, 0]]
      flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1]]]
      stress := #v[#v[2, 2, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1]]]
      dualStress := #v[#v[0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, 1, 0], #v[0, 0, 0]]]
      flexes := 1
      stresses := 1
      index := 0 }
  kind := #v[.strut, .strut, .cable]
  prestress := #v[-2, -2, 1]
  stable := true
  low := #v[#v[1]]
  pivots := #v[-1]
theorem pushedClaimedStable_faults : pushedClaimedStable.faults = [.pivotNotPositive] := by decide +kernel

/-- The taut line claimed unstable. -/
def tautClaimedUnstable : PrestressCert 2 3 3 1 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (0, 2)]
      pos := #v[#v[0, 0], #v[1, 0], #v[2, 0]]
      flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1]]]
      stress := #v[#v[2, 2, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1]]]
      dualStress := #v[#v[0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, 1, 0], #v[0, 0, 0]]]
      flexes := 1
      stresses := 1
      index := 0 }
  kind := #v[.cable, .cable, .strut]
  prestress := #v[2, 2, -1]
  stable := false
  low := #v[#v[1]]
  pivots := #v[-1]
theorem tautClaimedUnstable_faults : tautClaimedUnstable.faults = [.pivotNotPositive] := by decide +kernel

/-- Cables asked to push. -/
def pushedCables : PrestressCert 2 3 3 1 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (0, 2)]
      pos := #v[#v[0, 0], #v[1, 0], #v[2, 0]]
      flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1]]]
      stress := #v[#v[2, 2, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1]]]
      dualStress := #v[#v[0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, 1, 0], #v[0, 0, 0]]]
      flexes := 1
      stresses := 1
      index := 0 }
  kind := #v[.cable, .cable, .strut]
  prestress := #v[-2, -2, 1]
  stable := false
  low := #v[#v[1]]
  pivots := #v[1]
theorem pushedCables_faults : pushedCables.faults = [.memberSign] := by decide +kernel

/-- One cable pulls harder than the other. -/
def tautUnbalanced : PrestressCert 2 3 3 1 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (0, 2)]
      pos := #v[#v[0, 0], #v[1, 0], #v[2, 0]]
      flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1]]]
      stress := #v[#v[2, 2, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1]]]
      dualStress := #v[#v[0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, 1, 0], #v[0, 0, 0]]]
      flexes := 1
      stresses := 1
      index := 0 }
  kind := #v[.cable, .cable, .strut]
  prestress := #v[3, 2, -1]
  stable := true
  low := #v[#v[1]]
  pivots := #v[1]
theorem tautUnbalanced_faults : tautUnbalanced.faults = [.prestressUnbalanced] := by decide +kernel

/-- The factor has an entry above the diagonal. -/
def chainNotTriangular : PrestressCert 2 4 4 2 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (2, 3), (0, 3)]
      pos := #v[#v[0, 0], #v[1, 0], #v[2, 0], #v[3, 0]]
      flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1], #v[0, 0]], #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 1]]]
      stress := #v[#v[3, 3, 3, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1], #v[0, 0]], #v[#v[0, 2], #v[0, -3], #v[0, 0], #v[0, 1]]]
      dualStress := #v[#v[0, 0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0, 0], #v[0, 0, 0, 0]], #v[#v[1, 0, 0, 0], #v[0, 0, 0, 0]],
          #v[#v[1, 1, 0, 0], #v[0, 0, 0, 0]], #v[#v[1, 1, 1, 0], #v[0, 0, 0, 0]]]
      flexes := 2
      stresses := 1
      index := 1 }
  kind := #v[.cable, .cable, .cable, .strut]
  prestress := #v[3, 3, 3, -1]
  stable := true
  low := #v[#v[1, 1], #v[-1/2, 1]]
  pivots := #v[6, 1/2]
theorem chainNotTriangular_faults : chainNotTriangular.faults = [.notTriangular, .factorMismatch] := by decide +kernel

/-- A pivot is wrong. -/
def chainWrongPivot : PrestressCert 2 4 4 2 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (2, 3), (0, 3)]
      pos := #v[#v[0, 0], #v[1, 0], #v[2, 0], #v[3, 0]]
      flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1], #v[0, 0]], #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 1]]]
      stress := #v[#v[3, 3, 3, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1], #v[0, 0]], #v[#v[0, 2], #v[0, -3], #v[0, 0], #v[0, 1]]]
      dualStress := #v[#v[0, 0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0, 0], #v[0, 0, 0, 0]], #v[#v[1, 0, 0, 0], #v[0, 0, 0, 0]],
          #v[#v[1, 1, 0, 0], #v[0, 0, 0, 0]], #v[#v[1, 1, 1, 0], #v[0, 0, 0, 0]]]
      flexes := 2
      stresses := 1
      index := 1 }
  kind := #v[.cable, .cable, .cable, .strut]
  prestress := #v[3, 3, 3, -1]
  stable := true
  low := #v[#v[1, 0], #v[-1/2, 1]]
  pivots := #v[6, 7]
theorem chainWrongPivot_faults : chainWrongPivot.faults = [.factorMismatch] := by decide +kernel

/-- A frame with no flex to stiffen. -/
def crossWithoutFlex : PrestressCert 2 4 6 0 1 where
  frame := {
      ends := #v[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
      pos := #v[#v[0, 0], #v[1, 0], #v[1, 1], #v[0, 1]]
      flex := #v[]
      stress := #v[#v[1, 1, 1, 1, -1, -1]]
      dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0], #v[0, 0]]],
          #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0], #v[0, 0]]]]
      dualFlex := #v[]
      dualStress := #v[#v[0, 0, 0, 0, 0, -1]]
      inverse := #v[#v[#v[0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]], #v[#v[1, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]],
          #v[#v[0, -1, 0, 0, 1, 0], #v[0, 1, 0, 0, 0, 0]], #v[#v[0, -1, -1, 0, 1, 0], #v[0, 0, 0, 1, 0, 0]]]
      flexes := 0
      stresses := 1
      index := -1 }
  kind := #v[.cable, .cable, .cable, .cable, .strut, .strut]
  prestress := #v[1, 1, 1, 1, -1, -1]
  stable := true
  low := #v[]
  pivots := #v[]
theorem crossWithoutFlex_faults : crossWithoutFlex.faults = [.noFlex] := by decide +kernel

/-- Struts and cables exchanged: the energy is no longer bounded below. -/
def crossGlobalReversed : GlobalCert 2 4 6 1 where
  ends := #v[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
  pos := #v[#v[1, 1], #v[-1, 1], #v[-1, -1], #v[1, -1]]
  kind := #v[.strut, .strut, .strut, .strut, .cable, .cable]
  prestress := #v[-1, -1, -1, -1, 1, 1]
  weights := #v[-1]
  squares := #v[#v[1, -1, 1, -1]]
  lift := #v[#v[1/4], #v[-1/4], #v[1/4], #v[-1/4]]
  affine0 := #v[1/4, 1/4, 1/4, 1/4]
  affine := #v[#v[1/4, -1/4, -1/4, 1/4], #v[1/4, 1/4, -1/4, -1/4]]
  conic := #v[#v[#v[1/4, 0, 0, 0, 0, 0], #v[-1/8, -1/8, 0, 0, 1/8, 0]],
      #v[#v[-1/8, -1/8, 0, 0, 1/8, 0], #v[0, 1/4, 0, 0, 0, 0]]]
theorem crossGlobalReversed_faults : crossGlobalReversed.faults = [.weightNotPositive] := by decide +kernel

/-- One cable force is wrong. -/
def crossGlobalWrongForce : GlobalCert 2 4 6 1 where
  ends := #v[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
  pos := #v[#v[1, 1], #v[-1, 1], #v[-1, -1], #v[1, -1]]
  kind := #v[.cable, .cable, .cable, .cable, .strut, .strut]
  prestress := #v[2, 1, 1, 1, -1, -1]
  weights := #v[1]
  squares := #v[#v[1, -1, 1, -1]]
  lift := #v[#v[1/4], #v[-1/4], #v[1/4], #v[-1/4]]
  affine0 := #v[1/4, 1/4, 1/4, 1/4]
  affine := #v[#v[1/4, -1/4, -1/4, 1/4], #v[1/4, 1/4, -1/4, -1/4]]
  conic := #v[#v[#v[1/4, 0, 0, 0, 0, 0], #v[-1/8, -1/8, 0, 0, 1/8, 0]],
      #v[#v[-1/8, -1/8, 0, 0, 1/8, 0], #v[0, 1/4, 0, 0, 0, 0]]]
theorem crossGlobalWrongForce_faults : crossGlobalWrongForce.faults = [.prestressUnbalanced, .squareMismatch] := by decide +kernel

/-- A pushing member declared a cable. -/
def crossGlobalWrongKind : GlobalCert 2 4 6 1 where
  ends := #v[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
  pos := #v[#v[1, 1], #v[-1, 1], #v[-1, -1], #v[1, -1]]
  kind := #v[.cable, .cable, .cable, .cable, .cable, .strut]
  prestress := #v[1, 1, 1, 1, -1, -1]
  weights := #v[1]
  squares := #v[#v[1, -1, 1, -1]]
  lift := #v[#v[1/4], #v[-1/4], #v[1/4], #v[-1/4]]
  affine0 := #v[1/4, 1/4, 1/4, 1/4]
  affine := #v[#v[1/4, -1/4, -1/4, 1/4], #v[1/4, 1/4, -1/4, -1/4]]
  conic := #v[#v[#v[1/4, 0, 0, 0, 0, 0], #v[-1/8, -1/8, 0, 0, 1/8, 0]],
      #v[#v[-1/8, -1/8, 0, 0, 1/8, 0], #v[0, 1/4, 0, 0, 0, 0]]]
theorem crossGlobalWrongKind_faults : crossGlobalWrongKind.faults = [.memberSign] := by decide +kernel

/-- The rank condition is not met. -/
def crossGlobalWrongLift : GlobalCert 2 4 6 1 where
  ends := #v[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
  pos := #v[#v[1, 1], #v[-1, 1], #v[-1, -1], #v[1, -1]]
  kind := #v[.cable, .cable, .cable, .cable, .strut, .strut]
  prestress := #v[1, 1, 1, 1, -1, -1]
  weights := #v[1]
  squares := #v[#v[1, -1, 1, -1]]
  lift := #v[#v[1], #v[-1/4], #v[1/4], #v[-1/4]]
  affine0 := #v[1/4, 1/4, 1/4, 1/4]
  affine := #v[#v[1/4, -1/4, -1/4, 1/4], #v[1/4, 1/4, -1/4, -1/4]]
  conic := #v[#v[#v[1/4, 0, 0, 0, 0, 0], #v[-1/8, -1/8, 0, 0, 1/8, 0]],
      #v[#v[-1/8, -1/8, 0, 0, 1/8, 0], #v[0, 1/4, 0, 0, 0, 0]]]
theorem crossGlobalWrongLift_faults : crossGlobalWrongLift.faults = [.affineKernelOpen] := by decide +kernel

/-- The direction condition is not met. -/
def crossGlobalWrongConic : GlobalCert 2 4 6 1 where
  ends := #v[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
  pos := #v[#v[1, 1], #v[-1, 1], #v[-1, -1], #v[1, -1]]
  kind := #v[.cable, .cable, .cable, .cable, .strut, .strut]
  prestress := #v[1, 1, 1, 1, -1, -1]
  weights := #v[1]
  squares := #v[#v[1, -1, 1, -1]]
  lift := #v[#v[1/4], #v[-1/4], #v[1/4], #v[-1/4]]
  affine0 := #v[1/4, 1/4, 1/4, 1/4]
  affine := #v[#v[1/4, -1/4, -1/4, 1/4], #v[1/4, 1/4, -1/4, -1/4]]
  conic := #v[#v[#v[1/4, 0, 0, 0, 0, 0], #v[-1/8, -1/8, 0, 0, 1, 0]],
      #v[#v[-1/8, -1/8, 0, 0, 1/8, 0], #v[0, 1/4, 0, 0, 0, 0]]]
theorem crossGlobalWrongConic_faults : crossGlobalWrongConic.faults = [.conicOpen] := by decide +kernel

end RigidityCollapse.Suite
