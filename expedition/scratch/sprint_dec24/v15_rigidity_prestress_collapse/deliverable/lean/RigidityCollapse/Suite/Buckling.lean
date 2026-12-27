import RigidityCollapse.Checker
/-
Certificates about columns and the cusp.
Rendered from certificates.json by verify_rigidity_collapse.py --render. Do not edit by hand.
-/
namespace RigidityCollapse.Suite

/-- Two links, k = 3, L = 2, critical load 3: stable at load 5/2. -/
def twoLinksBelow : ColumnCert 1 where
  spring := 3
  link := 2
  load := 5/2
  evidence := .stable #v[#v[1]] #v[1/4]
theorem twoLinksBelow_faults : twoLinksBelow.faults = [] := by decide +kernel
theorem twoLinksBelow_claim : twoLinksBelow.Claim := twoLinksBelow.sound twoLinksBelow_faults

/-- Two links: the critical load is exactly 2 k / L = 3. -/
def twoLinksCritical : ColumnCert 1 where
  spring := 3
  link := 2
  load := 3
  evidence := .critical #v[#v[1]] #v[0] #v[1]
theorem twoLinksCritical_faults : twoLinksCritical.faults = [] := by decide +kernel
theorem twoLinksCritical_claim : twoLinksCritical.Claim := twoLinksCritical.sound twoLinksCritical_faults

/-- Two links buckle at load 7/2. -/
def twoLinksAbove : ColumnCert 1 where
  spring := 3
  link := 2
  load := 7/2
  evidence := .buckled #v[1]
theorem twoLinksAbove_faults : twoLinksAbove.faults = [] := by decide +kernel
theorem twoLinksAbove_claim : twoLinksAbove.Claim := twoLinksAbove.sound twoLinksAbove_faults

/-- Three links, k = 3, L = 2: stable at load 1. -/
def threeLinksBelow : ColumnCert 2 where
  spring := 3
  link := 2
  load := 1
  evidence := .stable #v[#v[1, 0], #v[-10/11, 1]] #v[11/8, 21/88]
theorem threeLinksBelow_faults : threeLinksBelow.faults = [] := by decide +kernel
theorem threeLinksBelow_claim : threeLinksBelow.Claim := threeLinksBelow.sound threeLinksBelow_faults

/-- Three links: the critical load is exactly k / L = 3/2. -/
def threeLinksCritical : ColumnCert 2 where
  spring := 3
  link := 2
  load := 3/2
  evidence := .critical #v[#v[1, 0], #v[-1, 1]] #v[9/8, 0] #v[1, 1]
theorem threeLinksCritical_faults : threeLinksCritical.faults = [] := by decide +kernel
theorem threeLinksCritical_claim : threeLinksCritical.Claim := threeLinksCritical.sound threeLinksCritical_faults

/-- Three links buckle at load 2. -/
def threeLinksAbove : ColumnCert 2 where
  spring := 3
  link := 2
  load := 2
  evidence := .buckled #v[1, 1]
theorem threeLinksAbove_faults : threeLinksAbove.faults = [] := by decide +kernel
theorem threeLinksAbove_claim : threeLinksAbove.Claim := threeLinksAbove.sound threeLinksAbove_faults

/-- Four links, k = L = 1: stable at load 585/1000. The critical load 2 - sqrt 2 is irrational. -/
def fourLinksBelow : ColumnCert 3 where
  spring := 1
  link := 1
  load := 117/200
  evidence := .stable #v[#v[1, 0, 0], #v[-683/766, 1, 0], #v[100/383, -386578/273467, 1]] #v[383/200, 273467/306400, 25187/27346700]
theorem fourLinksBelow_faults : fourLinksBelow.faults = [] := by decide +kernel
theorem fourLinksBelow_claim : fourLinksBelow.Claim := fourLinksBelow.sound fourLinksBelow_faults

/-- Four links buckle at load 586/1000. -/
def fourLinksAbove : ColumnCert 3 where
  spring := 1
  link := 1
  load := 293/500
  evidence := .buckled #v[12, 17, 12]
theorem fourLinksAbove_faults : fourLinksAbove.faults = [] := by decide +kernel
theorem fourLinksAbove_claim : fourLinksAbove.Claim := fourLinksAbove.sound fourLinksAbove_faults

/-- Six links, k = L = 1: stable at load 267/1000. The critical load is 2 - sqrt 3. -/
def sixLinksBelow : ColumnCert 5 where
  spring := 1
  link := 1
  load := 267/1000
  evidence := .stable #v[#v[1, 0, 0, 0, 0], #v[-3733/4466, 1, 0, 0, 0], #v[500/2233, -12938578/10475867, 1, 0, 0],
        #v[0, 4466000/10475867, -26167833511/17430666348, 1, 0],
        #v[0, 0, 2618966750/4357666587, -38900843966084/22480055435605, 1]] #v[2233/1000, 10475867/8932000, 4357666587/5237933500, 4496011087121/6972266539200,
        34255262291679/22480055435605000]
theorem sixLinksBelow_faults : sixLinksBelow.faults = [] := by decide +kernel
theorem sixLinksBelow_claim : sixLinksBelow.Claim := sixLinksBelow.sound sixLinksBelow_faults

/-- Six links buckle at load 268/1000. -/
def sixLinksAbove : ColumnCert 5 where
  spring := 1
  link := 1
  load := 67/250
  evidence := .buckled #v[15, 26, 30, 26, 15]
theorem sixLinksAbove_faults : sixLinksAbove.faults = [] := by decide +kernel
theorem sixLinksAbove_claim : sixLinksAbove.Claim := sixLinksAbove.sound sixLinksAbove_faults

/-- A joint without a spring. -/
def noSpring : ColumnCert 1 where
  spring := 0
  link := 2
  load := 0
  evidence := .buckled #v[1]
theorem noSpring_faults : noSpring.faults = [.parameterNotPositive, .shapeEnergy] := by decide +kernel

/-- Three links at load 2 claimed stable. -/
def overloadClaimedStable : ColumnCert 2 where
  spring := 3
  link := 2
  load := 2
  evidence := .stable #v[#v[1, 0], #v[-8/7, 1]] #v[7/8, -15/56]
theorem overloadClaimedStable_faults : overloadClaimedStable.faults = [.pivotNotPositive] := by decide +kernel

/-- The second critical load 9/2 claimed to be the first. -/
def criticalTooHigh : ColumnCert 2 where
  spring := 3
  link := 2
  load := 9/2
  evidence := .critical #v[#v[1, 0], #v[1, 1]] #v[-3/8, 0] #v[1, -1]
theorem criticalTooHigh_faults : criticalTooHigh.faults = [.pivotNotPositive] := by decide +kernel

/-- A stable load claimed critical. -/
def criticalTooLow : ColumnCert 2 where
  spring := 3
  link := 2
  load := 1
  evidence := .critical #v[#v[1, 0], #v[-10/11, 1]] #v[11/8, 21/88] #v[1, 1]
theorem criticalTooLow_faults : criticalTooLow.faults = [.shapeEnergy] := by decide +kernel

/-- A buckled shape that is straight. -/
def buckledNowhere : ColumnCert 2 where
  spring := 3
  link := 2
  load := 2
  evidence := .buckled #v[0, 0]
theorem buckledNowhere_faults : buckledNowhere.faults = [.shapeZero, .shapeEnergy] := by decide +kernel

/-- Outside the wall: one equilibrium, between 2 and 5/2. -/
def oneWellOutside : CuspCert where
  a := 3
  b := 4
  evidence := .single 2 (5/2)
theorem oneWellOutside_faults : oneWellOutside.faults = [] := by decide +kernel
theorem oneWellOutside_claim : oneWellOutside.Claim := oneWellOutside.sound oneWellOutside_faults

/-- Negative a: one equilibrium. -/
def oneWellStiff : CuspCert where
  a := -1
  b := 2
  evidence := .single 0 2
theorem oneWellStiff_faults : oneWellStiff.faults = [] := by decide +kernel
theorem oneWellStiff_claim : oneWellStiff.Claim := oneWellStiff.sound oneWellStiff_faults

/-- On the wall: jump 3, released energy 27/4. -/
def foldAtTwo : CuspCert where
  a := 3
  b := 2
  evidence := .fold 1 3 (27/4)
theorem foldAtTwo_faults : foldAtTwo.faults = [] := by decide +kernel
theorem foldAtTwo_claim : foldAtTwo.Claim := foldAtTwo.sound foldAtTwo_faults

/-- On the wall: jump 3/2, released energy 27/64. -/
def foldAtQuarter : CuspCert where
  a := 3/4
  b := 1/4
  evidence := .fold (1/2) (3/2) (27/64)
theorem foldAtQuarter_faults : foldAtQuarter.faults = [] := by decide +kernel
theorem foldAtQuarter_claim : foldAtQuarter.Claim := foldAtQuarter.sound foldAtQuarter_faults

/-- Inside the wall: wells at -2 and 3, barrier at -1. -/
def twoWells : CuspCert where
  a := 7
  b := 6
  evidence := .wells (-2) (-1) 3 (3/4) 32
theorem twoWells_faults : twoWells.faults = [] := by decide +kernel
theorem twoWells_claim : twoWells.Claim := twoWells.sound twoWells_faults

/-- Inside the wall with three irrational equilibria. -/
def twoWellsIrrational : CuspCert where
  a := 3
  b := 1
  evidence := .signs (-2) (-1) 0 2
theorem twoWellsIrrational_faults : twoWellsIrrational.faults = [] := by decide +kernel
theorem twoWellsIrrational_claim : twoWellsIrrational.Claim := twoWellsIrrational.sound twoWellsIrrational_faults

/-- Just inside the wall at b = 2: three equilibria. -/
def justInside : CuspCert where
  a := 3
  b := 199/100
  evidence := .signs (-3/2) (-1) 0 (5/2)
theorem justInside_faults : justInside.faults = [] := by decide +kernel
theorem justInside_claim : justInside.Claim := justInside.sound justInside_faults

/-- Just outside the wall: only the far equilibrium is left. -/
def justOutside : CuspCert where
  a := 3
  b := 201/100
  evidence := .single 2 (201/100)
theorem justOutside_faults : justOutside.faults = [] := by decide +kernel
theorem justOutside_claim : justOutside.Claim := justOutside.sound justOutside_faults

/-- Inside the wall, claimed to have one equilibrium. -/
def insideClaimedSingle : CuspCert where
  a := 3
  b := 1
  evidence := .single 0 2
theorem insideClaimedSingle_faults : insideClaimedSingle.faults = [.regionMismatch] := by decide +kernel

/-- Outside the wall, claimed to have three equilibria. -/
def outsideClaimedWells : CuspCert where
  a := 3
  b := 4
  evidence := .signs (-2) (-1) 0 (5/2)
theorem outsideClaimedWells_faults : outsideClaimedWells.faults = [.regionMismatch, .signMismatch] := by decide +kernel

/-- The jump is claimed to be 2. -/
def foldWrongJump : CuspCert where
  a := 3
  b := 2
  evidence := .fold 1 2 (27/4)
theorem foldWrongJump_faults : foldWrongJump.faults = [.rootWrong] := by decide +kernel

/-- The released energy is claimed to be 6. -/
def foldWrongEnergy : CuspCert where
  a := 3
  b := 2
  evidence := .fold 1 3 6
theorem foldWrongEnergy_faults : foldWrongEnergy.faults = [.energyMismatch] := by decide +kernel

/-- The barrier is put at 0. -/
def wellsWrongRoot : CuspCert where
  a := 7
  b := 6
  evidence := .wells (-2) 0 3 (3/4) 32
theorem wellsWrongRoot_faults : wellsWrongRoot.faults = [.rootWrong, .energyMismatch] := by decide +kernel

/-- Barrier and well exchanged. -/
def wellsWrongOrder : CuspCert where
  a := 7
  b := 6
  evidence := .wells (-1) (-2) 3 (-3/4) (125/4)
theorem wellsWrongOrder_faults : wellsWrongOrder.faults = [.rootOrder] := by decide +kernel

/-- The bracket misses the equilibrium. -/
def bracketEmpty : CuspCert where
  a := 3
  b := 4
  evidence := .single 0 2
theorem bracketEmpty_faults : bracketEmpty.faults = [.signMismatch] := by decide +kernel

end RigidityCollapse.Suite
