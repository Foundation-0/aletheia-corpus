import RigidityCollapse.Checker
/-
Certificates about falling frames.
Rendered from certificates.json by verify_rigidity_collapse.py --render. Do not edit by hand.
-/
namespace RigidityCollapse.Suite

/-- Two-bay truss: the middle support goes first, the outer pair yields together and is then cut. It falls straight down. -/
def trussInwardFirst : TrajectoryCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  gravity := 10
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, true, true, false, false]
        tension := #v[0, 0, 5, 0, -10, -10, 0]
        reaction := #v[#v[0, 10], #v[0, 30], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[15/2, 15/2, -10, -15, 5, 5, -15]
        reaction := #v[#v[0, 25], #v[0, 0], #v[0, 25], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[3, 3, -4, -6, 2, 2, -6]
        reaction := #v[#v[0, 10], #v[0, 0], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -3/50], #v[0, -3/50], #v[2, -3/50], #v[-1, 47/50], #v[1, 47/50]]
        vel := #v[#v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5]] },
      {
        dt := 1/10
        members := #v[false, false, true, true, true, true, true]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -11/50], #v[0, -11/50], #v[2, -11/50], #v[-1, 39/50], #v[1, 39/50]]
        vel := #v[#v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5]] },
      {
        dt := 1/10
        members := #v[false, false, false, false, false, false, false]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -12/25], #v[0, -12/25], #v[2, -12/25], #v[-1, 13/25], #v[1, 13/25]]
        vel := #v[#v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5]] }]
theorem trussInwardFirst_faults : trussInwardFirst.faults = [] := by decide +kernel
theorem trussInwardFirst_claim : trussInwardFirst.Claim := trussInwardFirst.sound trussInwardFirst_faults

/-- A frame without symmetry on two supports, both cut in the same step: no drift. -/
def lopsidedBothAtOnce : TrajectoryCert 3 3 where
  ends := #v[(0, 1), (1, 2), (0, 2)]
  mass := #v[1, 2, 3]
  gravity := 10
  pos := #v[#v[0, 0], #v[4, 0], #v[1, 2]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/5
        members := #v[true, true, true]
        supports := #v[true, true, false]
        tension := #v[45/16, -15/4, -45/4]
        reaction := #v[#v[0, 65/2], #v[0, 55/2], #v[0, 0]]
        pos := #v[#v[0, 0], #v[4, 0], #v[1, 2]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/5
        members := #v[true, true, true]
        supports := #v[false, false, false]
        tension := #v[0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[0, -2/5], #v[4, -2/5], #v[1, 8/5]]
        vel := #v[#v[0, -2], #v[0, -2], #v[0, -2]] },
      {
        dt := 1/5
        members := #v[true, true, true]
        supports := #v[false, false, false]
        tension := #v[0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[0, -6/5], #v[4, -6/5], #v[1, 4/5]]
        vel := #v[#v[0, -4], #v[0, -4], #v[0, -4]] }]
theorem lopsidedBothAtOnce_faults : lopsidedBothAtOnce.faults = [] := by decide +kernel
theorem lopsidedBothAtOnce_claim : lopsidedBothAtOnce.Claim := lopsidedBothAtOnce.sound lopsidedBothAtOnce_faults

/-- An arch whose feet push outward on level supports: the two thrusts cancel. -/
def archThrust : TrajectoryCert 3 2 where
  ends := #v[(0, 2), (1, 2)]
  mass := #v[1, 1, 2]
  gravity := 10
  pos := #v[#v[-1, 0], #v[1, 0], #v[0, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/2
        members := #v[true, true]
        supports := #v[true, true, false]
        tension := #v[-10, -10]
        reaction := #v[#v[10, 20], #v[-10, 20], #v[0, 0]]
        pos := #v[#v[-1, 0], #v[1, 0], #v[0, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/2
        members := #v[true, true]
        supports := #v[false, false, false]
        tension := #v[0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-1, -5/2], #v[1, -5/2], #v[0, -3/2]]
        vel := #v[#v[0, -5], #v[0, -5], #v[0, -5]] }]
theorem archThrust_faults : archThrust.faults = [] := by decide +kernel
theorem archThrust_claim : archThrust.Claim := archThrust.sound archThrust_faults

/-- Two-bay truss with every cut made in mirror pairs. -/
def trussMirrorCuts : MirrorCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  swapMass := #v[2, 1, 0, 4, 3]
  swapMember := #v[1, 0, 2, 6, 5, 4, 3]
  schedule := [(#v[true, true, true, true, true, true, true], #v[true, true, true, false, false]),
      (#v[true, true, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, false, false, true], #v[false, false, false, false, false])]
theorem trussMirrorCuts_faults : trussMirrorCuts.faults = [] := by decide +kernel
theorem trussMirrorCuts_claim : trussMirrorCuts.Claim := trussMirrorCuts.sound trussMirrorCuts_faults

/-- Two-storey braced frame: lower braces, then lower columns, in mirror pairs. -/
def towerMirrorCuts : MirrorCert 6 10 where
  ends := #v[(0, 2), (1, 3), (2, 4), (3, 5), (2, 3), (4, 5), (0, 3), (1, 2), (2, 5), (3, 4)]
  mass := #v[5, 5, 4, 4, 2, 2]
  pos := #v[#v[-1, 0], #v[1, 0], #v[-1, 1], #v[1, 1], #v[-1, 2], #v[1, 2]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  swapMass := #v[1, 0, 3, 2, 5, 4]
  swapMember := #v[1, 0, 3, 2, 4, 5, 7, 6, 9, 8]
  schedule := [(#v[true, true, true, true, true, true, true, true, true, true], #v[true, true, false, false, false, false]),
      (#v[true, true, true, true, true, true, false, false, true, true], #v[true, true, false, false, false, false]),
      (#v[false, false, true, true, true, true, false, false, true, true],
        #v[false, false, false, false, false, false])]
theorem towerMirrorCuts_faults : towerMirrorCuts.faults = [] := by decide +kernel
theorem towerMirrorCuts_claim : towerMirrorCuts.Claim := towerMirrorCuts.sound towerMirrorCuts_faults

/-- Both remaining supports stand right of the centre and carry the full weight: moment 180, at least M g d = 100. -/
def oneSideHeld : OneSidedCert 2 where
  mass := 10
  gravity := 10
  sink := 0
  arm := 1
  offset := #v[1, 3]
  reaction := #v[60, 40]
  moment := 180
theorem oneSideHeld_faults : oneSideHeld.faults = [] := by decide +kernel
theorem oneSideHeld_claim : oneSideHeld.Claim := oneSideHeld.sound oneSideHeld_faults

/-- The frame sinks with acceleration 4: moment 80, at least M (g - a) d = 60. -/
def oneSideSinking : OneSidedCert 2 where
  mass := 10
  gravity := 10
  sink := 4
  arm := 1
  offset := #v[1, 3]
  reaction := #v[50, 10]
  moment := 80
theorem oneSideSinking_faults : oneSideSinking.faults = [] := by decide +kernel
theorem oneSideSinking_claim : oneSideSinking.Claim := oneSideSinking.sound oneSideSinking_faults

/-- Uniform beam released at one end: the other support drops at once to a quarter of the weight, 30 of 120. -/
def beamRelease : ReleaseCert where
  mass := 12
  inertia := 4
  gravity := 10
  arm := 1
  spinUp := 15/2
  reaction := 30
  held := none
theorem beamRelease_faults : beamRelease.faults = [] := by decide +kernel
theorem beamRelease_claim : beamRelease.Claim := beamRelease.sound beamRelease_faults

/-- The support also holds sideways, 1 below the centre: it pushes back with -360/7. -/
def beamReleaseHeld : ReleaseCert where
  mass := 12
  inertia := 4
  gravity := 10
  arm := 1
  spinUp := 30/7
  reaction := 480/7
  held := some (1, -360/7)
theorem beamReleaseHeld_faults : beamReleaseHeld.faults = [] := by decide +kernel
theorem beamReleaseHeld_claim : beamReleaseHeld.Claim := beamReleaseHeld.sound beamReleaseHeld_faults

/-- The column at -3 is gone. The least counter-cut is the whole column at 3. -/
def mirrorColumnLeast : CounterCutCert 3 where
  offset := #v[-1, 1, 3]
  force := #v[10, 10, 10]
  cut := #v[0, 0, 10]
  price := 1/3
  limitPrice := #v[0, 0, 0]
  total := 10
theorem mirrorColumnLeast_faults : mirrorColumnLeast.faults = [] := by decide +kernel
theorem mirrorColumnLeast_claim : mirrorColumnLeast.Claim := mirrorColumnLeast.sound mirrorColumnLeast_faults

/-- The outermost column is too weak, so the least counter-cut takes two columns. -/
def counterCutShared : CounterCutCert 4 where
  offset := #v[-1, 1, 2, 3]
  force := #v[10, 10, 10, 5]
  cut := #v[0, 0, 10, 5]
  price := 1/2
  limitPrice := #v[0, 0, 0, 1/2]
  total := 15
theorem counterCutShared_faults : counterCutShared.faults = [] := by decide +kernel
theorem counterCutShared_claim : counterCutShared.Claim := counterCutShared.sound counterCutShared_faults

/-- The counter-cut comes two steps late: two steps stop the rotation and a tilt of 3/100 stays. -/
def lateCounterCut : DelayCert where
  inertia := 400
  dt := 1/10
  moment := 300
  counter := 300
  wait := 2
  hold := 2
  tilt := 3/100
theorem lateCounterCut_faults : lateCounterCut.faults = [] := by decide +kernel
theorem lateCounterCut_claim : lateCounterCut.Claim := lateCounterCut.sound lateCounterCut_faults

/-- A weaker counter-moment needs five steps. -/
def lateWeakCounterCut : DelayCert where
  inertia := 400
  dt := 1/10
  moment := 300
  counter := 140
  wait := 2
  hold := 5
  tilt := 9/200
theorem lateWeakCounterCut_faults : lateWeakCounterCut.faults = [] := by decide +kernel
theorem lateWeakCounterCut_claim : lateWeakCounterCut.Claim := lateWeakCounterCut.sound lateWeakCounterCut_faults

/-- Time step 1/100, 100 steps of fall: the mirror cut may come at most 1 step late if the tilt must stay within 1/100. -/
def latestMirrorCut : LatestCert where
  inertia := 400
  dt := 1/100
  moment := 300
  fall := 100
  limit := 1/100
  delay := 1
theorem latestMirrorCut_faults : latestMirrorCut.faults = [] := by decide +kernel
theorem latestMirrorCut_claim : latestMirrorCut.Claim := latestMirrorCut.sound latestMirrorCut_faults

/-- With a tilt limit of 1/10 it may come 12 steps late. -/
def latestMirrorCutLoose : LatestCert where
  inertia := 400
  dt := 1/100
  moment := 300
  fall := 100
  limit := 1/10
  delay := 12
theorem latestMirrorCutLoose_faults : latestMirrorCutLoose.faults = [] := by decide +kernel
theorem latestMirrorCutLoose_claim : latestMirrorCutLoose.Claim := latestMirrorCutLoose.sound latestMirrorCutLoose_faults

/-- The same frame with one support cut first: the other one overturns it. -/
def lopsidedOneFirst : TrajectoryCert 3 3 where
  ends := #v[(0, 1), (1, 2), (0, 2)]
  mass := #v[1, 2, 3]
  gravity := 10
  pos := #v[#v[0, 0], #v[4, 0], #v[1, 2]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/5
        members := #v[true, true, true]
        supports := #v[true, true, false]
        tension := #v[45/16, -15/4, -45/4]
        reaction := #v[#v[0, 65/2], #v[0, 55/2], #v[0, 0]]
        pos := #v[#v[0, 0], #v[4, 0], #v[1, 2]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/5
        members := #v[true, true, true]
        supports := #v[false, true, false]
        tension := #v[0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 20], #v[0, 0]]
        pos := #v[#v[0, -2/5], #v[4, 0], #v[1, 8/5]]
        vel := #v[#v[0, -2], #v[0, 0], #v[0, -2]] },
      {
        dt := 1/5
        members := #v[true, true, true]
        supports := #v[false, true, false]
        tension := #v[0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 20], #v[0, 0]]
        pos := #v[#v[0, -6/5], #v[4, 0], #v[1, 4/5]]
        vel := #v[#v[0, -4], #v[0, 0], #v[0, -4]] }]
theorem lopsidedOneFirst_faults : lopsidedOneFirst.faults = [.baseMomentOpen] := by decide +kernel

/-- A joint without mass. -/
def trussHeavyless : TrajectoryCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[0, 1, 1, 1, 1]
  gravity := 10
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, true, true, false, false]
        tension := #v[0, 0, 5, 0, -10, -10, 0]
        reaction := #v[#v[0, 10], #v[0, 30], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[15/2, 15/2, -10, -15, 5, 5, -15]
        reaction := #v[#v[0, 25], #v[0, 0], #v[0, 25], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[3, 3, -4, -6, 2, 2, -6]
        reaction := #v[#v[0, 10], #v[0, 0], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -3/50], #v[0, -3/50], #v[2, -3/50], #v[-1, 47/50], #v[1, 47/50]]
        vel := #v[#v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5]] },
      {
        dt := 1/10
        members := #v[false, false, true, true, true, true, true]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -11/50], #v[0, -11/50], #v[2, -11/50], #v[-1, 39/50], #v[1, 39/50]]
        vel := #v[#v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5]] },
      {
        dt := 1/10
        members := #v[false, false, false, false, false, false, false]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -12/25], #v[0, -12/25], #v[2, -12/25], #v[-1, 13/25], #v[1, 13/25]]
        vel := #v[#v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5]] }]
theorem trussHeavyless_faults : trussHeavyless.faults = [.massNotPositive, .baseMomentOpen, .stateMismatch] := by decide +kernel

/-- A time step of negative length. -/
def trussBackward : TrajectoryCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  gravity := 10
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, true, true, false, false]
        tension := #v[0, 0, 5, 0, -10, -10, 0]
        reaction := #v[#v[0, 10], #v[0, 30], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[15/2, 15/2, -10, -15, 5, 5, -15]
        reaction := #v[#v[0, 25], #v[0, 0], #v[0, 25], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[3, 3, -4, -6, 2, 2, -6]
        reaction := #v[#v[0, 10], #v[0, 0], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -3/50], #v[0, -3/50], #v[2, -3/50], #v[-1, 47/50], #v[1, 47/50]]
        vel := #v[#v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5]] },
      {
        dt := 1/10
        members := #v[false, false, true, true, true, true, true]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -11/50], #v[0, -11/50], #v[2, -11/50], #v[-1, 39/50], #v[1, 39/50]]
        vel := #v[#v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5]] },
      {
        dt := -1/10
        members := #v[false, false, false, false, false, false, false]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -12/25], #v[0, -12/25], #v[2, -12/25], #v[-1, 13/25], #v[1, 13/25]]
        vel := #v[#v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5]] }]
theorem trussBackward_faults : trussBackward.faults = [.stepNotPositive, .stateMismatch] := by decide +kernel

/-- A removed member still pulls. -/
def trussGhostMember : TrajectoryCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  gravity := 10
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, true, true, false, false]
        tension := #v[0, 0, 5, 0, -10, -10, 0]
        reaction := #v[#v[0, 10], #v[0, 30], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[15/2, 15/2, -10, -15, 5, 5, -15]
        reaction := #v[#v[0, 25], #v[0, 0], #v[0, 25], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[3, 3, -4, -6, 2, 2, -6]
        reaction := #v[#v[0, 10], #v[0, 0], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -3/50], #v[0, -3/50], #v[2, -3/50], #v[-1, 47/50], #v[1, 47/50]]
        vel := #v[#v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5]] },
      {
        dt := 1/10
        members := #v[false, false, true, true, true, true, true]
        supports := #v[false, false, false, false, false]
        tension := #v[1, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -11/50], #v[0, -11/50], #v[2, -11/50], #v[-1, 39/50], #v[1, 39/50]]
        vel := #v[#v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5]] },
      {
        dt := 1/10
        members := #v[false, false, false, false, false, false, false]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -12/25], #v[0, -12/25], #v[2, -12/25], #v[-1, 13/25], #v[1, 13/25]]
        vel := #v[#v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5]] }]
theorem trussGhostMember_faults : trussGhostMember.faults = [.removedMemberLoaded, .stateMismatch] := by decide +kernel

/-- Removed supports still push. -/
def trussGhostSupport : TrajectoryCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  gravity := 10
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, true, true, false, false]
        tension := #v[0, 0, 5, 0, -10, -10, 0]
        reaction := #v[#v[0, 10], #v[0, 30], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[15/2, 15/2, -10, -15, 5, 5, -15]
        reaction := #v[#v[0, 25], #v[0, 0], #v[0, 25], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[3, 3, -4, -6, 2, 2, -6]
        reaction := #v[#v[0, 10], #v[0, 0], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -3/50], #v[0, -3/50], #v[2, -3/50], #v[-1, 47/50], #v[1, 47/50]]
        vel := #v[#v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5]] },
      {
        dt := 1/10
        members := #v[false, false, true, true, true, true, true]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 1], #v[0, 0], #v[0, 1], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -11/50], #v[0, -11/50], #v[2, -11/50], #v[-1, 39/50], #v[1, 39/50]]
        vel := #v[#v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5]] },
      {
        dt := 1/10
        members := #v[false, false, false, false, false, false, false]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -12/25], #v[0, -12/25], #v[2, -12/25], #v[-1, 13/25], #v[1, 13/25]]
        vel := #v[#v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5]] }]
theorem trussGhostSupport_faults : trussGhostSupport.faults = [.removedSupportLoaded, .stateMismatch] := by decide +kernel

/-- A removed member comes back. -/
def trussRestored : TrajectoryCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  gravity := 10
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, true, true, false, false]
        tension := #v[0, 0, 5, 0, -10, -10, 0]
        reaction := #v[#v[0, 10], #v[0, 30], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[15/2, 15/2, -10, -15, 5, 5, -15]
        reaction := #v[#v[0, 25], #v[0, 0], #v[0, 25], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[3, 3, -4, -6, 2, 2, -6]
        reaction := #v[#v[0, 10], #v[0, 0], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -3/50], #v[0, -3/50], #v[2, -3/50], #v[-1, 47/50], #v[1, 47/50]]
        vel := #v[#v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5]] },
      {
        dt := 1/10
        members := #v[false, false, true, true, true, true, true]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -11/50], #v[0, -11/50], #v[2, -11/50], #v[-1, 39/50], #v[1, 39/50]]
        vel := #v[#v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5]] },
      {
        dt := 1/10
        members := #v[true, false, false, false, false, false, false]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -12/25], #v[0, -12/25], #v[2, -12/25], #v[-1, 13/25], #v[1, 13/25]]
        vel := #v[#v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5]] }]
theorem trussRestored_faults : trussRestored.faults = [.restored] := by decide +kernel

/-- The recorded end position is shifted sideways. -/
def trussMoved : TrajectoryCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  gravity := 10
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, true, true, false, false]
        tension := #v[0, 0, 5, 0, -10, -10, 0]
        reaction := #v[#v[0, 10], #v[0, 30], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[15/2, 15/2, -10, -15, 5, 5, -15]
        reaction := #v[#v[0, 25], #v[0, 0], #v[0, 25], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
        vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] },
      {
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, false, true, false, false]
        tension := #v[3, 3, -4, -6, 2, 2, -6]
        reaction := #v[#v[0, 10], #v[0, 0], #v[0, 10], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -3/50], #v[0, -3/50], #v[2, -3/50], #v[-1, 47/50], #v[1, 47/50]]
        vel := #v[#v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5], #v[0, -3/5]] },
      {
        dt := 1/10
        members := #v[false, false, true, true, true, true, true]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -11/50], #v[0, -11/50], #v[2, -11/50], #v[-1, 39/50], #v[1, 39/50]]
        vel := #v[#v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5], #v[0, -8/5]] },
      {
        dt := 1/10
        members := #v[false, false, false, false, false, false, false]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-3, -12/25], #v[0, -12/25], #v[2, -12/25], #v[-1, 13/25], #v[1, 13/25]]
        vel := #v[#v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5], #v[0, -13/5]] }]
theorem trussMoved_faults : trussMoved.faults = [.stateMismatch] := by decide +kernel

/-- Two supports pull the frame down. -/
def trussAnchored : TrajectoryCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  gravity := 10
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[true, true, true, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, -5], #v[0, 60], #v[0, -5], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-2, -3/20], #v[0, 1/2], #v[2, -3/20], #v[-1, 9/10], #v[1, 9/10]]
        vel := #v[#v[0, -3/2], #v[0, 5], #v[0, -3/2], #v[0, -1], #v[0, -1]] }]
theorem trussAnchored_faults : trussAnchored.faults = [.supportPulls] := by decide +kernel

/-- The frame already moves sideways at the start. -/
def trussDrifting : TrajectoryCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  gravity := 10
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[1, 0], #v[1, 0], #v[1, 0], #v[1, 0], #v[1, 0]]
  steps := [{
        dt := 1/10
        members := #v[true, true, true, true, true, true, true]
        supports := #v[false, false, false, false, false]
        tension := #v[0, 0, 0, 0, 0, 0, 0]
        reaction := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
        pos := #v[#v[-19/10, -1/10], #v[1/10, -1/10], #v[21/10, -1/10], #v[-9/10, 9/10], #v[11/10, 9/10]]
        vel := #v[#v[1, -1], #v[1, -1], #v[1, -1], #v[1, -1], #v[1, -1]] }]
theorem trussDrifting_faults : trussDrifting.faults = [.startMoving] := by decide +kernel

/-- The two thrusts do not cancel. -/
def archPushedSideways : TrajectoryCert 3 2 where
  ends := #v[(0, 2), (1, 2)]
  mass := #v[1, 1, 2]
  gravity := 10
  pos := #v[#v[-1, 0], #v[1, 0], #v[0, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/2
        members := #v[true, true]
        supports := #v[true, true, false]
        tension := #v[-10, -10]
        reaction := #v[#v[10, 20], #v[-4, 20], #v[0, 0]]
        pos := #v[#v[-1, 0], #v[5/2, 0], #v[0, 1]]
        vel := #v[#v[0, 0], #v[3, 0], #v[0, 0]] }]
theorem archPushedSideways_faults : archPushedSideways.faults = [.horizontalImpulse] := by decide +kernel

/-- The thrusts cancel but act at different heights, which turns the frame. -/
def archOnSlope : TrajectoryCert 3 2 where
  ends := #v[(0, 2), (1, 2)]
  mass := #v[1, 1, 2]
  gravity := 10
  pos := #v[#v[-1, 0], #v[1, 1], #v[0, 2]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0]]
  steps := [{
        dt := 1/2
        members := #v[true, true]
        supports := #v[true, true, false]
        tension := #v[0, 0]
        reaction := #v[#v[10, 20], #v[-10, 20], #v[0, 0]]
        pos := #v[#v[3/2, 5/2], #v[-3/2, 7/2], #v[0, -1/2]]
        vel := #v[#v[5, 5], #v[-5, 5], #v[0, -5]] }]
theorem archOnSlope_faults : archOnSlope.faults = [.baseNotLevel] := by decide +kernel

/-- One outer support is cut without its partner. -/
def trussOneSideCut : MirrorCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  swapMass := #v[2, 1, 0, 4, 3]
  swapMember := #v[1, 0, 2, 6, 5, 4, 3]
  schedule := [(#v[true, true, true, true, true, true, true], #v[true, true, true, false, false]),
      (#v[true, true, true, true, true, true, true], #v[false, false, true, false, false]),
      (#v[false, false, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, false, false, true], #v[false, false, false, false, false])]
theorem trussOneSideCut_faults : trussOneSideCut.faults = [.cutsNotMirrored] := by decide +kernel

/-- One diagonal is cut without its partner. -/
def trussOneMemberCut : MirrorCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  swapMass := #v[2, 1, 0, 4, 3]
  swapMember := #v[1, 0, 2, 6, 5, 4, 3]
  schedule := [(#v[true, true, true, true, true, true, true], #v[true, true, true, false, false]),
      (#v[true, true, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, false, false, false], #v[false, false, false, false, false])]
theorem trussOneMemberCut_faults : trussOneMemberCut.faults = [.cutsNotMirrored] := by decide +kernel

/-- The partner table is not its own inverse. -/
def trussWrongPartner : MirrorCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  swapMass := #v[1, 1, 0, 4, 3]
  swapMember := #v[1, 0, 2, 6, 5, 4, 3]
  schedule := [(#v[true, true, true, true, true, true, true], #v[true, true, true, false, false]),
      (#v[true, true, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, false, false, true], #v[false, false, false, false, false])]
theorem trussWrongPartner_faults : trussWrongPartner.faults = [.notInvolution, .frameNotMirrored, .stateNotMirrored, .cutsNotMirrored] := by decide +kernel

/-- One side is heavier. -/
def trussHeavySide : MirrorCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[2, 1, 1, 1, 1]
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  swapMass := #v[2, 1, 0, 4, 3]
  swapMember := #v[1, 0, 2, 6, 5, 4, 3]
  schedule := [(#v[true, true, true, true, true, true, true], #v[true, true, true, false, false]),
      (#v[true, true, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, false, false, true], #v[false, false, false, false, false])]
theorem trussHeavySide_faults : trussHeavySide.faults = [.frameNotMirrored] := by decide +kernel

/-- One joint starts off its mirror position. -/
def trussLeaning : MirrorCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 1, 1, 1, 1]
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1/2, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  swapMass := #v[2, 1, 0, 4, 3]
  swapMember := #v[1, 0, 2, 6, 5, 4, 3]
  schedule := [(#v[true, true, true, true, true, true, true], #v[true, true, true, false, false]),
      (#v[true, true, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, false, false, true], #v[false, false, false, false, false])]
theorem trussLeaning_faults : trussLeaning.faults = [.stateNotMirrored] := by decide +kernel

/-- A joint without mass. -/
def trussMassless : MirrorCert 5 7 where
  ends := #v[(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
  mass := #v[1, 0, 1, 1, 1]
  pos := #v[#v[-2, 0], #v[0, 0], #v[2, 0], #v[-1, 1], #v[1, 1]]
  vel := #v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]
  swapMass := #v[2, 1, 0, 4, 3]
  swapMember := #v[1, 0, 2, 6, 5, 4, 3]
  schedule := [(#v[true, true, true, true, true, true, true], #v[true, true, true, false, false]),
      (#v[true, true, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, true, true, true], #v[true, false, true, false, false]),
      (#v[false, false, true, true, false, false, true], #v[false, false, false, false, false])]
theorem trussMassless_faults : trussMassless.faults = [.massNotPositive] := by decide +kernel

/-- The arm is zero. -/
def oneSideNoArm : OneSidedCert 2 where
  mass := 10
  gravity := 10
  sink := 0
  arm := 0
  offset := #v[1, 3]
  reaction := #v[60, 40]
  moment := 180
theorem oneSideNoArm_faults : oneSideNoArm.faults = [.parameterNotPositive] := by decide +kernel

/-- A support stands closer than the claimed arm. -/
def oneSideInside : OneSidedCert 2 where
  mass := 10
  gravity := 10
  sink := 0
  arm := 2
  offset := #v[1, 3]
  reaction := #v[60, 40]
  moment := 180
theorem oneSideInside_faults : oneSideInside.faults = [.supportInside] := by decide +kernel

/-- A support that pulls hides the moment. -/
def oneSidePulling : OneSidedCert 2 where
  mass := 10
  gravity := 10
  sink := 0
  arm := 1
  offset := #v[1, 3]
  reaction := #v[150, -50]
  moment := 0
theorem oneSidePulling_faults : oneSidePulling.faults = [.supportPulls] := by decide +kernel

/-- Weight and reactions do not match the acceleration. -/
def oneSideWrongBalance : OneSidedCert 2 where
  mass := 10
  gravity := 10
  sink := 1
  arm := 1
  offset := #v[1, 3]
  reaction := #v[60, 40]
  moment := 180
theorem oneSideWrongBalance_faults : oneSideWrongBalance.faults = [.balanceMismatch] := by decide +kernel

/-- The moment is claimed to be zero. -/
def oneSideNoMoment : OneSidedCert 2 where
  mass := 10
  gravity := 10
  sink := 0
  arm := 1
  offset := #v[1, 3]
  reaction := #v[60, 40]
  moment := 0
theorem oneSideNoMoment_faults : oneSideNoMoment.faults = [.momentMismatch] := by decide +kernel

/-- The support is claimed to keep carrying the full weight after release. -/
def beamKeepsLoad : ReleaseCert where
  mass := 12
  inertia := 4
  gravity := 10
  arm := 1
  spinUp := 30
  reaction := 120
  held := none
theorem beamKeepsLoad_faults : beamKeepsLoad.faults = [.releaseMismatch] := by decide +kernel

/-- The height below the centre is not positive. -/
def beamHeldAbove : ReleaseCert where
  mass := 12
  inertia := 4
  gravity := 10
  arm := 1
  spinUp := 15/2
  reaction := 30
  held := some (0, 0)
theorem beamHeldAbove_faults : beamHeldAbove.faults = [.parameterNotPositive] := by decide +kernel

/-- More is cut from a column than it carries. -/
def counterCutOverLimit : CounterCutCert 3 where
  offset := #v[-1, 1, 3]
  force := #v[10, 25, 5]
  cut := #v[0, 0, 10]
  price := 1/3
  limitPrice := #v[0, 0, 0]
  total := 10
theorem counterCutOverLimit_faults : counterCutOverLimit.faults = [.limitExceeded] := by decide +kernel

/-- A moment is left over. -/
def counterCutLeavesMoment : CounterCutCert 3 where
  offset := #v[-1, 1, 3]
  force := #v[10, 10, 10]
  cut := #v[0, 0, 9]
  price := 1/3
  limitPrice := #v[0, 0, 0]
  total := 9
theorem counterCutLeavesMoment_faults : counterCutLeavesMoment.faults = [.momentOpen] := by decide +kernel

/-- The total is claimed smaller than the cut. -/
def counterCutWrongTotal : CounterCutCert 3 where
  offset := #v[-1, 1, 3]
  force := #v[10, 10, 10]
  cut := #v[0, 0, 10]
  price := 1/3
  limitPrice := #v[0, 0, 0]
  total := 9
theorem counterCutWrongTotal_faults : counterCutWrongTotal.faults = [.totalMismatch] := by decide +kernel

/-- The prices break their own limits. -/
def counterCutBadPrice : CounterCutCert 3 where
  offset := #v[-1, 1, 3]
  force := #v[10, 10, 10]
  cut := #v[0, 0, 10]
  price := 1/2
  limitPrice := #v[0, 0, 0]
  total := 10
theorem counterCutBadPrice_faults : counterCutBadPrice.faults = [.priceInfeasible] := by decide +kernel

/-- The inner column is cut as well, which is not least. -/
def counterCutWasteful : CounterCutCert 3 where
  offset := #v[-1, 1, 3]
  force := #v[10, 30, 10]
  cut := #v[0, 30, 20/3]
  price := 1/3
  limitPrice := #v[0, 0, 0]
  total := 110/3
theorem counterCutWasteful_faults : counterCutWasteful.faults = [.notLeast] := by decide +kernel

/-- There is no counter-moment. -/
def delayNoCounter : DelayCert where
  inertia := 400
  dt := 1/10
  moment := 300
  counter := 0
  wait := 2
  hold := 2
  tilt := 21/400
theorem delayNoCounter_faults : delayNoCounter.faults = [.parameterNotPositive, .notStopped] := by decide +kernel

/-- One counter-step is claimed to be enough. -/
def delayTooShort : DelayCert where
  inertia := 400
  dt := 1/10
  moment := 300
  counter := 300
  wait := 2
  hold := 1
  tilt := 3/100
theorem delayTooShort_faults : delayTooShort.faults = [.notStopped] := by decide +kernel

/-- Three counter-steps are claimed to be the fewest. -/
def delayTooLong : DelayCert where
  inertia := 400
  dt := 1/10
  moment := 300
  counter := 300
  wait := 2
  hold := 3
  tilt := 9/400
theorem delayTooLong_faults : delayTooLong.faults = [.notShortest] := by decide +kernel

/-- The late counter-cut is claimed to leave no tilt. -/
def delayNoTilt : DelayCert where
  inertia := 400
  dt := 1/10
  moment := 300
  counter := 300
  wait := 2
  hold := 2
  tilt := 0
theorem delayNoTilt_faults : delayNoTilt.faults = [.tiltMismatch] := by decide +kernel

/-- Two steps are claimed to be within the limit. -/
def latestTooLate : LatestCert where
  inertia := 400
  dt := 1/100
  moment := 300
  fall := 100
  limit := 1/100
  delay := 2
theorem latestTooLate_faults : latestTooLate.faults = [.tiltExceeded] := by decide +kernel

/-- Zero steps are claimed to be the longest delay. -/
def latestTooEarly : LatestCert where
  inertia := 400
  dt := 1/100
  moment := 300
  fall := 100
  limit := 1/100
  delay := 0
theorem latestTooEarly_faults : latestTooEarly.faults = [.notLatest] := by decide +kernel

end RigidityCollapse.Suite
