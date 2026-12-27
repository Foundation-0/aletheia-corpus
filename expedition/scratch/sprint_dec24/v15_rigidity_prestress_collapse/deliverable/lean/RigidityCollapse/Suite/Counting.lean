import RigidityCollapse.Checker
/-
Certificates about flexes and self-stresses in the plane.
Rendered from certificates.json by verify_rigidity_collapse.py --render. Do not edit by hand.
-/
namespace RigidityCollapse.Suite

/-- A triangle: no flex, no self-stress. -/
def triangle : RigidityCert 2 3 3 0 0 where
  ends := #v[(0, 1), (1, 2), (0, 2)]
  pos := #v[#v[0, 0], #v[1, 0], #v[0, 1]]
  flex := #v[]
  stress := #v[]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[]
  dualStress := #v[]
  inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, -1, 1], #v[0, 0, 1]]]
  flexes := 0
  stresses := 0
  index := 0
theorem triangle_faults : triangle.faults = [] := by decide +kernel
theorem triangle_claim : triangle.Claim := triangle.sound triangle_faults

/-- Four bars in a square: one flex, no self-stress. -/
def openSquare : RigidityCert 2 4 4 1 0 where
  ends := #v[(0, 1), (1, 2), (2, 3), (0, 3)]
  pos := #v[#v[0, 0], #v[1, 0], #v[1, 1], #v[0, 1]]
  flex := #v[#v[#v[0, 0], #v[0, 0], #v[1, 0], #v[1, 0]]]
  stress := #v[]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[#v[#v[-1, -1], #v[0, 1], #v[1, 0], #v[0, 0]]]
  dualStress := #v[]
  inverse := #v[#v[#v[0, 0, 0, 0], #v[0, 0, 0, 0]], #v[#v[1, 0, 0, 0], #v[0, 0, 0, 0]], #v[#v[0, 0, 0, 0], #v[0, 1, 0, 0]],
      #v[#v[0, 0, -1, 0], #v[0, 0, 0, 1]]]
  flexes := 1
  stresses := 0
  index := 1
theorem openSquare_faults : openSquare.faults = [] := by decide +kernel
theorem openSquare_claim : openSquare.Claim := openSquare.sound openSquare_faults

/-- The square with both diagonals: no flex, one self-stress. -/
def bracedSquare : RigidityCert 2 4 6 0 1 where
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
  index := -1
theorem bracedSquare_faults : bracedSquare.faults = [] := by decide +kernel
theorem bracedSquare_claim : bracedSquare.Claim := bracedSquare.sound bracedSquare_faults

/-- A triangle pressed flat onto a line: the count says 0, and there is one flex and one self-stress. -/
def flatTriangle : RigidityCert 2 3 3 1 1 where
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
  index := 0
theorem flatTriangle_faults : flatTriangle.faults = [] := by decide +kernel
theorem flatTriangle_claim : flatTriangle.Claim := flatTriangle.sound flatTriangle_faults

/-- K(3,3) off every conic: no flex, no self-stress. -/
def k33General : RigidityCert 2 6 9 0 0 where
  ends := #v[(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
  pos := #v[#v[0, 0], #v[2, 0], #v[1, 2], #v[3, 1], #v[-1, 1], #v[1, -1]]
  flex := #v[]
  stress := #v[]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]],
        #v[#v[0, 1/2], #v[0, -1/2], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]],
        #v[#v[0, 1], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[]
  dualStress := #v[]
  inverse := #v[#v[#v[0, 0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0, 0]],
      #v[#v[1/4, -5/12, -1/6, -5/12, 1/4, -1/6, -1/6, -1/6, 1/9], #v[0, 0, 0, 0, 0, 0, 0, 0, 0]],
      #v[#v[1/2, 5/12, -1/12, -5/6, -1/4, -1/12, -1/3, 1/6, 1/18],
        #v[1/8, -5/24, -7/12, -5/24, 1/8, -7/12, -1/12, -1/12, 7/18]],
      #v[#v[3/8, 5/24, 1/12, -7/24, -1/8, 1/12, 1/12, 1/12, -1/18],
        #v[-1/8, -5/8, -1/4, 7/8, 3/8, -1/4, -1/4, -1/4, 1/6]],
      #v[#v[3/8, -1/8, -1/4, -5/8, -1/8, -1/4, -1/4, -1/4, 1/6],
        #v[3/8, 7/8, -1/4, -5/8, -1/8, -1/4, -1/4, -1/4, 1/6]],
      #v[#v[1/8, -5/24, 5/12, -5/24, 1/8, -7/12, -1/12, -1/12, 1/18],
        #v[1/8, -5/24, -7/12, -5/24, 1/8, -7/12, -1/12, -1/12, 1/18]]]
  flexes := 0
  stresses := 0
  index := 0
theorem k33General_faults : k33General.faults = [] := by decide +kernel
theorem k33General_claim : k33General.Claim := k33General.sound k33General_faults

/-- The same graph on the unit circle: one flex and one self-stress. -/
def k33Circle : RigidityCert 2 6 9 1 1 where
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
  index := 0
theorem k33Circle_faults : k33Circle.faults = [] := by decide +kernel
theorem k33Circle_claim : k33Circle.Claim := k33Circle.sound k33Circle_faults

/-- Two joints of one member coincide. -/
def zeroMember : RigidityCert 2 3 3 1 1 where
  ends := #v[(0, 1), (1, 2), (0, 2)]
  pos := #v[#v[0, 0], #v[0, 0], #v[1, 0]]
  flex := #v[#v[#v[0, 0], #v[0, 1], #v[0, 0]]]
  stress := #v[#v[1, 0, 0]]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, -1]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[#v[#v[0, -1], #v[0, 1], #v[0, 0]]]
  dualStress := #v[#v[1, 0, 0]]
  inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[0, -1, 1], #v[0, 0, 0]], #v[#v[0, 0, 1], #v[0, 0, 0]]]
  flexes := 1
  stresses := 1
  index := 0
theorem zeroMember_faults : zeroMember.faults = [.zeroLength] := by decide +kernel

/-- The open square claimed rigid. -/
def squareHidesFlex : RigidityCert 2 4 4 0 0 where
  ends := #v[(0, 1), (1, 2), (2, 3), (0, 3)]
  pos := #v[#v[0, 0], #v[1, 0], #v[1, 1], #v[0, 1]]
  flex := #v[]
  stress := #v[]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[]
  dualStress := #v[]
  inverse := #v[#v[#v[0, 0, 0, 0], #v[0, 0, 0, 0]], #v[#v[1, 0, 0, 0], #v[0, 0, 0, 0]], #v[#v[0, 0, 0, 0], #v[0, 1, 0, 0]],
      #v[#v[0, 0, -1, 0], #v[0, 0, 0, 1]]]
  flexes := 0
  stresses := 0
  index := 1
theorem squareHidesFlex_faults : squareHidesFlex.faults = [.motionsIncomplete] := by decide +kernel

/-- The braced square claimed free of self-stress. -/
def bracedHidesStress : RigidityCert 2 4 6 0 0 where
  ends := #v[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
  pos := #v[#v[0, 0], #v[1, 0], #v[1, 1], #v[0, 1]]
  flex := #v[]
  stress := #v[]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[]
  dualStress := #v[]
  inverse := #v[#v[#v[0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]], #v[#v[1, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0]],
      #v[#v[0, -1, 0, 0, 1, 0], #v[0, 1, 0, 0, 0, 0]], #v[#v[0, -1, -1, 0, 1, 0], #v[0, 0, 0, 1, 0, 0]]]
  flexes := 0
  stresses := 0
  index := -1
theorem bracedHidesStress_faults : bracedHidesStress.faults = [.stressesIncomplete] := by decide +kernel

/-- K(3,3) on the circle claimed rigid because the count is 0. -/
def k33CircleByCount : RigidityCert 2 6 9 0 0 where
  ends := #v[(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
  pos := #v[#v[1, 0], #v[0, 1], #v[-1, 0], #v[3/5, 4/5], #v[-3/5, 4/5], #v[0, -1]]
  flex := #v[]
  stress := #v[]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]],
        #v[#v[-1, 0], #v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]],
        #v[#v[-1, 1], #v[1, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[]
  dualStress := #v[]
  inverse := #v[#v[#v[0, 0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0, 0]],
      #v[#v[0, 0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0, 0, 0, 0, 0]],
      #v[#v[5/3, -5/12, 0, 10/3, 5/3, 0, -5/6, 5/6, 0], #v[-5/6, 5/6, 0, -5/3, -10/3, 0, 5/12, -5/3, 0]],
      #v[#v[1/2, 0, 0, 2, 0, 0, 0, 0, 0], #v[3/2, 0, 0, 1, 0, 0, 0, 0, 0]],
      #v[#v[0, -1/4, 0, 0, -1, 0, 0, 0, 0], #v[0, 3/4, 0, 0, -2, 0, 0, 0, 0]],
      #v[#v[0, 0, -1, 0, 0, 1/2, 0, 0, 0], #v[0, 0, 0, 0, 0, -1/2, 0, 0, 0]]]
  flexes := 0
  stresses := 0
  index := 0
theorem k33CircleByCount_faults : k33CircleByCount.faults = [.motionsIncomplete, .stressesIncomplete] := by decide +kernel

/-- The middle joint also moves along the line. -/
def flatWrongFlex : RigidityCert 2 3 3 1 1 where
  ends := #v[(0, 1), (1, 2), (0, 2)]
  pos := #v[#v[0, 0], #v[1, 0], #v[2, 0]]
  flex := #v[#v[#v[0, 0], #v[1, 1], #v[0, 1]]]
  stress := #v[#v[2, 2, -1]]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1]]]
  dualStress := #v[#v[0, 0, -1]]
  inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, 1, 0], #v[0, 0, 0]]]
  flexes := 1
  stresses := 1
  index := 0
theorem flatWrongFlex_faults : flatWrongFlex.faults = [.flexNotMotion, .motionsDependent, .motionsIncomplete] := by decide +kernel

/-- One force of the self-stress is wrong. -/
def flatWrongStress : RigidityCert 2 3 3 1 1 where
  ends := #v[(0, 1), (1, 2), (0, 2)]
  pos := #v[#v[0, 0], #v[1, 0], #v[2, 0]]
  flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1]]]
  stress := #v[#v[3, 2, -1]]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1]]]
  dualStress := #v[#v[0, 0, -1]]
  inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, 1, 0], #v[0, 0, 0]]]
  flexes := 1
  stresses := 1
  index := 0
theorem flatWrongStress_faults : flatWrongStress.faults = [.stressUnbalanced, .stressesIncomplete] := by decide +kernel

/-- A dual vector of the wrong size. -/
def flatWrongDual : RigidityCert 2 3 3 1 1 where
  ends := #v[(0, 1), (1, 2), (0, 2)]
  pos := #v[#v[0, 0], #v[1, 0], #v[2, 0]]
  flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1]]]
  stress := #v[#v[2, 2, -1]]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[#v[#v[0, 1], #v[0, 2], #v[0, 1]]]
  dualStress := #v[#v[0, 0, -1]]
  inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, 1, 0], #v[0, 0, 0]]]
  flexes := 1
  stresses := 1
  index := 0
theorem flatWrongDual_faults : flatWrongDual.faults = [.motionsDependent, .motionsIncomplete] := by decide +kernel

/-- A dual self-stress of the wrong size. -/
def flatWrongStressDual : RigidityCert 2 3 3 1 1 where
  ends := #v[(0, 1), (1, 2), (0, 2)]
  pos := #v[#v[0, 0], #v[1, 0], #v[2, 0]]
  flex := #v[#v[#v[0, 0], #v[0, 0], #v[0, 1]]]
  stress := #v[#v[2, 2, -1]]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[#v[#v[0, 1], #v[0, -2], #v[0, 1]]]
  dualStress := #v[#v[0, 0, 5]]
  inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, 1, 0], #v[0, 0, 0]]]
  flexes := 1
  stresses := 1
  index := 0
theorem flatWrongStressDual_faults : flatWrongStressDual.faults = [.stressesDependent, .stressesIncomplete] := by decide +kernel

/-- The count is off by one. -/
def triangleWrongIndex : RigidityCert 2 3 3 0 0 where
  ends := #v[(0, 1), (1, 2), (0, 2)]
  pos := #v[#v[0, 0], #v[1, 0], #v[0, 1]]
  flex := #v[]
  stress := #v[]
  dualTriv := #v[#v[#v[#v[1, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, -1], #v[0, 0]]],
      #v[#v[#v[0, 0], #v[0, 0], #v[0, 0]], #v[#v[0, 1], #v[0, 0], #v[0, 0]]]]
  dualFlex := #v[]
  dualStress := #v[]
  inverse := #v[#v[#v[0, 0, 0], #v[0, 0, 0]], #v[#v[1, 0, 0], #v[0, 0, 0]], #v[#v[1, -1, 1], #v[0, 0, 1]]]
  flexes := 0
  stresses := 0
  index := 1
theorem triangleWrongIndex_faults : triangleWrongIndex.faults = [.countMismatch] := by decide +kernel

end RigidityCollapse.Suite
