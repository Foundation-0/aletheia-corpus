import DA11
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace UniversalCertUnification

namespace IR
/-! GENERATED: programs begin -/
def gridWitness : Cert := witness
  [.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
   .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20]
  [291/5000, 311/1000, 19/1000, 20230553/100000000, 20084133/100000000, 1/2, (-197321/10000000)]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩,
   ⟨0, 21, some 0, some 0, false⟩]
theorem gridWitness_accepted : check gridWitness = true := by decide +kernel
theorem gridWitness_enclosures : enclosures gridWitness =
  [(some (291/5000), some (291/5000)), (some 0, some 0), (some (4499/5000000), some (4499/5000000)),
   (some (7321/5000000), some (7321/5000000)), (some (1/2), some (1/2)),
   (some (16319/10000000), some (16319/10000000)), (some 0, some 0)] := by decide +kernel

def gridBox : Cert where
  blocks := [⟨[.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
      .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20], [], false⟩]
  pre := [(some 0, some (291/5000)), (some (311/1000), some (311/1000)), (some (19/1000), some (1/50)),
    (some (20230553/100000000), some (20230553/100000000)),
    (some (20084133/100000000), some (20084133/100000000)), (some 0, some 10), (some (-1), some (-1/25))]
  states := [some ([(some 0, some (291/5000)), (some (311/1000), some (311/1000)), (some (19/1000), some (1/50)),
      (some (20230553/100000000), some (20230553/100000000)),
      (some (20084133/100000000), some (20084133/100000000)), (some 0, some 10),
      (some (-1), some (-1/25))], [1, 1, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
    ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩]
theorem gridBox_accepted : check gridBox = true := by decide +kernel
theorem gridBox_enclosures : enclosures gridBox =
  [(some 0, some (291/5000)), (some (2679/500000), some (981/1000)), (some (4499/5000000), some (1/50)),
   (some (7321/5000000), some (7321/5000000)), (some 0, some 10), (some (109499/5000000), some 1)] := by decide +kernel

def gridTube : Cert where
  blocks := [⟨[.input 0 10, .const (311/1000), .add 2 1, .const (1/100), .mul 4 3, .const 1, .sub 6 5, .mul 0 7], [⟨none, 0, [8]⟩], false⟩]
  pre := [(some 0, some (291/5000))]
  states := [some ([(some 0, some (291/5000))], [1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 0, none, some (291/5000), false⟩]
theorem gridTube_accepted : check gridTube = true := by decide +kernel
theorem gridTube_enclosures : enclosures gridTube =
  [(some 0, some (291/5000)), (some 0, some (291/5000))] := by decide +kernel

def latticeWitness : Cert := witness
  [.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
   .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
   .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
   .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
   .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36, .sub 41 6,
   .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47, .const (20449/390625),
   .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53, .add 44 46, .add 55 48,
   .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625), .mul 0 61, .const (169/625),
   .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67, .const (1/9), .mul 4 69,
   .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68, .add 75 70, .add 76 72,
   .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81, .const (2819041/3515625),
   .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87, .const (20449/390625), .mul 5 89, .add 80 82,
   .add 91 84, .add 92 86, .add 93 88, .add 94 90, .sub 95 6, .const (169/625), .mul 0 97,
   .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101, .const (2819041/3515625), .mul 3 103,
   .const (20449/390625), .mul 4 105, .const 1, .mul 5 107, .add 98 100, .add 109 102, .add 110 104,
   .add 111 106, .add 112 108, .sub 113 6, .add 0 1, .add 115 2, .add 116 3, .add 117 4, .add 118 5,
   .const (1/3), .mul 119 120, .sub 121 6, .const (527/2304), .mul 24 123, .const (527/2304),
   .mul 42 125, .const (625/4608), .mul 60 127, .const (625/4608), .mul 78 129, .const (625/4608),
   .mul 96 131, .const (625/4608), .mul 114 133, .add 124 126, .add 135 128, .add 136 130, .add 137 132,
   .add 138 134, .sub 122 139]
  [527/23040, 527/23040, 125/9216, 125/9216, 125/9216, 125/9216, 1/30]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
   ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
   ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
   ⟨0, 122, some 0, none, false⟩, ⟨0, 140, some 0, some 0, false⟩]
theorem latticeWitness_accepted : check latticeWitness = true := by decide +kernel
theorem latticeWitness_enclosures : enclosures latticeWitness =
  [(some (527/23040), some (527/23040)), (some (527/23040), some (527/23040)),
   (some (125/9216), some (125/9216)), (some (125/9216), some (125/9216)),
   (some (125/9216), some (125/9216)), (some (125/9216), some (125/9216)), (some 0, some 0),
   (some 0, some 0), (some 0, some 0), (some 0, some 0), (some 0, some 0), (some 0, some 0),
   (some 0, some 0), (some 0, some 0)] := by decide +kernel

def latticeBox : Cert where
  blocks := [⟨[.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
      .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
      .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
      .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
      .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36,
      .sub 41 6, .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47,
      .const (20449/390625), .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53,
      .add 44 46, .add 55 48, .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625),
      .mul 0 61, .const (169/625), .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67,
      .const (1/9), .mul 4 69, .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68,
      .add 75 70, .add 76 72, .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81,
      .const (2819041/3515625), .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87,
      .const (20449/390625), .mul 5 89, .add 80 82, .add 91 84, .add 92 86, .add 93 88, .add 94 90,
      .sub 95 6, .const (169/625), .mul 0 97, .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101,
      .const (2819041/3515625), .mul 3 103, .const (20449/390625), .mul 4 105, .const 1, .mul 5 107,
      .add 98 100, .add 109 102, .add 110 104, .add 111 106, .add 112 108, .sub 113 6, .add 0 1,
      .add 115 2, .add 116 3, .add 117 4, .add 118 5, .const (1/3), .mul 119 120, .sub 121 6], [], false⟩]
  pre := [(some (10013/460800), some (3689/153600)), (some (10013/460800), some (3689/153600)),
    (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
    (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)), (some 0, some (47/1500))]
  states := [some ([(some (10013/460800), some (3689/153600)), (some (10013/460800), some (3689/153600)),
      (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
      (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
      (some 0, some (47/1500))], [1, 1, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
    ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
    ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
    ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
    ⟨0, 122, some 0, none, false⟩]
theorem latticeBox_accepted : check latticeBox = true := by decide +kernel
theorem latticeBox_enclosures : enclosures latticeBox =
  [(some (10013/460800), some (3689/153600)), (some (10013/460800), some (3689/153600)),
   (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
   (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
   (some (1/3000), some (7/200)), (some (1/3000), some (7/200)), (some (1/3000), some (7/200)),
   (some (1/3000), some (7/200)), (some (1/3000), some (7/200)), (some (1/3000), some (7/200)),
   (some (1/3000), some (7/200))] := by decide +kernel

def ledgerWitness : Cert := witness
  [.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4, .sub 0 2,
   .mul 11 0, .mul 13 1, .add 15 16, .add 17 9, .sub 14 18]
  [2027003/625000, 98743/156250, 286099/156250, 27829495/32432048, 24/25]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 19, some 0, some 0, false⟩]
theorem ledgerWitness_accepted : check ledgerWitness = true := by decide +kernel
theorem ledgerWitness_enclosures : enclosures ledgerWitness =
  [(some (2027003/625000), some (2027003/625000)), (some (98743/156250), some (98743/156250)),
   (some (4602553/32432048), some (4602553/32432048)), (some (1/25), some (1/25)),
   (some (231659423/250000000), some (231659423/250000000)),
   (some (882607/625000), some (882607/625000)), (some 0, some 0)] := by decide +kernel

def ledgerBox : Cert where
  blocks := [⟨[.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4,
      .sub 0 2], [], false⟩]
  pre := [(some (16/5), some (33/10)), (some (3/5), some (7/10)), (some (9/5), some (19/10)),
    (some (17/20), some 1), (some (24/25), some 1)]
  states := [some ([(some (16/5), some (33/10)), (some (3/5), some (7/10)), (some (9/5), some (19/10)),
      (some (17/20), some 1), (some (24/25), some 1)], [1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
    ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩]
theorem ledgerBox_accepted : check ledgerBox = true := by decide +kernel
theorem ledgerBox_enclosures : enclosures ledgerBox =
  [(some (16/5), some (33/10)), (some (3/5), some (7/10)), (some 0, some (3/20)), (some 0, some (1/25)),
   (some (1569/2000), some (751/500)), (some (13/10), some (3/2))] := by decide +kernel

def areaWitness : Cert := witness
  [.mul 0 4, .mul 5 2, .mul 3 2, .mul 1 4, .mul 8 4, .add 7 9, .sub 6 10, .const 2, .mul 12 1, .mul 13 4,
   .mul 0 2, .sub 14 15, .mul 16 16, .mul 0 0, .mul 18 2, .const 4, .mul 20 1, .mul 21 3, .sub 19 22,
   .mul 2 23, .const 4, .mul 25 1, .mul 26 11, .add 17 27, .sub 24 28]
  [1, 1/4, 1, 924565953/1250000000, 2]
  [⟨0, 2, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 17, some 0, none, false⟩, ⟨0, 23, some 0, none, false⟩, ⟨0, 29, some 0, some 0, false⟩]
theorem areaWitness_accepted : check areaWitness = true := by decide +kernel
theorem areaWitness_enclosures : enclosures areaWitness =
  [(some 1, some 1), (some (1/4), some (1/4)),
   (some (325434047/1250000000), some (325434047/1250000000)), (some 0, some 0),
   (some (325434047/1250000000), some (325434047/1250000000)), (some 0, some 0)] := by decide +kernel

def areaBox : Cert where
  blocks := [⟨[.mul 0 4, .mul 5 2, .mul 3 2, .mul 1 4, .mul 8 4, .add 7 9, .sub 6 10, .const 2, .mul 12 1,
      .mul 13 4, .mul 0 2, .sub 14 15, .mul 16 16, .mul 0 0, .mul 18 2, .const 4, .mul 20 1, .mul 21 3,
      .sub 19 22], [], false⟩]
  pre := [(some 1, some 1), (some (1/4), some (1/4)), (some 1, some 1), (some (12/25), some (37/50)),
    (some (19/10), some (21/10))]
  states := [some ([(some 1, some 1), (some (1/4), some (1/4)), (some 1, some 1), (some (12/25), some (37/50)),
      (some (19/10), some (21/10))], [1, 1, 1, 1, 1])]
  claims := [⟨0, 2, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 11, some 0, none, false⟩,
    ⟨0, 17, some 0, none, false⟩, ⟨0, 23, some 0, none, false⟩]
theorem areaBox_accepted : check areaBox = true := by decide +kernel
theorem areaBox_enclosures : enclosures areaBox =
  [(some 1, some 1), (some (1/4), some (1/4)), (some (103/400), some (13/25)), (some 0, some (1/400)),
   (some (13/50), some (13/25))] := by decide +kernel

def plateWitness : Cert := witness
  [.mul 3 2, .sub 1 6, .sub 4 7, .mul 0 3, .sub 5 9, .mul 4 0, .mul 5 2, .add 11 12, .mul 0 1,
   .sub 13 14, .mul 0 8, .mul 2 10, .add 16 17, .sub 15 18]
  [15796273/100000, 71385254/15796273, 7536, 384805407/789813650000, 9/10, 384805407/5000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩, ⟨0, 8, some 0, none, false⟩,
   ⟨0, 10, some 0, none, false⟩, ⟨0, 15, some 0, none, false⟩, ⟨0, 19, some 0, some 0, false⟩]
theorem plateWitness_accepted : check plateWitness = true := by decide +kernel
theorem plateWitness_enclosures : enclosures plateWitness =
  [(some (15796273/100000), some (15796273/100000)), (some 7536, some 7536),
   (some (5182891519/98726706250), some (5182891519/98726706250)), (some 0, some 0),
   (some (5182891519/625000000), some (5182891519/625000000)), (some 0, some 0)] := by decide +kernel

def plateBox : Cert where
  blocks := [⟨[.mul 3 2, .sub 1 6, .sub 4 7, .mul 0 3, .sub 5 9, .mul 4 0, .mul 5 2, .add 11 12, .mul 0 1,
      .sub 13 14], [], false⟩]
  pre := [(some (15796273/100000), some (15796273/100000)), (some 4, some (71385254/15796273)),
    (some 7536, some 7600), (some (384805407/789813650000), some (384805407/789813650000)),
    (some (9/10), some (9/10)), (some (384805407/5000000000), some (384805407/5000000000))]
  states := [some ([(some (15796273/100000), some (15796273/100000)), (some 4, some (71385254/15796273)),
      (some 7536, some 7600), (some (384805407/789813650000), some (384805407/789813650000)),
      (some (9/10), some (9/10)), (some (384805407/5000000000), some (384805407/5000000000))], [1, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩, ⟨0, 8, some 0, none, false⟩,
    ⟨0, 10, some 0, none, false⟩, ⟨0, 15, some 0, none, false⟩]
theorem plateBox_accepted : check plateBox = true := by decide +kernel
theorem plateBox_enclosures : enclosures plateBox =
  [(some (15796273/100000), some (15796273/100000)), (some 7536, some 7600),
   (some (5182891519/98726706250), some (2380493891/3949068250)), (some 0, some 0),
   (some (5182891519/625000000), some (2380493891/25000000))] := by decide +kernel

def pulseShort : Cert := witness
  [.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2, .mul 11 0,
   .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1, .sub 20 1]
  [1/10, (-1/2), 60887/1250000]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 19, some 0, none, true⟩]
theorem pulseShort_accepted : check pulseShort = true := by decide +kernel
theorem pulseShort_enclosures : enclosures pulseShort =
  [(some (1/10), some (1/10)), (some (3/2), some (3/2)), (some (60887/1250000), some (60887/1250000)),
   (some (566236845599897691/488281250000000000), some (566236845599897691/488281250000000000))] := by decide +kernel

def pulseShortBox : Cert where
  blocks := [⟨[.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2,
      .mul 11 0, .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1,
      .sub 20 1], [], false⟩]
  pre := [(some (1/10), some (1/5)), (some (-1/2), some 0), (some (1/25), some (3/50))]
  states := [some ([(some (1/10), some (1/5)), (some (-1/2), some 0), (some (1/25), some (3/50))], [2, 1, 1])]
  claims := [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
    ⟨0, 19, some 0, none, true⟩]
theorem pulseShortBox_accepted : check pulseShortBox = true := by decide +kernel
theorem pulseShortBox_enclosures : enclosures pulseShortBox =
  [(some (1/10), some (1/5)), (some 1, some (3/2)), (some (1/25), some (3/50)),
   (some (22119/31250), some (41022/15625))] := by decide +kernel

def pulseLong : Cert := witness
  [.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2, .mul 11 0,
   .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1, .sub 20 1,
   .const 2, .mul 22 0, .const 1, .sub 23 24, .const 3, .mul 26 2, .const 3, .add 28 27, .mul 2 2,
   .add 29 30, .mul 2 31, .mul 32 21, .const 3, .sub 19 34, .mul 0 35, .mul 33 25, .sub 36 37]
  [4/5, (-3), 60887/100000]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 25, some 0, none, false⟩, ⟨0, 19, some 3, none, false⟩, ⟨0, 38, some 0, some 0, false⟩]
theorem pulseLong_accepted : check pulseLong = true := by decide +kernel
theorem pulseLong_enclosures : enclosures pulseLong =
  [(some (4/5), some (4/5)), (some 4, some 4), (some (60887/100000), some (60887/100000)),
   (some (3/5), some (3/5)),
   (some (12493499840952309/1000000000000000), some (12493499840952309/1000000000000000)),
   (some 0, some 0)] := by decide +kernel

def pulseLongBox : Cert where
  blocks := [⟨[.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2,
      .mul 11 0, .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1,
      .sub 20 1, .const 2, .mul 22 0, .const 1, .sub 23 24, .const 3, .mul 26 2, .const 3, .add 28 27,
      .mul 2 2, .add 29 30, .mul 2 31, .mul 32 21], [], false⟩]
  pre := [(some (1/2), some (19/20)), (some (-10), some 0), (some (1/25), some (61/100))]
  states := [some ([(some (1/2), some (19/20)), (some (-10), some 0), (some (1/25), some (61/100))], [1, 1, 1])]
  claims := [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
    ⟨0, 25, some 0, none, false⟩, ⟨0, 19, some 3, none, false⟩]
theorem pulseLongBox_accepted : check pulseLongBox = true := by decide +kernel
theorem pulseLongBox_enclosures : enclosures pulseLongBox =
  [(some (1/2), some (19/20)), (some 1, some 11), (some (1/25), some (61/100)), (some 0, some (9/10)),
   (some 3, some (53629140207/902500000))] := by decide +kernel

def derateGuard : Cert where
  blocks := [⟨[.const (8193/100), .sub 0 1, .const (223217/40250), .mul 3 2, .const (5182891519/625000000),
      .sub 5 4, .const 0], branch false 7 6 (1, [0]) (2, [0]), false⟩,
    ⟨[.const (8193/100), .sub 0 1, .const (223217/40250), .mul 3 2, .const (5182891519/625000000),
      .sub 5 4], [], false⟩,
    ⟨[.const (8193/100)], [⟨none, 1, [1]⟩], false⟩]
  pre := [(some 0, some (4177/50))]
  states := [some ([(some 0, some (4177/50))], [1]),
    some ([(some 0, some (46554867559559/558042500000))], [1]),
    some ([(some (46554867559559/558042500000), some (4177/50))], [1])]
  claims := [⟨1, 6, some 0, none, false⟩]
theorem derateGuard_accepted : check derateGuard = true := by decide +kernel
theorem derateGuard_enclosures : enclosures derateGuard =
  [(some 0, some (46554867559559/100625000000))] := by decide +kernel

def volcanoWitness : Cert := witness
  [.mul 4 4, .mul 2 3, .sub 5 6, .mul 4 4, .add 4 4, .add 9 2, .add 10 3, .add 0 1, .add 12 2, .add 13 3,
   .mul 11 14, .add 0 1, .const 2, .mul 17 4, .add 16 18, .mul 15 19, .sub 0 1, .mul 21 21, .div 7 11,
   .mul 0 1, .mul 2 3, .sub 24 25, .div 26 14, .sub 23 27, .mul 0 1, .sub 29 8, .mul 20 28, .mul 7 22,
   .sub 31 32]
  [4, 1, 1/4, 1/2, 2]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 20, some 0, none, true⟩, ⟨0, 7, some 0, none, false⟩,
   ⟨0, 22, some 0, none, false⟩, ⟨0, 30, some 0, some 0, false⟩, ⟨0, 28, some 0, none, false⟩,
   ⟨0, 33, some 0, some 0, false⟩]
theorem volcanoWitness_accepted : check volcanoWitness = true := by decide +kernel
theorem volcanoWitness_enclosures : enclosures volcanoWitness =
  [(some 4, some 4), (some 1, some 1), (some (1/4), some (1/4)), (some (1/2), some (1/2)),
   (some (3933/16), some (3933/16)), (some (31/8), some (31/8)), (some 9, some 9), (some 0, some 0),
   (some (62/437), some (62/437)), (some 0, some 0)] := by decide +kernel

def volcanoBox : Cert where
  blocks := [⟨[.mul 3 3, .div 4 0, .mul 3 3, .mul 1 2, .sub 6 7, .mul 3 3, .add 3 3, .add 10 1, .add 11 2,
      .add 0 5, .add 13 1, .add 14 2, .mul 12 15, .add 0 5, .const 2, .mul 18 3, .add 17 19, .mul 16 20,
      .sub 0 5, .mul 22 22, .div 8 12, .mul 0 5, .mul 1 2, .sub 25 26, .div 27 15, .sub 24 28], [], false⟩]
  pre := [(some 1, some 4), (some 0, some 1), (some 0, some 1), (some (3/2), some (5/2))]
  states := [some ([(some 1, some 4), (some 0, some 1), (some 0, some 1), (some (3/2), some (5/2))], [1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, true⟩, ⟨0, 5, some 0, none, true⟩, ⟨0, 1, some 0, none, false⟩,
    ⟨0, 2, some 0, none, false⟩, ⟨0, 21, some 0, none, true⟩, ⟨0, 8, some 0, none, false⟩,
    ⟨0, 23, some 0, none, false⟩]
theorem volcanoBox_accepted : check volcanoBox = true := by decide +kernel
theorem volcanoBox_enclosures : enclosures volcanoBox =
  [(some 1, some 4), (some (9/16), some (25/4)), (some 0, some 1), (some 0, some 1),
   (some (5475/256), some (19054399/16384)), (some (5/4), some (25/4)), (some 0, some (441/16))] := by decide +kernel

def averageWitness : Cert := witness
  [.sub 4 2, .sub 4 3, .mul 0 2, .mul 1 3, .add 7 8, .sub 4 9, .add 0 1, .mul 0 5, .mul 1 6, .add 12 13,
   .sub 10 14]
  [3981449219/25000000000, 21018550781/25000000000, 13533780403/25000000000000,
   103664678251/10000000000000, 1295938059/125000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 1, some 1, false⟩,
   ⟨0, 5, some 0, none, false⟩, ⟨0, 6, some 0, none, false⟩, ⟨0, 10, some 0, none, false⟩,
   ⟨0, 15, some 0, some 0, false⟩]
theorem averageWitness_accepted : check averageWitness = true := by decide +kernel
theorem averageWitness_enclosures : enclosures averageWitness =
  [(some (3981449219/25000000000), some (3981449219/25000000000)),
   (some (21018550781/25000000000), some (21018550781/25000000000)), (some 1, some 1),
   (some (245653831397/25000000000000), some (245653831397/25000000000000)),
   (some (10366469/10000000000000), some (10366469/10000000000000)),
   (some (1957205951095367469331/1250000000000000000000000), some (1957205951095367469331/1250000000000000000000000)),
   (some 0, some 0)] := by decide +kernel

def blendWitness : Cert := witness
  [.const 1, .sub 6 0, .mul 0 3, .mul 7 4, .add 8 9, .mul 5 3, .sub 11 1, .mul 5 4, .sub 13 2, .mul 0 1,
   .mul 7 2, .add 15 16, .div 17 10, .sub 5 18, .mul 10 19, .mul 0 12, .mul 7 14, .add 21 22, .sub 20 23]
  [1/2, 27905/11628, 78797/38046, 5581/7595, 78797/100770, 37975/11628]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 7, some 0, none, false⟩, ⟨0, 3, some 0, none, true⟩,
   ⟨0, 4, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩, ⟨0, 12, some 0, none, false⟩,
   ⟨0, 14, some 0, none, false⟩, ⟨0, 19, some 0, none, false⟩, ⟨0, 24, some 0, some 0, false⟩]
theorem blendWitness_accepted : check blendWitness = true := by decide +kernel
theorem blendWitness_enclosures : enclosures blendWitness =
  [(some (1/2), some (1/2)), (some (1/2), some (1/2)), (some (5581/7595), some (5581/7595)),
   (some (78797/100770), some (78797/100770)), (some (232172117/306139260), some (232172117/306139260)),
   (some 0, some 0), (some (42186259063/87412815576), some (42186259063/87412815576)),
   (some (320404637583485/1006987121425548), some (320404637583485/1006987121425548)), (some 0, some 0)] := by decide +kernel

def blendBox : Cert where
  blocks := [⟨[.const 1, .sub 6 0, .mul 0 3, .mul 7 4, .add 8 9, .mul 5 3, .sub 11 1, .mul 5 4, .sub 13 2,
      .mul 0 1, .mul 7 2, .add 15 16, .div 17 10, .sub 5 18], [], false⟩]
  pre := [(some 0, some 1), (some (61391/25840), some (27905/11628)),
    (some (2600301/1268200), some (78797/38046)), (some (5581/7595), some (563681/759500)),
    (some (78797/100770), some (7958497/10077000)), (some (33/10), some (33/10))]
  states := [some ([(some 0, some 1), (some (61391/25840), some (27905/11628)),
      (some (2600301/1268200), some (78797/38046)), (some (5581/7595), some (563681/759500)),
      (some (78797/100770), some (7958497/10077000)), (some (33/10), some (33/10))], [4, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 7, some 0, none, false⟩, ⟨0, 3, some 0, none, true⟩,
    ⟨0, 4, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩, ⟨0, 12, some 0, none, false⟩,
    ⟨0, 14, some 0, none, false⟩, ⟨0, 19, some 0, none, false⟩]
theorem blendBox_accepted : check blendBox = true := by decide +kernel
theorem blendBox_enclosures : enclosures blendBox =
  [(some 0, some 1), (some 0, some 1), (some (5581/7595), some (563681/759500)),
   (some (78797/100770), some (7958497/10077000)),
   (some (89863886557/122455704000), some (48412067509/61227852000)),
   (some (11089447/441573300), some (359935433/4906370000)),
   (some (3254552491/6389825700), some (118392571297/212994190000)),
   (some (8541776448944047/324801335655024090), some (248688102049336303/349958248885008660))] := by decide +kernel

def foldBox : Cert where
  blocks := [⟨[.const (1/58564), .const 1, .sub 2 0, .mul 3 3, .const 1, .sub 5 1, .mul 4 4, .mul 7 4, .const 1,
      .sub 9 8], [], false⟩]
  pre := [(some (1/100), some 1)]
  states := [some ([(some (1/100), some 1)], [1])]
  claims := [⟨0, 6, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩]
theorem foldBox_accepted : check foldBox = true := by decide +kernel
theorem foldBox_enclosures : enclosures foldBox =
  [(some (58563/58564), some (58563/58564)), (some (58519850599/1000000000000), some 1)] := by decide +kernel

def frictionWitness : Cert := witness
  [.neg 0, .add 5 3, .mul 2 4, .mul 3 3, .sub 7 8, .mul 2 1, .add 10 3, .mul 3 1, .add 12 4, .mul 0 1,
   .mul 1 6, .add 14 15, .add 16 4]
  [1, 2, 1/3, (-2/3), 4/3]
  [⟨0, 2, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩,
   ⟨0, 11, some 0, some 0, false⟩, ⟨0, 13, some 0, some 0, false⟩, ⟨0, 17, some 0, some 0, false⟩,
   ⟨0, 4, some 0, none, false⟩]
theorem frictionWitness_accepted : check frictionWitness = true := by decide +kernel
theorem frictionWitness_enclosures : enclosures frictionWitness =
  [(some (1/3), some (1/3)), (some (4/3), some (4/3)), (some 0, some 0), (some 0, some 0),
   (some 0, some 0), (some 0, some 0), (some (4/3), some (4/3))] := by decide +kernel

def reversibleWitness : Cert := witness
  [.mul 3 6, .mul 4 7, .mul 5 8, .add 9 10, .add 12 11, .mul 0 3, .mul 1 4, .mul 2 5, .add 14 15,
   .add 17 16, .mul 0 6, .mul 1 7, .mul 2 8, .add 19 20, .add 22 21, .mul 3 3, .mul 4 4, .mul 5 5,
   .add 24 25, .add 27 26, .mul 6 6, .mul 7 7, .mul 8 8, .add 29 30, .add 32 31, .mul 28 33, .mul 13 13,
   .sub 34 35]
  [2, (-1), 0, 1, 2, 1, 0, 0, 1]
  [⟨0, 18, some 0, some 0, false⟩, ⟨0, 23, some 0, none, false⟩, ⟨0, 36, some 0, none, true⟩]
theorem reversibleWitness_accepted : check reversibleWitness = true := by decide +kernel
theorem reversibleWitness_enclosures : enclosures reversibleWitness =
  [(some 0, some 0), (some 0, some 0), (some 5, some 5)] := by decide +kernel

def entropyClock : Cert where
  blocks := [⟨[.input 0 2, .input (-2) 2, .mul 2 2, .mul 1 3, .add 0 4], [⟨none, 0, [5]⟩], false⟩]
  pre := [(some 0, some 0)]
  states := [some ([(some 0, none)], [1])]
  claims := [⟨0, 4, some 0, none, false⟩, ⟨0, 0, some 0, none, false⟩]
theorem entropyClock_accepted : check entropyClock = true := by decide +kernel
theorem entropyClock_enclosures : enclosures entropyClock =
  [(some 0, some 8), (some 0, none)] := by decide +kernel

/-- Tampered: leakage raised above the sector loss. -/
def gridLeakAboveLoss : Cert := witness
  [.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
   .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20]
  [291/5000, 311/1000, 19/1000, 20230553/100000000, 1/4, 1/2, 969447/200000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩,
   ⟨0, 21, some 0, some 0, false⟩]
theorem gridLeakAboveLoss_faults : faults gridLeakAboveLoss = [4, 6] := by decide +kernel

/-- Tampered: decay rate raised by ten per cent. -/
def gridRateInflated : Cert := witness
  [.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
   .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20]
  [291/5000, 171/500, 19/1000, 20230553/100000000, 20084133/100000000, 1/2, (-197321/10000000)]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩,
   ⟨0, 21, some 0, some 0, false⟩]
theorem gridRateInflated_faults : faults gridRateInflated = [3, 6] := by decide +kernel

/-- Tampered: saturation multiplier made negative. -/
def gridNegativeMultiplier : Cert := witness
  [.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
   .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20]
  [291/5000, 311/1000, 19/1000, 20230553/100000000, 20084133/100000000, (-1), (-87679/5000000)]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩,
   ⟨0, 21, some 0, some 0, false⟩]
theorem gridNegativeMultiplier_faults : faults gridNegativeMultiplier = [5, 6] := by decide +kernel

/-- Tampered: box extended past the certified tube. -/
def gridTubeWidened : Cert where
  blocks := [⟨[.mul 1 0, .neg 2, .mul 3 5, .sub 8 9, .mul 4 5, .add 10 11, .sub 12 6, .sub 2 7, .sub 3 4, .neg 7,
      .sub 16 6, .add 13 14, .mul 5 15, .add 18 19, .sub 17 20], [], false⟩]
  pre := [(some 0, some (1/10)), (some (311/1000), some (311/1000)), (some (19/1000), some (1/50)),
    (some (20230553/100000000), some (20230553/100000000)),
    (some (20084133/100000000), some (20084133/100000000)), (some 0, some 10), (some (-1), some (-1/25))]
  states := [some ([(some 0, some (1/10)), (some (311/1000), some (311/1000)), (some (19/1000), some (1/50)),
      (some (20230553/100000000), some (20230553/100000000)),
      (some (20084133/100000000), some (20084133/100000000)), (some 0, some 10),
      (some (-1), some (-1/25))], [1, 1, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 13, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
    ⟨0, 15, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩, ⟨0, 17, some 0, none, false⟩]
theorem gridTubeWidened_faults : faults gridTubeWidened = [3] := by decide +kernel

/-- Tampered: damping allowed to turn negative. -/
def gridNegativeDamping : Cert where
  blocks := [⟨[.input (-1) 10, .const (311/1000), .add 2 1, .const (1/100), .mul 4 3, .const 1, .sub 6 5, .mul 0 7], [⟨none, 0, [8]⟩], false⟩]
  pre := [(some 0, some (291/5000))]
  states := [some ([(some 0, some (291/5000))], [1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 0, none, some (291/5000), false⟩]
theorem gridNegativeDamping_faults : faults gridNegativeDamping = [0] := by decide +kernel

/-- Tampered: 3r/8 entered where Young's modulus r/3 belongs. -/
def latticeStiffnessForModulus : Cert := witness
  [.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
   .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
   .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
   .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
   .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36, .sub 41 6,
   .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47, .const (20449/390625),
   .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53, .add 44 46, .add 55 48,
   .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625), .mul 0 61, .const (169/625),
   .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67, .const (1/9), .mul 4 69,
   .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68, .add 75 70, .add 76 72,
   .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81, .const (2819041/3515625),
   .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87, .const (20449/390625), .mul 5 89, .add 80 82,
   .add 91 84, .add 92 86, .add 93 88, .add 94 90, .sub 95 6, .const (169/625), .mul 0 97,
   .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101, .const (2819041/3515625), .mul 3 103,
   .const (20449/390625), .mul 4 105, .const 1, .mul 5 107, .add 98 100, .add 109 102, .add 110 104,
   .add 111 106, .add 112 108, .sub 113 6, .add 0 1, .add 115 2, .add 116 3, .add 117 4, .add 118 5,
   .const (1/3), .mul 119 120, .sub 121 6, .const (527/2304), .mul 24 123, .const (527/2304),
   .mul 42 125, .const (625/4608), .mul 60 127, .const (625/4608), .mul 78 129, .const (625/4608),
   .mul 96 131, .const (625/4608), .mul 114 133, .add 124 126, .add 135 128, .add 136 130, .add 137 132,
   .add 138 134, .sub 122 139]
  [527/23040, 527/23040, 125/9216, 125/9216, 125/9216, 125/9216, 3/80]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
   ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
   ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
   ⟨0, 122, some 0, none, false⟩, ⟨0, 140, some 0, some 0, false⟩]
theorem latticeStiffnessForModulus_faults : faults latticeStiffnessForModulus = [7, 8, 9, 10, 11, 12, 13] := by decide +kernel

/-- Tampered: all volume on two axes, isotropic value kept. -/
def latticeTwoAxes : Cert := witness
  [.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
   .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
   .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
   .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
   .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36, .sub 41 6,
   .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47, .const (20449/390625),
   .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53, .add 44 46, .add 55 48,
   .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625), .mul 0 61, .const (169/625),
   .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67, .const (1/9), .mul 4 69,
   .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68, .add 75 70, .add 76 72,
   .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81, .const (2819041/3515625),
   .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87, .const (20449/390625), .mul 5 89, .add 80 82,
   .add 91 84, .add 92 86, .add 93 88, .add 94 90, .sub 95 6, .const (169/625), .mul 0 97,
   .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101, .const (2819041/3515625), .mul 3 103,
   .const (20449/390625), .mul 4 105, .const 1, .mul 5 107, .add 98 100, .add 109 102, .add 110 104,
   .add 111 106, .add 112 108, .sub 113 6, .add 0 1, .add 115 2, .add 116 3, .add 117 4, .add 118 5,
   .const (1/3), .mul 119 120, .sub 121 6, .const (527/2304), .mul 24 123, .const (527/2304),
   .mul 42 125, .const (625/4608), .mul 60 127, .const (625/4608), .mul 78 129, .const (625/4608),
   .mul 96 131, .const (625/4608), .mul 114 133, .add 124 126, .add 135 128, .add 136 130, .add 137 132,
   .add 138 134, .sub 122 139]
  [1/20, 1/20, 0, 0, 0, 0, 1/30]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
   ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
   ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
   ⟨0, 122, some 0, none, false⟩, ⟨0, 140, some 0, some 0, false⟩]
theorem latticeTwoAxes_faults : faults latticeTwoAxes = [9, 10, 11, 12] := by decide +kernel

/-- Tampered: one bar family with negative volume. -/
def latticeNegativeBar : Cert := witness
  [.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
   .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
   .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
   .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
   .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36, .sub 41 6,
   .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47, .const (20449/390625),
   .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53, .add 44 46, .add 55 48,
   .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625), .mul 0 61, .const (169/625),
   .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67, .const (1/9), .mul 4 69,
   .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68, .add 75 70, .add 76 72,
   .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81, .const (2819041/3515625),
   .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87, .const (20449/390625), .mul 5 89, .add 80 82,
   .add 91 84, .add 92 86, .add 93 88, .add 94 90, .sub 95 6, .const (169/625), .mul 0 97,
   .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101, .const (2819041/3515625), .mul 3 103,
   .const (20449/390625), .mul 4 105, .const 1, .mul 5 107, .add 98 100, .add 109 102, .add 110 104,
   .add 111 106, .add 112 108, .sub 113 6, .add 0 1, .add 115 2, .add 116 3, .add 117 4, .add 118 5,
   .const (1/3), .mul 119 120, .sub 121 6, .const (527/2304), .mul 24 123, .const (527/2304),
   .mul 42 125, .const (625/4608), .mul 60 127, .const (625/4608), .mul 78 129, .const (625/4608),
   .mul 96 131, .const (625/4608), .mul 114 133, .add 124 126, .add 135 128, .add 136 130, .add 137 132,
   .add 138 134, .sub 122 139]
  [1/10, 1/10, (-1/10), 0, 0, 0, 1/30]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
   ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
   ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
   ⟨0, 122, some 0, none, false⟩, ⟨0, 140, some 0, some 0, false⟩]
theorem latticeNegativeBar_faults : faults latticeNegativeBar = [3, 9, 10, 11, 12] := by decide +kernel

/-- Tampered: modulus range raised to the unperturbed bound. -/
def latticeBoxTooHigh : Cert where
  blocks := [⟨[.const 1, .mul 0 7, .const (1/9), .mul 1 9, .const (121/5625), .mul 2 11, .const (121/5625),
      .mul 3 13, .const (169/625), .mul 4 15, .const (169/625), .mul 5 17, .add 8 10, .add 19 12,
      .add 20 14, .add 21 16, .add 22 18, .sub 23 6, .const (1/9), .mul 0 25, .const 1, .mul 1 27,
      .const (169/625), .mul 2 29, .const (169/625), .mul 3 31, .const (121/5625), .mul 4 33,
      .const (121/5625), .mul 5 35, .add 26 28, .add 37 30, .add 38 32, .add 39 34, .add 40 36,
      .sub 41 6, .const (121/5625), .mul 0 43, .const (169/625), .mul 1 45, .const 1, .mul 2 47,
      .const (20449/390625), .mul 3 49, .const (2819041/3515625), .mul 4 51, .const (1/9), .mul 5 53,
      .add 44 46, .add 55 48, .add 56 50, .add 57 52, .add 58 54, .sub 59 6, .const (121/5625),
      .mul 0 61, .const (169/625), .mul 1 63, .const (20449/390625), .mul 2 65, .const 1, .mul 3 67,
      .const (1/9), .mul 4 69, .const (2819041/3515625), .mul 5 71, .add 62 64, .add 73 66, .add 74 68,
      .add 75 70, .add 76 72, .sub 77 6, .const (169/625), .mul 0 79, .const (121/5625), .mul 1 81,
      .const (2819041/3515625), .mul 2 83, .const (1/9), .mul 3 85, .const 1, .mul 4 87,
      .const (20449/390625), .mul 5 89, .add 80 82, .add 91 84, .add 92 86, .add 93 88, .add 94 90,
      .sub 95 6, .const (169/625), .mul 0 97, .const (121/5625), .mul 1 99, .const (1/9), .mul 2 101,
      .const (2819041/3515625), .mul 3 103, .const (20449/390625), .mul 4 105, .const 1, .mul 5 107,
      .add 98 100, .add 109 102, .add 110 104, .add 111 106, .add 112 108, .sub 113 6, .add 0 1,
      .add 115 2, .add 116 3, .add 117 4, .add 118 5, .const (1/3), .mul 119 120, .sub 121 6], [], false⟩]
  pre := [(some (10013/460800), some (3689/153600)), (some (10013/460800), some (3689/153600)),
    (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
    (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)), (some 0, some (1/30))]
  states := [some ([(some (10013/460800), some (3689/153600)), (some (10013/460800), some (3689/153600)),
      (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)),
      (some (475/36864), some (175/12288)), (some (475/36864), some (175/12288)), (some 0, some (1/30))], [1, 1, 1, 1, 1, 1, 1])]
  claims := [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
    ⟨0, 3, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 5, some 0, none, false⟩,
    ⟨0, 24, some 0, none, false⟩, ⟨0, 42, some 0, none, false⟩, ⟨0, 60, some 0, none, false⟩,
    ⟨0, 78, some 0, none, false⟩, ⟨0, 96, some 0, none, false⟩, ⟨0, 114, some 0, none, false⟩,
    ⟨0, 122, some 0, none, false⟩]
theorem latticeBoxTooHigh_faults : faults latticeBoxTooHigh = [7, 8, 9, 10, 11, 12, 13] := by decide +kernel

/-- Tampered: work below the reversible minimum. -/
def ledgerPerpetual : Cert := witness
  [.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4, .sub 0 2,
   .mul 11 0, .mul 13 1, .add 15 16, .add 17 9, .sub 14 18]
  [9/5, 98743/156250, 286099/156250, 27829495/32432048, 24/25]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 19, some 0, some 0, false⟩]
theorem ledgerPerpetual_faults : faults ledgerPerpetual = [5, 6] := by decide +kernel

/-- Tampered: pump efficiency above one. -/
def ledgerPumpGain : Cert := witness
  [.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4, .sub 0 2,
   .mul 11 0, .mul 13 1, .add 15 16, .add 17 9, .sub 14 18]
  [2027003/625000, 98743/156250, 286099/156250, 21/20, 24/25]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 19, some 0, some 0, false⟩]
theorem ledgerPumpGain_faults : faults ledgerPumpGain = [3] := by decide +kernel

/-- Tampered: pressure recovery above one. -/
def ledgerRecoveryGain : Cert := witness
  [.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4, .sub 0 2,
   .mul 11 0, .mul 13 1, .add 15 16, .add 17 9, .sub 14 18]
  [2027003/625000, 98743/156250, 286099/156250, 27829495/32432048, 51/50]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 19, some 0, some 0, false⟩]
theorem ledgerRecoveryGain_faults : faults ledgerRecoveryGain = [4] := by decide +kernel

/-- Tampered: work above the minimum but below its own losses. -/
def ledgerHiddenLoss : Cert := witness
  [.mul 3 0, .mul 4 1, .add 5 6, .sub 7 1, .sub 8 2, .const 1, .sub 10 3, .const 1, .sub 12 4, .sub 0 2,
   .mul 11 0, .mul 13 1, .add 15 16, .add 17 9, .sub 14 18]
  [2, 98743/156250, 286099/156250, 27829495/32432048, 24/25]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 13, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩, ⟨0, 14, some 0, none, false⟩,
   ⟨0, 19, some 0, some 0, false⟩]
theorem ledgerHiddenLoss_faults : faults ledgerHiddenLoss = [5] := by decide +kernel

/-- Tampered: membrane area cut by thirty per cent. -/
def areaTooSmall : Cert := witness
  [.mul 0 4, .mul 5 2, .mul 3 2, .mul 1 4, .mul 8 4, .add 7 9, .sub 6 10, .const 2, .mul 12 1, .mul 13 4,
   .mul 0 2, .sub 14 15, .mul 16 16, .mul 0 0, .mul 18 2, .const 4, .mul 20 1, .mul 21 3, .sub 19 22,
   .mul 2 23, .const 4, .mul 25 1, .mul 26 11, .add 17 27, .sub 24 28]
  [1, 1/4, 7/10, 924565953/1250000000, 7/5]
  [⟨0, 2, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 11, some 0, none, false⟩,
   ⟨0, 17, some 0, none, false⟩, ⟨0, 23, some 0, none, false⟩, ⟨0, 29, some 0, some 0, false⟩]
theorem areaTooSmall_faults : faults areaTooSmall = [3, 5] := by decide +kernel

/-- Tampered: load of the current ceiling. -/
def plateCeilingCurrent : Cert := witness
  [.mul 3 2, .sub 1 6, .sub 4 7, .mul 0 3, .sub 5 9, .mul 4 0, .mul 5 2, .add 11 12, .mul 0 1,
   .sub 13 14, .mul 0 8, .mul 2 10, .add 16 17, .sub 15 18]
  [15796273/100000, 72278122/15796273, 7536, 384805407/789813650000, 9/10, 384805407/5000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩, ⟨0, 8, some 0, none, false⟩,
   ⟨0, 10, some 0, none, false⟩, ⟨0, 15, some 0, none, false⟩, ⟨0, 19, some 0, some 0, false⟩]
theorem plateCeilingCurrent_faults : faults plateCeilingCurrent = [3, 5] := by decide +kernel

/-- Tampered: kernel supremum understated by one per cent. -/
def plateSupremumCut : Cert := witness
  [.mul 3 2, .sub 1 6, .sub 4 7, .mul 0 3, .sub 5 9, .mul 4 0, .mul 5 2, .add 11 12, .mul 0 1,
   .sub 13 14, .mul 0 8, .mul 2 10, .add 16 17, .sub 15 18]
  [15796273/100000, 71385254/15796273, 7536, 384805407/789813650000, 9/10, 38095735293/500000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩, ⟨0, 8, some 0, none, false⟩,
   ⟨0, 10, some 0, none, false⟩, ⟨0, 15, some 0, none, false⟩, ⟨0, 19, some 0, some 0, false⟩]
theorem plateSupremumCut_faults : faults plateSupremumCut = [4] := by decide +kernel

/-- Tampered: garnet wave filed under the argyrodite sign. -/
def pulseGarnet : Cert := witness
  [.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2, .mul 11 0,
   .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1, .sub 20 1]
  [1/10, (-1/2), 60887/100000]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 19, some 0, none, true⟩]
theorem pulseGarnet_faults : faults pulseGarnet = [4] := by decide +kernel

/-- Tampered: duty below one half filed as long duty. -/
def pulseShortAsLong : Cert := witness
  [.const 1, .add 3 2, .mul 4 4, .mul 5 4, .const 1, .sub 6 7, .const 1, .sub 9 1, .const 2, .mul 11 0,
   .const 1, .sub 13 12, .mul 10 14, .div 15 0, .mul 8 16, .const 3, .sub 18 17, .const 1, .sub 20 1,
   .const 2, .mul 22 0, .const 1, .sub 23 24, .const 3, .mul 26 2, .const 3, .add 28 27, .mul 2 2,
   .add 29 30, .mul 2 31, .mul 32 21, .const 3, .sub 19 34, .mul 0 35, .mul 33 25, .sub 36 37]
  [2/5, 0, 60887/100000]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 21, some 0, none, false⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 25, some 0, none, false⟩, ⟨0, 19, some 3, none, false⟩, ⟨0, 38, some 0, some 0, false⟩]
theorem pulseShortAsLong_faults : faults pulseShortAsLong = [4, 5] := by decide +kernel

/-- Tampered: fallback removed behind the guard. -/
def derateBypassed : Cert where
  blocks := [⟨[.const (8193/100), .sub 0 1, .const (223217/40250), .mul 3 2, .const (5182891519/625000000),
      .sub 5 4, .const 0], branch false 7 6 (1, [0]) (2, [0]), false⟩,
    ⟨[.const (8193/100), .sub 0 1, .const (223217/40250), .mul 3 2, .const (5182891519/625000000),
      .sub 5 4], [], false⟩,
    ⟨[], [⟨none, 1, [0]⟩], false⟩]
  pre := [(some 0, some (4177/50))]
  states := [some ([(some 0, some (4177/50))], [1]),
    some ([(some 0, some (46554867559559/558042500000))], [1]),
    some ([(some (46554867559559/558042500000), some (4177/50))], [1])]
  claims := [⟨1, 6, some 0, none, false⟩]
theorem derateBypassed_faults : faults derateBypassed = [0] := by decide +kernel

/-- Tampered: rates averaged as fast switching does. -/
def volcanoAveraged : Cert := witness
  [.mul 4 4, .mul 2 3, .sub 5 6, .mul 4 4, .add 4 4, .add 9 2, .add 10 3, .add 0 1, .add 12 2, .add 13 3,
   .mul 11 14, .add 0 1, .const 2, .mul 17 4, .add 16 18, .mul 15 19, .sub 0 1, .mul 21 21, .div 7 11,
   .mul 0 1, .mul 2 3, .sub 24 25, .div 26 14, .sub 23 27, .mul 0 1, .sub 29 8, .mul 20 28, .mul 7 22,
   .sub 31 32]
  [5/2, 5/2, 1/4, 1/2, 2]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 20, some 0, none, true⟩, ⟨0, 7, some 0, none, false⟩,
   ⟨0, 22, some 0, none, false⟩, ⟨0, 30, some 0, some 0, false⟩, ⟨0, 28, some 0, none, false⟩,
   ⟨0, 33, some 0, some 0, false⟩]
theorem volcanoAveraged_faults : faults volcanoAveraged = [8, 9, 10] := by decide +kernel

/-- Tampered: reverse product above the forward product. -/
def volcanoReversed : Cert := witness
  [.mul 4 4, .mul 2 3, .sub 5 6, .mul 4 4, .add 4 4, .add 9 2, .add 10 3, .add 0 1, .add 12 2, .add 13 3,
   .mul 11 14, .add 0 1, .const 2, .mul 17 4, .add 16 18, .mul 15 19, .sub 0 1, .mul 21 21, .div 7 11,
   .mul 0 1, .mul 2 3, .sub 24 25, .div 26 14, .sub 23 27, .mul 0 1, .sub 29 8, .mul 20 28, .mul 7 22,
   .sub 31 32]
  [4, 1, 3, 2, 2]
  [⟨0, 0, some 0, none, true⟩, ⟨0, 1, some 0, none, true⟩, ⟨0, 2, some 0, none, false⟩,
   ⟨0, 3, some 0, none, false⟩, ⟨0, 20, some 0, none, true⟩, ⟨0, 7, some 0, none, false⟩,
   ⟨0, 22, some 0, none, false⟩, ⟨0, 30, some 0, some 0, false⟩, ⟨0, 28, some 0, none, false⟩,
   ⟨0, 33, some 0, some 0, false⟩]
theorem volcanoReversed_faults : faults volcanoReversed = [6, 9] := by decide +kernel

/-- Tampered: pulsed rate filed as an average of static rates. -/
def averagePulsed : Cert := witness
  [.sub 4 2, .sub 4 3, .mul 0 2, .mul 1 3, .add 7 8, .sub 4 9, .add 0 1, .mul 0 5, .mul 1 6, .add 12 13,
   .sub 10 14]
  [3981449219/25000000000, 21018550781/25000000000, 30347825639/500000000000, 30347825639/500000000000,
   1295938059/125000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 1, some 1, false⟩,
   ⟨0, 5, some 0, none, false⟩, ⟨0, 6, some 0, none, false⟩, ⟨0, 10, some 0, none, false⟩,
   ⟨0, 15, some 0, some 0, false⟩]
theorem averagePulsed_faults : faults averagePulsed = [4, 5, 6] := by decide +kernel

/-- Tampered: time shares add up to more than one. -/
def averageOvertime : Cert := witness
  [.sub 4 2, .sub 4 3, .mul 0 2, .mul 1 3, .add 7 8, .sub 4 9, .add 0 1, .mul 0 5, .mul 1 6, .add 12 13,
   .sub 10 14]
  [1/5, 9/10, 13533780403/25000000000000, 103664678251/10000000000000, 1295938059/125000000000]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 1, some 0, none, false⟩, ⟨0, 11, some 1, some 1, false⟩,
   ⟨0, 5, some 0, none, false⟩, ⟨0, 6, some 0, none, false⟩, ⟨0, 10, some 0, none, false⟩,
   ⟨0, 15, some 0, some 0, false⟩]
theorem averageOvertime_faults : faults averageOvertime = [3, 7] := by decide +kernel

/-- Tampered: blend held to the window of the weaker parent. -/
def blendSynergy : Cert := witness
  [.const 1, .sub 6 0, .mul 0 3, .mul 7 4, .add 8 9, .mul 5 3, .sub 11 1, .mul 5 4, .sub 13 2, .mul 0 1,
   .mul 7 2, .add 15 16, .div 17 10, .sub 5 18, .mul 10 19, .mul 0 12, .mul 7 14, .add 21 22, .sub 20 23]
  [1/2, 27905/11628, 78797/38046, 5581/7595, 78797/100770, 16795/6341]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 7, some 0, none, false⟩, ⟨0, 3, some 0, none, true⟩,
   ⟨0, 4, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩, ⟨0, 12, some 0, none, false⟩,
   ⟨0, 14, some 0, none, false⟩, ⟨0, 19, some 0, none, false⟩, ⟨0, 24, some 0, some 0, false⟩]
theorem blendSynergy_faults : faults blendSynergy = [6, 8] := by decide +kernel

/-- Tampered: share of one species above one. -/
def blendOvershare : Cert := witness
  [.const 1, .sub 6 0, .mul 0 3, .mul 7 4, .add 8 9, .mul 5 3, .sub 11 1, .mul 5 4, .sub 13 2, .mul 0 1,
   .mul 7 2, .add 15 16, .div 17 10, .sub 5 18, .mul 10 19, .mul 0 12, .mul 7 14, .add 21 22, .sub 20 23]
  [6/5, 27905/11628, 78797/38046, 5581/7595, 78797/100770, 37975/11628]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 7, some 0, none, false⟩, ⟨0, 3, some 0, none, true⟩,
   ⟨0, 4, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩, ⟨0, 12, some 0, none, false⟩,
   ⟨0, 14, some 0, none, false⟩, ⟨0, 19, some 0, none, false⟩, ⟨0, 24, some 0, some 0, false⟩]
theorem blendOvershare_faults : faults blendOvershare = [2, 8] := by decide +kernel

/-- Tampered: negative capacity at the X-point. -/
def blendNegativeCapacity : Cert := witness
  [.const 1, .sub 6 0, .mul 0 3, .mul 7 4, .add 8 9, .mul 5 3, .sub 11 1, .mul 5 4, .sub 13 2, .mul 0 1,
   .mul 7 2, .add 15 16, .div 17 10, .sub 5 18, .mul 10 19, .mul 0 12, .mul 7 14, .add 21 22, .sub 20 23]
  [1/2, 27905/11628, 78797/38046, 5581/7595, (-9/10), 37975/11628]
  [⟨0, 0, some 0, none, false⟩, ⟨0, 7, some 0, none, false⟩, ⟨0, 3, some 0, none, true⟩,
   ⟨0, 4, some 0, none, true⟩, ⟨0, 10, some 0, none, true⟩, ⟨0, 12, some 0, none, false⟩,
   ⟨0, 14, some 0, none, false⟩, ⟨0, 19, some 0, none, false⟩, ⟨0, 24, some 0, some 0, false⟩]
theorem blendNegativeCapacity_faults : faults blendNegativeCapacity = [4, 5, 7] := by decide +kernel

/-- Tampered: one increasing rule along the whole field line. -/
def foldOneRule : Cert where
  blocks := [⟨[.const (1/58564), .const 1, .sub 2 0, .mul 3 3, .const 1, .sub 5 1, .mul 4 4, .mul 7 4, .const 1,
      .sub 9 8, .neg 10], [], false⟩]
  pre := [(some (1/100), some 1)]
  states := [some ([(some (1/100), some 1)], [1])]
  claims := [⟨0, 6, some 0, none, true⟩, ⟨0, 11, some 0, none, true⟩]
theorem foldOneRule_faults : faults foldOneRule = [2] := by decide +kernel

/-- Tampered: friction without the returned heat. -/
def frictionNoHeat : Cert := witness
  [.neg 0, .add 5 3, .mul 2 4, .mul 3 3, .sub 7 8, .mul 2 1, .add 10 3, .mul 3 1, .add 12 4, .mul 0 1,
   .mul 1 6, .add 14 15, .add 16 4]
  [1, 2, 1/3, 0, 0]
  [⟨0, 2, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩,
   ⟨0, 11, some 0, some 0, false⟩, ⟨0, 13, some 0, some 0, false⟩, ⟨0, 17, some 0, some 0, false⟩,
   ⟨0, 4, some 0, none, false⟩]
theorem frictionNoHeat_faults : faults frictionNoHeat = [4] := by decide +kernel

/-- Tampered: negative friction. -/
def frictionNegative : Cert := witness
  [.neg 0, .add 5 3, .mul 2 4, .mul 3 3, .sub 7 8, .mul 2 1, .add 10 3, .mul 3 1, .add 12 4, .mul 0 1,
   .mul 1 6, .add 14 15, .add 16 4]
  [1, 2, (-1), 2, (-4)]
  [⟨0, 2, some 0, none, false⟩, ⟨0, 4, some 0, none, false⟩, ⟨0, 9, some 0, none, false⟩,
   ⟨0, 11, some 0, some 0, false⟩, ⟨0, 13, some 0, some 0, false⟩, ⟨0, 17, some 0, some 0, false⟩,
   ⟨0, 4, some 0, none, false⟩]
theorem frictionNegative_faults : faults frictionNegative = [1, 2, 7] := by decide +kernel

/-- Tampered: damped oscillator run backwards. -/
def reversedOscillator : Cert := witness
  [.mul 3 6, .mul 4 7, .mul 5 8, .add 9 10, .add 12 11, .mul 0 3, .mul 1 4, .mul 2 5, .add 14 15,
   .add 17 16, .mul 0 6, .mul 1 7, .mul 2 8, .add 19 20, .add 22 21, .mul 3 3, .mul 4 4, .mul 5 5,
   .add 24 25, .add 27 26, .mul 6 6, .mul 7 7, .mul 8 8, .add 29 30, .add 32 31, .mul 28 33, .mul 13 13,
   .sub 34 35]
  [(-2), 3, (-4), 1, 2, 1, 0, 0, 1]
  [⟨0, 18, some 0, some 0, false⟩, ⟨0, 23, some 0, none, false⟩, ⟨0, 36, some 0, none, true⟩]
theorem reversedOscillator_faults : faults reversedOscillator = [2] := by decide +kernel

/-- Tampered: steady motion with parallel gradients. -/
def alignedGradients : Cert := witness
  [.mul 3 6, .mul 4 7, .mul 5 8, .add 9 10, .add 12 11, .mul 0 3, .mul 1 4, .mul 2 5, .add 14 15,
   .add 17 16, .mul 0 6, .mul 1 7, .mul 2 8, .add 19 20, .add 22 21, .mul 3 3, .mul 4 4, .mul 5 5,
   .add 24 25, .add 27 26, .mul 6 6, .mul 7 7, .mul 8 8, .add 29 30, .add 32 31, .mul 28 33, .mul 13 13,
   .sub 34 35]
  [2, (-1), 0, 1, 2, 1, 1, 2, 1]
  [⟨0, 18, some 0, some 0, false⟩, ⟨0, 23, some 0, none, false⟩, ⟨0, 36, some 0, none, true⟩]
theorem alignedGradients_faults : faults alignedGradients = [3] := by decide +kernel

/-- Tampered: friction range that includes a negative value. -/
def entropyLeak : Cert where
  blocks := [⟨[.input (-1/10) 2, .input (-2) 2, .mul 2 2, .mul 1 3, .add 0 4], [⟨none, 0, [5]⟩], false⟩]
  pre := [(some 0, some 0)]
  states := [some ([(some 0, none)], [1])]
  claims := [⟨0, 4, some 0, none, false⟩, ⟨0, 0, some 0, none, false⟩]
theorem entropyLeak_faults : faults entropyLeak = [0] := by decide +kernel

/-! GENERATED: programs end -/

end IR
end UniversalCertUnification
