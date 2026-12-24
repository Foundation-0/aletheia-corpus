
def colK4Row (u : Nat) : Nat :=
  match u with
  | 0 => 1179789437436240
  | 1 => 17747647217925
  | 2 => 1164744933449745
  | 3 => 336658146853440
  | 4 => 934663266767700
  | 5 => 585099418550325
  | 6 => 1479123120705570
  | 7 => 35463596627250
  | 8 => 568653960578115
  | 9 => 286986562778400
  | 10 => 915158767641345
  | 11 => 1411773535433235
  | 12 => 91336860701700
  | _ => 0
def colK4 (u v : Nat) : Nat := (colK4Row u / (16 ^ v)) % 16

def colK5Row (u : Nat) : Nat :=
  match u with
  | 0 => 5366757737431877357298480
  | 1 => 8949516869245273399433475
  | 2 => 175910779198087317762195
  | 3 => 2758033992979449497846550
  | 4 => 7862876257953052570457490
  | 5 => 4841431321407184980554070
  | 6 => 2670653989921780687636800
  | 7 => 6734785889174734045799985
  | 8 => 6283556373056330713471065
  | 9 => 10002307928483413427189250
  | 10 => 10200681065417418747691365
  | 11 => 7722260343612836933892105
  | 12 => 10977568866540832097064840
  | 13 => 3798316688164163178235665
  | 14 => 8493269547502866966520965
  | 15 => 422080033218321491317320
  | 16 => 1904886108722712982032420
  | 17 => 4037741542430618090996775
  | 18 => 11486927489740055950493040
  | 19 => 1248352285709883679457895
  | 20 => 118963573093506656641140
  | _ => 0
def colK5 (u v : Nat) : Nat := (colK5Row u / (16 ^ v)) % 16

def col2Layer (m s1 u v : Nat) : Nat :=
  if u == 2 * m then
    if v < m then (2 * v) % m else (2 * (v - m) + s1) % m
  else if v == 2 * m then
    if u < m then (2 * u) % m else (2 * (u - m) + s1) % m
  else if u < m then
    if v < m then (u + v) % m else (u + (v - m)) % m
  else
    if v < m then ((u - m) + v) % m else ((u - m) + (v - m) + s1) % m

def bitSet (mask c : Nat) : Bool := (mask / (2 ^ c)) % 2 == 1
def setBit (mask c : Nat) : Nat := mask + 2 ^ c

def allCompat (col : Nat → Nat → Nat) (w cvw : Nat) (used : Nat) : List Nat → Bool
  | [] => true
  | u :: us =>
    let cuw := col u w
    if cuw == cvw || bitSet used cuw then false
    else allCompat col w cvw used us

def filterCands (col : Nat → Nat → Nat) (v : Nat) (chosen : List Nat) (used : Nat) : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let cvw := col v w
    if bitSet used cvw then filterCands col v chosen used ws
    else if allCompat col w cvw used chosen then w :: filterCands col v chosen used ws
    else filterCands col v chosen used ws

def addCols (col : Nat → Nat → Nat) (v : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | u :: us, acc =>
    let c := col u v
    if bitSet acc c then none else addCols col v us (setBit acc c)

def scanList (col : Nat → Nat → Nat) (need : Nat) (sub : List Nat → Nat → List Nat → Bool)
    (chosen : List Nat) (used : Nat) : List Nat → Bool
  | [] => true
  | v :: vs =>
    let okIn :=
      match addCols col v chosen used with
      | none => true
      | some used' =>
        match need with
        | 0 => false
        | _ =>
          let nc := filterCands col v chosen used' vs
          if nc.length < need then true
          else sub (v :: chosen) used' nc
    if !okIn then false
    else if vs.length < need + 1 then true
    else scanList col need sub chosen used vs

def noRainbow (col : Nat → Nat → Nat) : Nat → List Nat → Nat → List Nat → Bool
  | 0, _, _, _ => false
  | need + 1, chosen, used, cands =>
    scanList col need (noRainbow col need) chosen used cands

theorem k4_ok : noRainbow colK4 4 [] 0 [0,1,2,3,4,5,6,7,8,9,10,11,12] = true := rfl
theorem k5_ok : noRainbow colK5 5 [] 0 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] = true := rfl
