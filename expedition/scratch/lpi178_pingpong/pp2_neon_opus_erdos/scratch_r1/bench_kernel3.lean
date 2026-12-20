
def colK4Packed : Nat := 6358627367424590899383654279795226816408462000611537790721433694686213553594057207617188096345879745628925794285193239892661994650382332721662957670493450052101998261828806429958337225779890350021935440
def colK4 (u v : Nat) : Nat := (colK4Packed / (16 ^ (u * 13 + v))) % 16

def colK5Packed : Nat := 6394501820057619583654086453752088150876226883901723072984510240929680152382225626202061435558591914526014810934541044543017307200676685074507306962072284087521532419007140415324372100996751148911495739681173395110323011935786987062713747261450646429913676405517072402807028669901498169738618066105110219998687768583142927639363558998707700932309728812802664854286007924390414384313051783685168005292147636417488602055472551391920131102840545445398642806702230234126176652687040008058087966864989313575480219301778070788873806640
def colK5 (u v : Nat) : Nat := (colK5Packed / (16 ^ (u * 21 + v))) % 16

def col2Layer (m s1 u v : Nat) : Nat :=
  if u == 2 * m then
    if v < m then (2 * v) % m else (2 * (v - m) + s1) % m
  else if v == 2 * m then
    if u < m then (2 * u) % m else (2 * (u - m) + s1) % m
  else if u < m then
    if v < m then (u + v) % m else (u + (v - m)) % m
  else
    if v < m then ((u - m) + v) % m else ((u - m) + (v - m) + s1) % m

-- Pure GMP-primitive bitmask ops!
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
