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

-- Orbit min for m=28, s1=7, U = [1, 5, 9, 13, 17, 25]
def orbitMin28 (x : Nat) : Nat :=
  let a := x % 28
  let b := (5 * x) % 28
  let c := (9 * x) % 28
  let d := (13 * x) % 28
  let e := (17 * x) % 28
  let f := (25 * x) % 28
  min a (min b (min c (min d (min e f))))

def allCompat (col : Nat → Nat → Nat) (w cvw : Nat) (used : Nat) : List Nat → Bool
  | [] => true
  | u :: us =>
    let cuw := col u w
    if cuw == cvw || bitSet used cuw then false
    else allCompat col w cvw used us

def filterCands28 (r v : Nat) (chosen : List Nat) (used : Nat) : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let okOrb :=
      if v < 28 && w < 28 then
        orbitMin28 ((w + 28 - v) % 28) >= r && orbitMin28 ((v + 28 - w) % 28) >= r
      else true
    if !okOrb then filterCands28 r v chosen used ws
    else
      let cvw := col2Layer 28 7 v w
      if bitSet used cvw then filterCands28 r v chosen used ws
      else if allCompat (col2Layer 28 7) w cvw used chosen then w :: filterCands28 r v chosen used ws
      else filterCands28 r v chosen used ws

def addCols (col : Nat → Nat → Nat) (v : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | u :: us, acc =>
    let c := col u v
    if bitSet acc c then none else addCols col v us (setBit acc c)

def countA : List Nat → Nat
  | [] => 0
  | w :: ws => if w < 28 then 1 + countA ws else countA ws

def scanList28 (r need : Nat) (sub : List Nat → Nat → Nat → List Nat → Bool)
    (chosen : List Nat) (used nA : Nat) : List Nat → Bool
  | [] => true
  | v :: vs =>
    if v >= 28 && nA < 4 then true
    else
      let okIn :=
        match addCols (col2Layer 28 7) v chosen used with
        | none => true
        | some used' =>
          match need with
          | 0 => false
          | _ =>
            let nA' := if v < 28 then nA + 1 else nA
            let nc := filterCands28 r v chosen used' vs
            if nc.length < need || nA' + countA nc < 4 then true
            else sub (v :: chosen) used' nA' nc
      if !okIn then false
      else if vs.length < need + 1 then true
      else scanList28 r need sub chosen used nA vs

def noRainbow28 (r : Nat) : Nat → List Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _ => false
  | need + 1, chosen, used, nA, cands =>
    scanList28 r need (noRainbow28 r need) chosen used nA cands

def initCands28 (r : Nat) : List Nat :=
  let mask0 := setBit 0 (col2Layer 28 7 0 r)
  let cA := (List.range 28).filter (fun x =>
    x != 0 && x != r &&
    orbitMin28 x >= r && orbitMin28 ((28 - x) % 28) >= r &&
    orbitMin28 ((x + 28 - r) % 28) >= r && orbitMin28 ((r + 28 - x) % 28) >= r &&
    col2Layer 28 7 0 x != col2Layer 28 7 r x &&
    !(bitSet mask0 (col2Layer 28 7 0 x)) && !(bitSet mask0 (col2Layer 28 7 r x)))
  let cB := (List.range 29).map (· + 28) |>.filter (fun v =>
    col2Layer 28 7 0 v != col2Layer 28 7 r v &&
    !(bitSet mask0 (col2Layer 28 7 0 v)) && !(bitSet mask0 (col2Layer 28 7 r v)))
  cA ++ cB

def checkRep28 (r : Nat) : Bool :=
  noRainbow28 r 6 [r, 0] (setBit 0 (col2Layer 28 7 0 r)) 2 (initCands28 r)

theorem k8_rep1 : checkRep28 1 = true := rfl
theorem k8_rep2 : checkRep28 2 = true := rfl
theorem k8_rep3 : checkRep28 3 = true := rfl
theorem k8_rep4 : checkRep28 4 = true := rfl
theorem k8_rep7 : checkRep28 7 = true := rfl
theorem k8_rep14 : checkRep28 14 = true := rfl
theorem k8_rep21 : checkRep28 21 = true := rfl
