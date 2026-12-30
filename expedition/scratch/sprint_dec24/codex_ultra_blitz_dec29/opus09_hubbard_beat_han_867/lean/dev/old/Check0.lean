import Hubbard.State

/-!
# The certificate checker

All functions are written with recursors and the primitive operations on natural numbers, because they are evaluated by
the kernel.  `Sound.lean` proves that acceptance implies the energy bound, whatever the data are.

Site code `n` stands for the site `(n % 64 - 8, n / 64 - 8)`.
-/

namespace Hubbard
noncomputable section

/-- evaluate `x` before calling `f` -/
@[reducible] def force {β : Type} (x : Nat) (f : Nat → β) : β := Nat.rec (motive := fun _ => β) (f 0) (fun m _ => f (Nat.succ m)) x
@[reducible] def forceInt {β : Type} (x : Int) (f : Int → β) : β :=
  Int.rec (motive := fun _ => β) (fun m => force m fun m => f (Int.ofNat m)) (fun m => force m fun m => f (Int.negSucc m)) x
@[reducible] def lrec {α β : Type} (z : β) (f : α → List α → β → β) (l : List α) : β := List.rec (motive := fun _ => β) z f l
@[reducible] def bif' {β : Type} (b : Bool) (x y : β) : β := Bool.rec (motive := fun _ => β) y x b

abbrev PL := List (Nat × Nat)

/-- lane width of the accumulators, in bits -/
abbrev wA : Nat := 128
/-- lane width of the factor columns -/
abbrev wL : Nat := 112
/-- offset of factor entries -/
abbrev offL : Nat := 0x400000000000
/-- offset of Gram entries -/
abbrev offG : Nat := 0x8000000000000000000000000000

/-- `nth l k d` -/
def nth {α : Type} (d : α) (l : List α) : Nat → α :=
  lrec (fun _ => d) (fun a _ ih k => Nat.rec (motive := fun _ => α) a (fun m _ => ih m) k) l

def revK (l : PL) : PL := lrec [] (fun p _ ih => (p.2, p.1) :: ih) l

def le2 (p q : Nat × Nat) : Bool := bif' (Nat.ble q.1 p.1) (bif' (Nat.ble p.1 q.1) (Nat.ble p.2 q.2) false) true
def ins (p : Nat × Nat) (l : PL) : PL := lrec [p] (fun q t ih => bif' (le2 p q) (p :: q :: t) (q :: ih)) l
/-- insert all of `acc` into `D` -/
def mrg (acc D : PL) : PL := lrec D (fun p _ ih => ins p ih) acc
def rapp (pre : PL) : PL → PL := lrec (fun t => t) (fun a _ ih t => ih (a :: t)) pre

/-- continuation: remaining hints, positive accumulator, negative accumulator, total weight -/
abbrev Cont := Nat → Nat → Nat → Nat → Bool

/-- does the sorted pair list `d` equal the `p` pairs stored in `N`, translated by `t`? -/
def cmp (t : Nat) (d : PL) : Nat → Nat → Bool :=
  lrec (fun p _ => Nat.beq p 0) (fun q _ ih p N => Nat.rec (motive := fun _ => Bool) false (fun p' _ =>
    bif' (Nat.beq q.1 (Nat.add (Nat.mod N 4096) t)) (bif' (Nat.beq q.2 (Nat.add (Nat.mod (Nat.shiftRight N 12) 4096) t))
      (force (Nat.shiftRight N 24) (ih p')) false) false) p) d

/-- the stored code of class `i` -/
@[reducible] def fld (tab i : Nat) : Nat := Nat.mod (Nat.shiftRight tab (Nat.mul 128 i)) 0x100000000000000000000000000000000

/-- account for `W * (moment of d)` -/
def step (tab nc : Nat) (W : Int) (d : PL) (c : Cont) : Cont := fun h P N S =>
  force (Nat.mod h 16384) fun i => force (Nat.land (Nat.shiftRight h 14) 975) fun t => force (fld tab i) fun F =>
  bif' (Nat.ble (Nat.succ i) nc)
   (bif' (cmp t d (Nat.mod F 8) (Nat.shiftRight F 8))
    (force (Nat.shiftRight h 24) fun h' =>
      Int.rec (motive := fun _ => Bool)
        (fun m => force (Nat.add P (Nat.shiftLeft m (Nat.mul 128 i))) fun P' => force (Nat.add S m) fun S' => c h' P' N S')
        (fun m => force (Nat.add N (Nat.shiftLeft (Nat.succ m) (Nat.mul 128 i))) fun N' => force (Nat.add S (Nat.succ m)) fun S' => c h' P N' S') W)
    false) false

/-- run `g` over all contractions of an annihilator at `j` with `D` -/
def contrF (j : Nat) (g : PL → Nat → Cont → Cont) (D : PL) : PL → Cont → Cont :=
  lrec (fun _ c => c) (fun q t ih pre c => bif' (Nat.beq j q.1) (g (rapp pre t) q.2 (ih (q :: pre) c)) (ih (q :: pre) c)) D

/-- run `st` over all terms of the product `E D * E D'`, with the pairs `acc` added -/
def mulF (st : PL → Cont → Cont) (D : PL) : PL → PL → Cont → Cont :=
  lrec (fun D' acc c => st (mrg acc D') c)
    (fun p _ ih D' acc c => ih D' (p :: acc) (contrF p.2 (fun r l c' => ih r ((p.1, l) :: acc) c') D' [] c)) D

/-- all terms of `W * Y sec x y` -/
def prodF (tab nc : Nat) (sec : Bool) (W : Int) (x y : Seed Nat) (c : Cont) : Cont :=
  bif' sec
    (bif' (Nat.beq x.2 y.2)
      (forceInt (Int.mul 2 W) fun W2 => mulF (step tab nc W2) x.1 (revK y.1) [] (forceInt (Int.neg W) fun Wm =>
        mulF (fun z c' => mulF (step tab nc Wm) z (revK y.1) [] c') x.1 [(y.2, x.2)] [] c))
      (forceInt (Int.neg W) fun Wm => mulF (fun z c' => mulF (step tab nc Wm) z (revK y.1) [] c') x.1 [(y.2, x.2)] [] c))
    (mulF (step tab nc W) (revK x.1) y.1 [(x.2, y.2)] c)

/-- one relative orientation `k`; the hint chooses a common rotation and the order of the factors -/
def kstep (tab nc : Nat) (sec : Bool) (ix iy : List (Seed Nat)) (k : Nat) (W : Int) (c : Cont) : Cont := fun h P N S =>
  force (Nat.mod h 8) fun g => force (mulT g k) fun g2 => force (Nat.shiftRight h 4) fun h' =>
    bif' (Nat.beq (Nat.mod (Nat.shiftRight h 3) 2) 1)
      (prodF tab nc sec W (nth ([], 0) iy g2) (nth ([], 0) ix g) c h' P N S)
      (prodF tab nc sec W (nth ([], 0) ix g) (nth ([], 0) iy g2) c h' P N S)

def kloop (tab nc : Nat) (sec : Bool) (ix iy : List (Seed Nat)) (Ws : List Int) : Nat → Cont → Cont :=
  lrec (fun _ c => c) (fun W _ ih k c => forceInt W fun W' => kstep tab nc sec ix iy k W' (force (Nat.succ k) fun k' => ih k' c)) Ws

/-- A Gram block `weight * L Lᵀ` with character `ph`; the columns of `L` are packed naturals. -/
structure Blk where
  n : Nat
  ph : List Int
  wt : Nat
  cols : List Nat

/-- An operator orbit: its eight images and, for each block, its rows `(index, group element)`. -/
structure Orb where
  im : List (Seed Nat)
  rows : List (List (Nat × Nat))

def ones (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => Nat.add 1 (Nat.shiftLeft ih 112)) n
def ent (C i : Nat) : Int := Int.sub (Int.ofNat (Nat.mod (Nat.shiftRight C (Nat.mul 112 i)) 0x10000000000000000000000000000)) (Int.ofNat offL)

/-- packed row `i` of the Gram matrix -/
def rowpack (b : Blk) (i : Nat) : Nat :=
  force (ones b.n) fun o => force (Nat.mul offL o) fun oL =>
    Int.toNat (Int.add (lrec 0 (fun C _ ih => Int.add (Int.mul (ent C i) (Int.sub (Int.ofNat C) (Int.ofNat oL))) ih) b.cols) (Int.ofNat (Nat.mul offG o)))
def gent (R j : Nat) : Int := Int.sub (Int.ofNat (Nat.mod (Nat.shiftRight R (Nat.mul 112 j)) 0x10000000000000000000000000000)) (Int.ofNat offG)

def invT (g : Nat) : Nat := Nat.mod (Nat.shiftRight 0o76541230 (Nat.mul 3 g)) 8
def psi (ph : List Int) (g g' k : Nat) : Int :=
  lrec 0 (fun g0 _ ih => Int.add (Int.mul (nth 0 ph g0) (nth 0 ph (mulT (mulT (mulT g0 g) k) (invT g')))) ih) [0, 1, 2, 3, 4, 5, 6, 7]
def psiL (ph : List Int) (g g' : Nat) : List Int := [psi ph g g' 0, psi ph g g' 1, psi ph g g' 2, psi ph g g' 3, psi ph g g' 4, psi ph g g' 5, psi ph g g' 6, psi ph g g' 7]

/-- rows of the Gram matrix belonging to one orbit: block, block number, list of (group element, packed row) -/
abbrev RowsX := List (Blk × Nat × List (Nat × Nat))

def rowsB {β : Type} (b : Blk) (l : List (Nat × Nat)) : (List (Nat × Nat) → β) → β :=
  lrec (fun c => c []) (fun p _ ih c => force (rowpack b p.1) fun R => ih (fun r => c ((p.2, R) :: r))) l
def rowsX {β : Type} (rows : List (List (Nat × Nat))) (bs : List Blk) : Nat → (RowsX → β) → β :=
  lrec (fun _ c => c []) (fun b _ ih i c => rowsB b (nth [] rows i) fun r => ih (Nat.succ i) fun rs => c ((b, i, r) :: rs)) bs

def addv (v : Int) (a : List Int) : List Int → List Int :=
  lrec (fun _ => []) (fun x _ ih l => lrec [] (fun y ys _ => Int.add (Int.mul v x) y :: ih ys) l) a
/-- the eight weights of a pair of orbits, times `f` -/
def wts (f : Int) (rx : RowsX) (ry : List (List (Nat × Nat))) : List Int :=
  lrec [0, 0, 0, 0, 0, 0, 0, 0] (fun b _ ih => lrec ih (fun q _ ih2 => lrec ih2 (fun p _ ih3 =>
    forceInt (Int.mul (Int.mul f (Int.ofNat b.1.wt)) (gent p.2 q.1)) fun v => addv v (psiL b.1.ph p.1 q.2) ih3) b.2.2) (nth [] ry b.2.1)) rx

/-- all partners `y` of the orbit `x`, with one hint per partner -/
def yloop (tab nc : Nat) (sec : Bool) (ix : List (Seed Nat)) (rx : RowsX) (f : Int) (ys : List Orb) (c : Cont) : List Nat → Nat → Nat → Nat → Bool :=
  lrec (fun _ => c 0) (fun y _ ih hs => lrec (fun _ _ _ => false) (fun h t _ => kloop tab nc sec ix y.im (wts f rx y.rows) 0 (fun _ => ih t) h) hs) ys

/-- all unordered pairs of orbits -/
def xloop (tab nc : Nat) (sec : Bool) (bs : List Blk) (xs : List Orb) (c : Cont) : List (List Nat) → Nat → Nat → Nat → Bool :=
  lrec (fun _ => c 0) (fun x t ih hs => lrec (fun _ _ _ => false) (fun h ht _ P N S => rowsX x.rows bs 0 fun rx =>
    yloop tab nc sec x.im rx 1 [x] (fun _ => yloop tab nc sec x.im rx 2 t (fun _ => ih ht) (List.tail h)) h P N S) hs) xs

/-- A linear identity between moments: multiplier, three creation sites, three annihilation sites, further pairs, hint. -/
structure Ward where
  m : Int
  i : Nat
  j : Nat
  k : Nat
  x : Nat
  y : Nat
  z : Nat
  D : PL
  h : Nat

def wloop (tab nc : Nat) (ws : List Ward) : Cont → Nat → Nat → Nat → Bool :=
  lrec (fun c => c 0) (fun w _ ih c =>
    (step tab nc w.m (mrg [(w.i, w.x), (w.j, w.y), (w.k, w.z)] w.D) <| step tab nc w.m (mrg [(w.i, w.x), (w.j, w.z), (w.k, w.y)] w.D) <|
     step tab nc w.m (mrg [(w.i, w.y), (w.j, w.x), (w.k, w.z)] w.D) <| step tab nc w.m (mrg [(w.i, w.y), (w.j, w.z), (w.k, w.x)] w.D) <|
     step tab nc w.m (mrg [(w.i, w.z), (w.j, w.x), (w.k, w.y)] w.D) <| step tab nc w.m (mrg [(w.i, w.z), (w.j, w.y), (w.k, w.x)] w.D) (fun _ => ih c)) w.h) ws

/-- The identity `moment of D = moment of D'`, where `D'` is the image of `D` under the point-group map `g`, reversed if `r`. -/
structure Sym where
  m : Int
  g : Nat
  r : Bool
  D : PL
  D' : PL
  h : Nat

def sloop (tab nc : Nat) (ws : List Sym) : Cont → Nat → Nat → Nat → Bool :=
  lrec (fun c => c 0) (fun w _ ih c => step tab nc w.m (mrg w.D []) (step tab nc (Int.neg w.m) (mrg w.D' []) (fun _ => ih c)) w.h) ws

/-- `a + ∑ |P_i - N_i|` over the remaining `n` lanes -/
def tailAbs (n : Nat) : Nat → Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → (Nat → Bool) → Bool) (fun _ _ a c => c a) (fun _ ih P N a c =>
    force (Nat.mod P 0x100000000000000000000000000000000) fun p => force (Nat.mod N 0x100000000000000000000000000000000) fun q =>
    force (Nat.shiftRight P 128) fun P' => force (Nat.shiftRight N 128) fun N' => force (Nat.add a (Nat.add (Nat.sub p q) (Nat.sub q p))) fun a' => ih P' N' a' c) n

/-- final comparison, `lam` is the common scale and `-num/den` the claimed bound; classes `0, 1, 2, 3` are the unit,
the density, the hopping term and the double occupancy -/
def final (nc lam num den : Nat) : Cont := fun _ P N S =>
  bif' (Nat.ble (Nat.succ S) 0x100000000000000000000000000000000)
   (let d := fun i => Int.sub (Int.ofNat (fld P i)) (Int.ofNat (fld N i))
    forceInt (d 0) fun d0 => forceInt (d 1) fun d1 => forceInt (Int.add (d 2) (Int.ofNat lam)) fun d2 => forceInt (Int.sub (d 3) (Int.ofNat lam)) fun d3 =>
    tailAbs (Nat.sub nc 4) (Nat.shiftRight P 512) (Nat.shiftRight N 512) (Nat.add (Int.natAbs d2) (Int.natAbs d3)) fun a =>
      Int.ble' (Int.add (Int.mul (Int.ofNat den) (Int.add (Int.add (Int.mul 8 d0) (Int.mul 7 d1)) (Int.ofNat (Nat.mul 1024 a)))) 0) (Int.ofNat (Nat.mul (Nat.mul 2 lam) num)))
   false

/-! ### Static checks of the tables -/

def all' {α : Type} (l : List α) (f : α → Bool) : Bool := lrec true (fun a _ ih => bif' (f a) ih false) l
def digOk (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun C => Nat.beq C 0) (fun _ ih C =>
    bif' (Nat.ble (Nat.mod C 0x10000000000000000000000000000) 0x800000000000) (force (Nat.shiftRight C 112) ih) false) n
def blkOk (b : Blk) : Bool := bif' (Nat.ble b.cols.length 512) (all' b.cols (digOk b.n)) false

/-- the site of a code -/
def st (n : Nat) : Site := ((((n % 64 : Nat) : Int) - 8), ((n / 64 : Nat) : Int) - 8)

def eqPL (a b : List (Site × Site)) : Bool := decide (a = b)
def imOk1 (o : Orb) (g : Nat) : Bool :=
  let a := nth ([], 0) o.im g; let b := nth ([], 0) o.im 0
  (eqPL (onP st a.1) (onP (act g) (onP st b.1)) || eqPL (onP st a.1).reverse (onP (act g) (onP st b.1))) && decide (st a.2 = act g (st b.2))
def imOk (o : Orb) : Bool := all' [0, 1, 2, 3, 4, 5, 6, 7] (imOk1 o)
/-- row numbers are in range and group elements are below eight -/
def rowOk (bs : List Blk) (o : Orb) : Bool :=
  lrec (fun _ => true) (fun b _ ih i => bif' (all' (nth [] o.rows i) (fun p => bif' (Nat.ble (Nat.succ p.1) b.n) (Nat.ble p.2 7) false)) (ih (Nat.succ i)) false) bs 0
def symOk (w : Sym) : Bool :=
  Nat.ble w.g 7 && bif' w.r (eqPL (rev (onP st w.D')) (onP (act w.g) (onP st w.D))) (eqPL (onP st w.D') (onP (act w.g) (onP st w.D)))
/-- every stored site has first coordinate code at most 48, so that translations by at most 15 do not overflow -/
def tabOk (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih T => force (Nat.shiftRight (Nat.mod T 0x100000000000000000000000000000000) 8) fun F =>
    bif' (all' [0, 12, 24, 36, 48, 60, 72, 84, 96, 108, 120, 132, 144, 156] (fun s => Nat.ble (Nat.mod (Nat.shiftRight F s) 64) 48)) (force (Nat.shiftRight T 128) ih) false) n

structure Cert where
  nc : Nat
  tab : Nat
  orbs : List Orb
  blk0 : List Blk
  blk1 : List Blk
  hint0 : List (List Nat)
  hint1 : List (List Nat)
  ward : List Ward
  sym : List Sym
  lam : Nat

/-- the whole dynamic part -/
def Cert.run (C : Cert) (num den : Nat) : Bool :=
  xloop C.tab C.nc false C.blk0 C.orbs (fun _ => xloop C.tab C.nc true C.blk1 C.orbs (fun _ => wloop C.tab C.nc C.ward (fun _ => sloop C.tab C.nc C.sym (final C.nc C.lam num den))) C.hint1) C.hint0 0 0 0

end
end Hubbard
