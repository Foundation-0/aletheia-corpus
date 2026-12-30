import Hubbard.Data
namespace Hubbard
set_option maxRecDepth 1000000
noncomputable section
@[reducible] def step0 (_tab _nc : Nat) (_W : Int) (_d : PL) (c : Cont) : Cont := fun h P N S => force (Nat.shiftRight h 24) fun h' => c h' P N S
@[reducible] def step1 (tab nc : Nat) (_W : Int) (d : PL) (c : Cont) : Cont := fun h P N S =>
  force (Nat.mod h 16384) fun i => force (Nat.land (Nat.shiftRight h 14) 975) fun t => force (fld tab i) fun F =>
  bif' (Nat.ble (Nat.succ i) nc) (bif' (cmp t d (Nat.mod F 8) (Nat.shiftRight F 8)) (force (Nat.shiftRight h 24) fun h' => c h' P N S) false) false
def prodG (st : Int → PL → Cont → Cont) (sec : Bool) (W : Int) (x y : Seed Nat) (c : Cont) : Cont :=
  bif' sec
    (bif' (Nat.beq x.2 y.2)
      (forceInt (Int.mul 2 W) fun W2 => mulF (st W2) x.1 (revK y.1) [] (forceInt (Int.neg W) fun Wm =>
        mulF (fun z c' => mulF (st Wm) z (revK y.1) [] c') x.1 [(y.2, x.2)] [] c))
      (forceInt (Int.neg W) fun Wm => mulF (fun z c' => mulF (st Wm) z (revK y.1) [] c') x.1 [(y.2, x.2)] [] c))
    (mulF (st W) (revK x.1) y.1 [(x.2, y.2)] c)
def kstepG (st : Int → PL → Cont → Cont) (sec : Bool) (ix iy : List (Seed Nat)) (k : Nat) (W : Int) (c : Cont) : Cont := fun h P N S =>
  force (Nat.mod h 8) fun g => force (mulT g k) fun g2 => force (Nat.shiftRight h 4) fun h' =>
    bif' (Nat.beq (Nat.mod (Nat.shiftRight h 3) 2) 1)
      (prodG st sec W (nth ([], 0) iy g2) (nth ([], 0) ix g) c h' P N S)
      (prodG st sec W (nth ([], 0) ix g) (nth ([], 0) iy g2) c h' P N S)
def kloopG (st : Int → PL → Cont → Cont) (sec : Bool) (ix iy : List (Seed Nat)) (Ws : List Int) : Nat → Cont → Cont :=
  lrec (fun _ c => c) (fun W _ ih k c => forceInt W fun W' => kstepG st sec ix iy k W' (force (Nat.succ k) fun k' => ih k' c)) Ws
def walkG (st : Int → PL → Cont → Cont) (sec : Bool) (i : Nat) : Bool :=
  let x := nth ⟨[], []⟩ Data.orbs i
  let h := nth [] (if sec then Data.hint1 else Data.hint0) i
  lrec (fun _ => true) (fun y _ ih hs => lrec false (fun h t _ => kloopG st sec x.im y.im [1,1,1,1,1,1,1,1] 0 (fun _ _ _ _ => ih t) h 0 0 0) hs) (Data.orbs.drop i) h
set_option Elab.async false
set_option profiler true
theorem t0 : walkG (step0 Data.tab 6333) false 0 = true := by decide +kernel
theorem t1 : walkG (step0 Data.tab 6333) false 30 = true := by decide +kernel
theorem t2 : walkG (step0 Data.tab 6333) true 30 = true := by decide +kernel
theorem t3 : walkG (step0 Data.tab 6333) true 50 = true := by decide +kernel
end
end Hubbard
