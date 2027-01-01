import Cone.Coding

namespace UniversalDet.Stronger.Cone
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Boundary.ChoiceGame
open Classical
variable {D A x y z H : Z}


theorem read_move (m : ModelsZF D) (s : Strat) (l : Pos) :
    Machine.mu (oracle (negative D (strategyZ s))) (code l) =
      Part.some (val (s l)) := by
  apply Part.eq_some_iff.mpr
  unfold Machine.mu
  apply (Nat.mem_rfind (n := val (s l))
    (p := fun i => Part.map (fun k => decide (k = 0)) (oracle (negative D (strategyZ s))
      (Nat.pair (code l) i)))).mpr
  simp only [oracle,Part.map_some,Part.mem_some_iff,eq_comm (a := true),eq_comm (a := false),
    decide_eq_true_eq,decide_eq_false_iff_not, negative_zero m]
  exact ⟨trivial, fun h => Nat.ne_of_lt h⟩

def mix (k n : ℕ) : ℕ :=
  if n.unpair.1 % 2 = k then n.unpair.2.unpair.1 else n.unpair.2.unpair.2

theorem mix_prim (k : ℕ) : Nat.Primrec (mix k) := by
  apply Primrec.nat_iff.mp
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.const 2)) (Primrec.const k))
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

def decideTurn (k : ℕ) (r x : Z) (a : ℕ) : Part ℕ :=
  let p := a.unpair
  (Machine.mu (oracle r) p.2).bind fun j =>
    Part.some (if p.1 % 2 = k then j else bit x (p.1 / 2))

theorem decide_recursive (k : ℕ) (h : Computes x z) :
    Nat.RecursiveIn {oracle x} (decideTurn k z x) := by
  have r : Nat.RecursiveIn {oracle x} (Machine.mu (oracle z)) := .rfind (RecursiveIn.iff_nat.mp h)
  have o : Nat.RecursiveIn {oracle x} (oracle x) := .oracle _ rfl
  have half : Nat.Primrec (fun n : ℕ => n.unpair.1 / 2) :=
    Primrec.nat_iff.mp (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
  apply ((mix_prim k).recursiveIn.comp
    (Nat.RecursiveIn.left.pair ((r.comp .right).pair (o.comp half.recursiveIn)))).of_eq
  intro a
  simp [mix,decideTurn,oracle,Seq.seq,Part.bind_assoc]

def step (f : ℕ →. ℕ) (a : ℕ) : Part ℕ :=
  (f a.unpair.2).bind fun i => Part.some (Nat.pair a.unpair.2.unpair.2 i + 1)

theorem step_recursive {f : ℕ →. ℕ} (r : Nat.RecursiveIn {oracle x} f) :
    Nat.RecursiveIn {oracle x} (step f) := by
  apply (Nat.RecursiveIn.succ.comp ((Nat.RecursiveIn.right.comp .right).pair (r.comp .right))).of_eq
  intro i
  simp [step,Seq.seq]
  change Part.bind (Part.map (Nat.pair i.unpair.2.unpair.2)
    (Part.bind (Part.some i.unpair.2) (fun n => f n))) (fun y => Part.some (y+1)) = _
  rw [Part.bind_some,Part.bind_map]

theorem state_recursive {f : ℕ →. ℕ} (r : Nat.RecursiveIn {oracle x} f)
    (p : PlayNat) (h : ∀ n, f (Nat.pair n (code (prefixAt p n))) = Part.some (val (p n))) :
    Nat.RecursiveIn {oracle x} (fun n => Part.some (code (prefixAt p n))) := by
  have g : Nat.RecursiveIn {oracle x}
      (fun i => Machine.recurse (fun _ => 0) (step f) i.unpair.1 i.unpair.2) :=
    Nat.RecursiveIn.prec .zero (step_recursive r)
  apply (g.comp ((Nat.Primrec.const 0).pair Nat.Primrec.id).recursiveIn).of_eq
  intro n
  change Part.bind (Part.some (Nat.pair 0 n))
    (fun i => Machine.recurse (fun _ => 0) (step f) i.unpair.1 i.unpair.2) = _
  rw [Part.bind_some,Nat.unpair_pair]
  induction n with
  | zero => rfl
  | succ n ih =>
    change Part.bind (Machine.recurse (fun _ => 0) (step f) 0 n)
      (fun i => step f (Nat.pair 0 (Nat.pair n i))) = _
    rw [ih,Part.bind_some]
    simp [step,h,Search.prefix_succ,code_next]

theorem moves_recursive {f : ℕ →. ℕ} (r : Nat.RecursiveIn {oracle x} f)
    (p : PlayNat) (h : ∀ n, f (Nat.pair n (code (prefixAt p n))) = Part.some (val (p n))) :
    Nat.RecursiveIn {oracle x} (fun n => Part.some (val (p n))) := by
  apply (r.comp (Nat.Primrec.id.recursiveIn.pair (state_recursive r p h))).of_eq
  intro n
  simp [Seq.seq]
  exact (Part.bind_some _ (fun i => f i)).trans (h n)

def digits (p : Z) := omegaZ.sep fun i => pair i (natZ 1) ∈ p

theorem digits_bit (p : PlayNat) (n : ℕ) :
    bit (digits (playZ p)) n = if val (p n) = 1 then 1 else 0 := by
  have h : natZ n ∈ digits (playZ p) ↔ val (p n) = 1 := by
    rw [digits,mem_sep,and_iff_right (natZ_in_omega _),playZ,seqZ_apply,← val_spec (p n),natZ_inj]
  simp only [bit,h]

theorem computes_play (m : ModelsZF D) (s : Strat)
    (h : Computes x (negative D (strategyZ s))) (p : PlayNat) (k : ℕ)
    (r : ∀ n, val (p n) =
      if n % 2 = k then val (s (prefixAt p n)) else bit x (n / 2)) :
    Computes x (digits (playZ p)) := by
  have eq (n : ℕ) : decideTurn k (negative D (strategyZ s)) x (Nat.pair n (code (prefixAt p n))) =
      Part.some (val (p n)) := by simp [decideTurn,read_move m,r]
  have one : Nat.Primrec (fun i => if i = 1 then 1 else 0) :=
    Primrec.nat_iff.mp (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
      (Primrec.const 1) (Primrec.const 0))
  apply RecursiveIn.iff_nat.mpr
  apply (one.recursiveIn.comp (moves_recursive (decide_recursive k h) p eq)).of_eq
  intro n
  simp [oracle,digits_bit]

end
end UniversalDet.Stronger.Cone
