from pathlib import Path
s=Path('tmp/prev.lean').read_text()
s=s[:s.index('private theorem lowerIndex')]+'''-- The double step brings every nonzero index to 1 or 2.
-- A second permutation fixes 0 and sends 2 to 1.
private def hop (n i : Nat) := step n (step n i)

private theorem lowerIndex {p : Nat → Prop} {n : Nat}
    (advance : ∀ i, p i → p (hop n i)) (last : p 2 → p 1)
    (x : Nat) (h : p (x+1)) : p 1 := by
  have aux (i : Nat) : (p (i+1) → p 1) ∧ (p (i+2) → p 1) := by
    induction i with
    | zero => exact ⟨id, last⟩
    | succ j ih => exact ⟨ih.2, fun e => ih.1 (advance (j+3) e)⟩
  exact (aux x).1 h

private theorem normalise {n g flip small p q k t x y}
    (a : Action n g (hop n) p) (r : Action n g small q)
    (r0 : small 0 = 0) (r2 : small 2 = 1)
    (b : Action n g flip id) (b1 : flip 1 = 0)
    (h : Hit n g k t x y) : Hit n g k t 0 1 := by
  have start : ∃ z, Hit n g k t 0 z := by
    cases x with
    | zero => exact ⟨y,h⟩
    | succ i =>
      have last : (∃ z, Hit n g k t 2 z) → ∃ z, Hit n g k t 1 z := by
        rintro ⟨z,hz⟩
        have v := move r hz
        rw [r2] at v
        exact ⟨_,v⟩
      have h1 := lowerIndex (p := fun j => ∃ l, Hit n g k t j l) (n := n)
        (fun _ ⟨l,hl⟩ => ⟨hop n l, move a hl⟩) last i ⟨y,h⟩
      obtain ⟨l,hl⟩ := h1
      have h2 := move b hl
      rw [b1] at h2
      exact ⟨_,h2⟩
  obtain ⟨z,hz⟩ := start
  cases z with
  | zero =>
    obtain ⟨_,_,v,_⟩ := hz
    exact False.elim ((List.pairwise_cons.mp v.1).1 0 (.head _) rfl)
  | succ i =>
    have last (u : Hit n g k t 0 2) : Hit n g k t 0 1 := by
      have v := move r u
      rw [r0, r2] at v
      exact v
    exact lowerIndex (p := Hit n g k t 0) (n := n) (fun _ e => move a e) last i hz

'''+s[s.index('private def unused'):]
s=s.replace('(flip : Nat → Nat) (k t : Nat)','(flip small : Nat → Nat) (p q : Bool → Bool) (k t : Nat)').replace('(mult : acts a (step a.n) Bool.not = true)','''(mult : acts a (hop a.n) p = true)
    (other : acts a small q = true) (r0 : small 0 = 0) (r2 : small 2 = 1)''').replace('(normalise (actionOf mult) (actionOf reflect) atOne h)','(normalise (actionOf mult) (actionOf other) r0 r2 (actionOf reflect) atOne h)')
s=s[:s.index('def graph49')] + '''-- Bit x*n+y gives the colour at (x,y). The six-bit entries below
-- give the permutation x ↦ 1-x in the same vertex order.
''' +Path('runs/defs49').read_text() + Path('runs/defs61').read_text()+'''
-- In the field of order 49 this is x ↦ (x/g)^7, with g the generator.
private def conjugate : Nat → Nat
  | 0 => 0
  | e+1 => ((e + 47) * 7) % 48 + 1

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem sym49 : symmetry graph49 = true := by decide +kernel
private theorem hop49 : acts graph49 (hop 49) Bool.not = true := by decide +kernel
private theorem conj49 : acts graph49 conjugate id = true := by decide +kernel
private theorem refl49 : acts graph49 flip49 id = true := by decide +kernel

theorem ramsey_K3_8 : LowerBound 49 3 8 :=
  finish graph49 flip49 conjugate Bool.not id 1 8 sym49 hop49 conj49 rfl rfl refl49 rfl
    (by decide +kernel) (by decide +kernel)

#print axioms ramsey_K3_8

theorem ramsey_K4_5 : LowerBound 49 4 5 :=
  finish graph49 flip49 conjugate Bool.not id 2 5 sym49 hop49 conj49 rfl rfl refl49 rfl
    (by decide +kernel) (by decide +kernel)

#print axioms ramsey_K4_5

-- Remove one vertex on the right of a hypothetical K_{4,6}.
theorem ramsey_K4_6 : LowerBound 49 4 6 := by
  obtain ⟨g,sym,no⟩ := ramsey_K4_5
  refine ⟨g,sym,?_⟩
  intro xs ys v w l m c h
  cases ys with
  | nil => exact Nat.noConfusion (m : 0 = 6)
  | cons y ys =>
    have tail : Valid 49 ys :=
      ⟨(List.pairwise_cons.mp w.1).2, fun _ hm => w.2 _ (.tail _ hm)⟩
    exact no xs ys v tail l (Nat.succ.inj m) c
      (fun a ha b hb => h a ha b (.tail _ hb))

#print axioms ramsey_K4_6

theorem ramsey_K4_7 : LowerBound 61 4 7 :=
  finish graph61 flip61 (step 61) id Bool.not 2 7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

#print axioms ramsey_K4_7

end Bicliques
'''
Path('deliverable/lean/Bicliques.lean').write_text(s)
