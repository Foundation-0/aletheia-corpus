"""Emit the fourteen-row Lean module from the verified seed table (minimal width per residue mod 26)."""
import json
seeds={int(a):b for a,b in json.load(open('r3_k7_seeds.json')).items()}
start=[min(n for n in seeds if n%26==r) for r in range(26)]
rows=',\n'.join('    '+json.dumps(seeds[start[r]]).replace(',',', ') for r in range(26))
lean=f'''
namespace EvenRows.Fourteen
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000

def base (n : Nat) := 3*n/13 - (if n%26 = 5 ∨ n%26 = 9 ∨ n%26 = 13 then 1 else 0)
def extra (n : Nat) := if n%26 = 5 then 36 else if n%26 = 9 then 28 else if n%26 = 13 then 22
  else if n%26 = 17 then 14 else if n%26 = 21 then 8 else 0
def score (n t : Nat) := value 7 n (base n) (extra n) t

theorem law (n t : Nat) (x : Grid) (hn : x.length = n) :
    score n t ≤ copies 7 t x ∧
    (profile 7 n (base n) (extra n) x → copies 7 t x = score n t) := by
  apply universal _ _ _ _ _ _ _ _ hn
  · rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
    unfold base
    split <;> omega
  · rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
    unfold extra bump base
    repeat' first | omega | split

/-- First width of each residue class modulo 26 that carries a seed. -/
def start (r : Nat) : Nat := [{', '.join(map(str,start))}][r]!

/-- Seed colourings indexed by residue; the residue-0 seed is the uniform block. -/
def table : List (List Nat) := [
{rows}]

def seed (r : Nat) : Grid := table[r]!.map Nat.testBit

theorem starts : ∀ i : Fin 26, start i.val % 26 = i.val ∧
    profile 7 (start i.val) (base (start i.val)) (extra (start i.val)) (seed i.val) := by
  decide +kernel

theorem block : (seed 0).length = 26 ∧ (loads 7 (seed 0)).all (fun i => i == 6) := by
  decide +kernel

theorem start_le : ∀ i : Fin 26, start i.val ≤ i.val + 52 := by decide

def build (n : Nat) : Grid :=
  if h : n < start (n%26) + 26 then seed (n%26) else seed 0 ++ build (n-26)
termination_by n
decreasing_by omega

theorem good (n : Nat) (h : start (n%26) ≤ n) : profile 7 n (base n) (extra n) (build n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · rename_i hl
      have z := starts ⟨n%26, Nat.mod_lt _ (by decide)⟩
      have e : start (n%26) = n := by omega
      rw [← e]
      exact e ▸ z.2
    · rename_i hl
      have hm : (n-26)%26 = n%26 := by omega
      have z := extend (r := 26) (d := 6) (y := seed 0)
        (ih (n-26) (by omega) (by rw [hm]; omega)) block.1 block.2 (by decide)
      have a : base (26+(n-26)) = 6 + base (n-26) := by
        unfold base
        rw [Nat.add_mod_left]
        split <;> omega
      have b : extra (26+(n-26)) = extra (n-26) := by unfold extra; rw [Nat.add_mod_left]
      rwa [← a, ← b, Nat.add_sub_of_le (show 26 ≤ n by omega)] at z

/-- Exactness at fourteen rows for every width that is at least the first seed of its residue
    class; the very same colouring attains the minimum at every target size t+2. -/
theorem exactFourteen (n t : Nat) (h : start (n%26) ≤ n) :
    (build n).length = n ∧ copies 7 t (build n) = score n t ∧
    ∀ x : Grid, x.length = n → score n t ≤ copies 7 t x := by
  have p := good n h
  have l := p
  simp only [profile, Bool.and_eq_true, beq_iff_eq] at l
  exact ⟨l.1.1.1, (law n t _ l.1.1.1).2 p, fun x hx => (law n t x hx).1⟩

theorem start_ok (n : Nat) (h : 54 ≤ n) : start (n%26) ≤ n := by
  have := start_le ⟨n%26, Nat.mod_lt _ (by decide)⟩
  simp only at this
  omega

/-- Fourteen rows, every width n ≥ 54 and every target size t+2. -/
theorem exactFourteenLarge (n t : Nat) (h : 54 ≤ n) :
    (build n).length = n ∧ copies 7 t (build n) = score n t ∧
    ∀ x : Grid, x.length = n → score n t ≤ copies 7 t x :=
  exactFourteen n t (start_ok n h)

/-- Every rectangle minimizer is simultaneously optimal for every target size. -/
theorem optimal_iff (n : Nat) (h : start (n%26) ≤ n) (x : Grid) (hx : x.length = n) :
    (∀ y : Grid, y.length = n → copies 7 0 x ≤ copies 7 0 y) ↔
    (∀ t, ∀ y : Grid, y.length = n → copies 7 t x ≤ copies 7 t y) := by
  refine ⟨fun H => ?_, fun H => H 0⟩
  obtain ⟨l,e,_⟩ := exactFourteen n 0 h
  have p := H _ l
  rw [e] at p
  have r := Nat.le_antisymm p (law n 0 x hx).1
  have s := (starts ⟨n%26, Nat.mod_lt _ (by decide)⟩).1
  have w : 20 ≤ start (n%26) := by
    have := (show ∀ i : Fin 26, 20 ≤ start i.val by decide) ⟨n%26, Nat.mod_lt _ (by decide)⟩
    exact this
  have eq : profile 7 n (base n) (extra n) x := by
    refine (iffProfile _ _ _ _ ?_ ?_ ?_ x hx).1 r
    · unfold base
      split <;> omega
    · rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
      unfold base
      split <;> omega
    · rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
      unfold extra bump base
      repeat' first | omega | split
  intro t y hy
  rw [(law n t x hx).2 eq]
  exact (law n t y hy).1

end EvenRows.Fourteen
'''
open('r3_fourteen.lean.part','w').write(lean)
print(start)
