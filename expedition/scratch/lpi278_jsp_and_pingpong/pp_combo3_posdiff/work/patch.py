import re
s=open('PosDiffBounds.lean').read()
def R(a,b,c=1):
    global s
    if s.count(a)<1: raise RuntimeError(a)
    s=s.replace(a,b)
R("(fun e => hn'.1 (e ▸ hx))","(by rintro rfl; exact hn'.1 hx)")
R("""  | 0, x, y => (max 0 ((x : Int) - (y : Int)) : Int)
  | k + 1, x, y =>""","""  | 0 => fun (x y : Int) => (max 0 (x - y) : Int)
  | k + 1 => fun x y =>""")
R("""  | 0, x, y => ((x : Int) - (y : Int) : Int)
  | k + 1, x, y =>""","""  | 0 => fun (x y : Int) => (x - y : Int)
  | k + 1 => fun x y =>""")
R("""  | 0, x, t => ((x : Int) + t : Int)
  | k + 1, x, t =>""","""  | 0 => fun (x t : Int) => (x + t : Int)
  | k + 1 => fun x t =>""")
R("""  | 0, N, x => 0 ≤ (x : Int) ∧ (x : Int) < N
  | k + 1, N, x =>""","""  | 0 => fun (N x : Int) => 0 ≤ x ∧ x < N
  | k + 1 => fun N x =>""")
R("  | 0, x, x', y, h1, h2 => by\n    simp only [pd] at h1 h2\n","  | 0, x, x', y, h1, h2 => by\n    change Int at x x' y\n")
R("(fun a ha b hb' h => by\n","(fun a ha b hb' h => by\n        change Int at a b\n")
for pat in ["| 0, a, b, s => by\n","| 0, N, a, b, s, t, ha, hb, h => by\n","| 0, a, b, s, t => by\n","| 0, a, b, s, h => by\n"]:
    R(pat,pat+"    change Int at a b\n")
R("| 0, N, M, a, s, ha, h0, h1 => by\n","| 0, N, M, a, s, ha, h0, h1 => by\n    change Int at a\n")
s=re.sub(r"\((a|b|x|y|x') : Int\)",r"\1",s)
R("(fun i => ((i : Int) - ((m - 1 : Nat) : Int) : Int))","(fun (i : Nat) => ((i : Int) - ((m - 1 : Nat) : Int) : Int))")
R("  | 0 => by simp [S, Nat.pow_two]\n","  | 0 => by\n    have : (S m 0).length = m := (List.length_map _).trans List.length_range\n    rw [this]\n    simp [Nat.pow_two]\n")
ln="(List.length_map _).trans ((length_pairs _ _).trans (by rw [length_pairs, List.length_range]))"
R(":= by\n      simp [S, length_pairs]",":=\n      "+ln)
R(":= by\n      simp [E, length_pairs]",":=\n      "+ln)
R("(E m 0).length = 2 * m - 1 := by simp [E]","(E m 0).length = 2 * m - 1 := (List.length_map _).trans List.length_range")
R("(D m 0).length = m := by simp [D]","(D m 0).length = m := (List.length_map _).trans List.length_range")
R("      simp [D, length_pairs]","""      refine List.length_append.trans (congr (congrArg HAdd.hAdd (length_pairs _ _)) ?_)
      refine List.length_append.trans (congr (congrArg HAdd.hAdd ?_) ?_) <;>
        exact (List.length_map _).trans ((length_pairs _ _).trans (by rw [List.length_range]))""")
R("""    rw [Nat.pow_succ (2 * m) (q + 1), Nat.pow_succ (3 * m) (q + 1), ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul ih (by omega)""","""    have h := Nat.mul_le_mul ih (show 2 * m ≤ 3 * m by omega)
    rw [Nat.pow_succ (2 * m) (q + 1), Nat.pow_succ (3 * m) (q + 1)]
    rwa [Nat.mul_assoc, Nat.mul_assoc 2] at h""")
i=s.index("      rw [Nat.mul_add, Nat.mul_one, Nat.mul_right_comm"); j=s.index("    omega\n",i)
s=s[:i]+"      rw [Nat.mul_add, Nat.mul_one]\n      congr 1\n      rw [Nat.mul_comm 2 q, Nat.mul_assoc]\n"+s[j:]
open('PosDiffBounds.lean','w').write(s)
