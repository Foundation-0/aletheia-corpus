from pathlib import Path
f=Path('deliverable/lean/CyclicChecks.lean')
s=f.read_text()
s=s.replace('end Search', '''-- A table of tails is complete when every short support with
-- the requested syndrome occurs in its bucket.
theorem tailCut (c l : α → Nat) (live : α → Prop) (s z u b : Nat)
    (bucket : List (List α))
    (cover : ∀ xs, xs.Nodup → xs.length ≤ b → total c xs = s → xs ∈ bucket)
    (agree : ∀ xs ∈ bucket, (∀ q ∈ xs, live q) → total l xs = z) :
    Closed c l live s z u b := by
  intro xs hn hl hb he hz _
  exact hz (agree xs (cover xs hn hb he) hl)

-- When a linear combination of check bits is one on every column,
-- the parity of a word is the same combination of its syndrome bits.
theorem parityCut (c : α → Nat) (isOdd : Nat → Bool)
    (zero : isOdd 0 = false)
    (toggle : ∀ q x, isOdd (c q ^^^ x) = !isOdd x)
    (xs : List α) (cycle : total c xs = 0) : xs.length % 2 = 0 := by
  have h : ∀ ys : List α, isOdd (total c ys) = true ↔ ys.length % 2 = 1 := by
    intro ys
    induction ys with
    | nil => simp [total,zero]
    | cons q ys ih =>
      rw [total, toggle, List.length_cons]
      cases e : isOdd (total c ys) <;> simp [e] at ih ⊢ <;> omega
  have hh := h xs
  rw [cycle, zero] at hh
  simp at hh
  omega
#print axioms tailCut
#print axioms parityCut
end Search''')
s=s.replace('∀ xs, xs.Nodup → xs.length ≤ b', '∀ xs : List α, xs.Nodup → xs.length ≤ b')
f.write_text(s)
g=Path('deliverable/src/emit.py')
s=g.read_text().replace('import json','import json\nimport csv').replace('    goals = {','''    target={8:100,7:65,6:40,5:16}[w]
    sign=">" if k*d*d>target*n else "≤"
    with open("results/comparison.csv") as src:
        row=next(r for r in csv.DictReader(src) if (n,k,d)==tuple(int(r[t]) for t in "nkd"))
    prior, peers=map(int,(row["prior_sums"], row["other_sums"]))
    goals = {
        "threshold": f"{k} * {d}^2 {sign} {target} * {n}",
        "capacity": f"{k} > {peers} ∧ {peers} ≥ {prior} ∧ {k} * {d}^2 > {peers} * {d}^2",
        "budget": f"{n} ≤ 1000 ∧ {w} ≤ 8 ∧ {d} ≤ 40",''')
g.write_text(s)
