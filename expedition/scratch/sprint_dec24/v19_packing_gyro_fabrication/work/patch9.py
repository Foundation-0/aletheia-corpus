p='PackingGyroFab/Golden.lean'
s=open(p).read()
s=s.replace("(fib n : Quad 5) * golden - fib (n + 1)","err golden (fib (n + 1)) (fib n)")
s=s.replace("(q : Quad 5) * golden - p)","err golden p q)").replace("((q : Quad d) * θ - p)","(err θ p q)")
s=s.replace("(err golden p q))","(err golden p q)").replace("abs (err θ p q))","abs (err θ p q)")
s=s.replace("Quad.abs (err golden (fib (n + 1)) (fib n))","Quad.abs (err golden (fib (n + 1)) (fib n))")
s=s.replace("(q : Quad 5) * q * (1 -","(q : Quad 5) * (q : Quad 5) * (1 -")
s=s.replace("def miss {d : Nat} (θ : Quad d) (p q : Int) : Quad d := q * ","def miss {d : Nat} (θ : Quad d) (p q : Int) : Quad d := (q : Quad d) * ")
s=s.replace("/-- `|F(n) φ - F(n+1)| = φ^(-n)`",'''/-- The error `q θ - p`. -/
def err {d : Nat} (θ : Quad d) (p q : Int) : Quad d := (q : Quad d) * θ - (p : Quad d)

/-- `|F(n) φ - F(n+1)| = φ^(-n)`''')
s=s.replace("rw [← this]; simp only [ZPhi.val,","rw [← this]; simp only [err, ZPhi.val,")
s=s.replace("= (q * golden - p) * (q * golden - p - q * Quad.root) := by","= err golden p q * (err golden p q - (q : Quad 5) * Quad.root) := by")
s=s.replace("    simp only [ZPhi.norm, Quad.intCast_add,","    simp only [err, ZPhi.norm, Quad.intCast_add,")
s=s.replace("(x := q * golden - p)","(x := err golden p q)")
s=s.replace("(1 : Quad 5) ≤ q :=","(1 : Quad 5) ≤ (q : Quad 5) :=")
open(p,'w').write(s)
