import json
c=json.load(open('q444_cert.json'))
def L(rows): return "[" + ",\n  ".join("["+", ".join(str(x) for x in r)+"]" for r in rows) + "]"
out=[]
out.append("def sumI : (n : Nat) → (Fin n → Int) → Int\n  | 0, _ => 0\n  | n+1, f => f 0 + sumI n (fun i => f i.succ)\n")
out.append("def uD : List (List Int) := "+L(c['U2']))
out.append("def vD : List (List Int) := "+L(c['V2']))
out.append("def wD : List (List Int) := "+L(c['W']))
out.append("""
def ent (D : List (List Int)) (t : Fin 48) (i j : Fin 4) : Int := (D.getD t.val []).getD (4 * i.val + j.val) 0
def mm (A B : Fin 4 → Fin 4 → Int) : Fin 4 → Fin 4 → Int := fun i k => sumI 4 (fun j => A i j * B j k)
def tr (A : Fin 4 → Fin 4 → Int) : Int := sumI 4 (fun i => A i i)
def aL : List Nat := %s
def bL : List Nat := %s
def eL : List (Nat × Nat × Bool) := %s
def word (i j : Fin 48) (bi : Bool) : Fin 4 → Fin 4 → Int :=
  mm (mm (mm (mm (mm (ent uD i) (ent vD i)) (ent wD (bif bi then i else j))) (ent uD j)) (ent vD j)) (ent wD (bif bi then j else i))
set_option maxRecDepth 100000
theorem tr_one : tr (word ⟨0, by decide⟩ ⟨11, by decide⟩ false) = 8 := by decide +kernel
theorem tr_all : eL.all (fun e => tr (word ⟨aL.getD e.1 0 %% 48, Nat.mod_lt _ (by decide)⟩ ⟨bL.getD e.2.1 0 %% 48, Nat.mod_lt _ (by decide)⟩ e.2.2) == 8) = true := by decide +kernel
theorem brent : ∀ i j k l h g : Fin 4, sumI 48 (fun t => ent uD t i j * ent vD t k l * ent wD t h g) = (if j = k ∧ l = h ∧ g = i then 4 else 0) := by decide +kernel
""" % (json.dumps(c['A']), json.dumps(c['B']), "["+", ".join(f"({a}, {b}, {'true' if bi else 'false'})" for a,b,ai,bi in c['edges'])+"]"))
open('../exp/Speed.lean','w').write("\n".join(out))
