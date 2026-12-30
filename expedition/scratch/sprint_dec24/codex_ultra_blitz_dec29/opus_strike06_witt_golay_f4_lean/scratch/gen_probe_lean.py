import importlib.util
P="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u5_sphere_packing/verify_cloud_u5.py"
spec=importlib.util.spec_from_file_location("u5",P); u5=importlib.util.module_from_spec(spec); spec.loader.exec_module(u5)
B=u5.blocks()
d,n=23,102
X,c=u5.build(d,n,B)
def lit(v): return str(v) if v>=0 else f"({v})"
rows=",\n  ".join("["+", ".join(lit(t) for t in x)+"]" for x in X)
ceil=u5.ceiling(c)
src=f"""set_option maxRecDepth 100000
def X102 : List (List Int) := [
  {rows}]

def isqrtLoop : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel+1, n, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtLoop fuel n y else x
def isqrt (n : Nat) : Nat := if n = 0 then 0 else isqrtLoop 400 n (2 ^ (Nat.log2 n / 2 + 1))

def dotI : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotI as bs
  | _, _ => 0

def Q : Nat := 10^24
def lift23 (x : List Int) : List Int × Nat :=
  let s22 : Int := isqrt (22 * Q * Q)
  let s5 : Int := isqrt (5 * Q * Q)
  let t : Int := x.getLastD 0
  let v := (x.drop 1).dropLast
  let y0 : Int := x.headD 0 * s22
  let w : List Int := v.map (fun i => i * s5 + 11 * (Q:Int) * t)
  let yy := y0 * y0 + dotI w w
  let r : Int := (isqrt yy.toNat : Int) + y0.natAbs
  let b := dotI w w
  let sg : Int := if y0 ≥ 0 then 1 else -1
  (sg * (r*r - b) :: w.map (fun i => 2 * r * i), (r*r + b).toNat)

def pairOK (C : Nat) (p q : List Int × Nat) : Bool :=
  decide (dotI p.1 q.1 * (10^12 : Int) ≤ (C : Int) * (p.2 : Int) * (q.2 : Int))
def allPairs (C : Nat) : List (List Int × Nat) → Bool
  | [] => true
  | p :: ps => ps.all (pairOK C p) && allPairs C ps
def normOK (p : List Int × Nat) : Bool := decide (dotI p.1 p.1 = (p.2 : Int) * (p.2 : Int)) && decide (p.1.length = 23)

def L102 : List (List Int × Nat) := X102.map lift23
theorem probe_norms : (L102.all normOK && L102.length == 102) = true := by decide +kernel
theorem probe_pairs : allPairs {ceil} L102 = true := by decide +kernel
"""
open("Probe102.lean","w").write(src)
print("ceil",ceil, "bytes",len(src))
