import math
path='Eim1Cert/BurstMatrix.lean'
s=open(path).read()
i=s.find("theorem char_5"); 
s=(s[:i] if i>=0 else s.replace("end Eim1.Burst\n",""))
for B in (5,6):
    s+=f"""theorem char_{B} (z : Int) : det {B} (charMat {B} z) = (({B} : Nat) - 1 : Int) ^ ({B-1} * {B-1}) * ev P{B} z :=
  char_of (B := {B}) (tabulate {B} (scaledM {B})) P{B} (by decide +kernel) z
"""
s+="""
/-! ### The largest root

`eh p r s` is `s^n p(r/s)`. For each `B` the polynomial is negative at `a/10^6`, positive at
`(a+1)/10^6`, and positive at every fraction beyond. The price itself lies between the same two
fractions. -/

/-- `s^deg p(r/s)`. -/
def eh : P → Int → Int → Int
  | [], _, _ => 0
  | [a], _, _ => a
  | a :: b :: p, r, s => a * s ^ (p.length + 1) + r * eh (b :: p) r s

/-- The value `λ_B` lies between `a/w` and `(a+1)/w`. -/
def ValueBetween (B : Nat) (a w : Int) : Prop :=
  (∀ p q : Int, 0 < q → q < p → a * (q ^ B * (p - q)) ≤ w * (q * G B p q)) ∧
  ∃ p q : Int, 0 < q ∧ q < p ∧ w * (q * G B p q) ≤ (a + 1) * (q ^ B * (p - q))

theorem value_of {B : Nat} {a w : Int} (u v : Int) (hv : 0 < v) (hu : v < u) (hw : 0 < w) (hH : H B u v ≤ 0)
    (h1 : a * v ^ B ≤ w * (v * G' B u v)) (h2 : w * (v * G B u v) ≤ (a + 1) * (v ^ B * (u - v))) : ValueBetween B a w := by
  refine ⟨fun p q hq hp => ?_, u, v, hv, hu, h2⟩
  have h := price_lower (B := B) (Int.lt_trans hv hu) hv hq hp hH
  have hX : 0 ≤ q ^ B * (p - q) := Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt hq)) (Int.le_of_lt (Int.sub_pos_of_lt hp))
  have k1 := Int.mul_le_mul_of_nonneg_right h1 hX
  have k2 := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hw)
  apply Int.le_of_mul_le_mul_left _ (show 0 < v ^ B from Int.pow_pos hv)
  generalize q ^ B * (p - q) = X at *; generalize q * G B p q = Y at *
  generalize v ^ B = V at *; generalize v * G' B u v = D at *
  rw [show V * (a * X) = a * V * X by ring_int [V, a, X], show V * (w * Y) = w * (V * Y) by ring_int [V, w, Y]]
  rw [show w * D * X = w * (D * X) from Int.mul_assoc _ _ _] at k1
  exact Int.le_trans k1 k2
"""
Ps={2:[1,-6,1],3:[-3,24,-56,4],4:[16,-160,540,-680,27],5:[-125,1500,-6600,12800,-10128,256],6:[1296,-18144,98280,-257040,328125,-178542,3125]}
us={2:2414213562373,3:1739907874377,4:1503272813430,5:1381799176697,6:1307714165864}
w=10**6
def shift(p,h):
    n=len(p)-1; out=[0]*(n+1)
    for i,c in enumerate(p):
        for k in range(i+1): out[k]+=c*math.comb(i,k)*h**(i-k)*w**(n-i)
    return out
for B,p in Ps.items():
    u=us[B];v=10**12;n=len(p)-1
    a=sum(i*u**(i-1)*v**(B-i) for i in range(1,B+1))*v*w//v**B
    c=shift(p,a+1)
    if not (all(x>0 for x in c) and shift(p,a)[0]<0): raise SystemExit((B,c))
    poly=" + ".join(f"{x} * ({' * '.join(['s']*(n-i)+['t']*i)})" for i,x in enumerate(c))
    s+=f"""
theorem value_{B} : ValueBetween {B} {a} (10 ^ 6) :=
  value_of {u} (10 ^ 12) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
/-- `P_{B}` is negative at `{a}/10^6` and positive from the next fraction on. -/
theorem largest_root_{B} : eh P{B} {a} (10 ^ 6) < 0 ∧
    ∀ t s : Int, 0 ≤ t → 0 < s → 0 < eh P{B} ({a+1} * s + t) (10 ^ 6 * s) := by
  refine ⟨by decide +kernel, fun t s ht hs => ?_⟩
  have e : eh P{B} ({a+1} * s + t) (10 ^ 6 * s) =
      {poly} := by
    simp only [eh, P{B}, List.length, Int.pow_succ, Int.pow_zero]; ring_int [t, s]
  rw [e]
  have hs' := Int.le_of_lt hs
  positive_terms
"""
s+="\nend Eim1.Burst\n"
s=s.replace("/-- `s^deg p(r/s)`. -/","""/-- Closes `0 < c0 * s^n + c1 * (s^(n-1) * t) + ...` with positive coefficients. -/
macro "positive_terms" : tactic => `(tactic| (
  repeat (refine Int.add_pos_of_pos_of_nonneg ?_ (Int.mul_nonneg (by decide) ?_); rotate_left
          · repeat (first | assumption | apply Int.mul_nonneg))
  refine Int.mul_pos (by decide) ?_
  repeat (first | assumption | apply Int.mul_pos)))

/-- `s^deg p(r/s)`. -/""")
open(path,'w').write(s)
