import sys
R=sys.argv[1]
s=open(R+'/deliverable/lean/Eim1Cert/Windows.lean').read()
def r(a,b,c=1):
    global s
    if s.count(a)<1 or (c and s.count(a)!=c): raise SystemExit(('count',s.count(a),a))
    s=s.replace(a,b)
r("""/-! ### The dip without clumping

Now the cost is `1/(C m) + 1 - r^m` with `r = a/d < 1`. -/

/-- `C (1-r) m (m+1) r^m`, times `d^(m+1)`. -/""","""/-! ### The single dip

When whole lines are never empty the two-level code costs `c/m + 1 - s r^(m-1)` a place. Up to a
factor and a constant that is `(e/C)/m - r^m`, where `r = a/d < 1` and `e/C = c r/s` may be any
positive fraction. -/

/-- `C (1-r) m (m+1) r^m`, times `d^(m+1)`. -/""")
r("/-- One place more costs more exactly when `C (1-r) m (m+1) r^m > 1`. -/","/-- One place more costs more exactly when `C (1-r) m (m+1) r^m > e`. -/")
r("theorem rises_iff (C a d m : Nat)","theorem rises_iff (C e a d m : Nat)")
r("(((m + 1) * d ^ (m + 1) + (m","(((m + 1) * (e * d ^ (m + 1)) + (m")
r("((m * d ^ (m + 1) + (m","((m * (e * d ^ (m + 1)) + (m")
r("Int) ↔ d ^ (m + 1) < pull C a d m := by","Int) ↔ e * d ^ (m + 1) < pull C a d m := by")
r("generalize d ^ (m + 1) = z at *","generalize e * d ^ (m + 1) = z at *",2)
r("def Rises (C a d m : Nat) : Prop := d ^ (m + 1) < pull C a d m","def Rises (C e a d m : Nat) : Prop := e * d ^ (m + 1) < pull C a d m")
r("{C a d : Nat}","{C e a d : Nat}",2)
r("Rises C a d","Rises C e a d",0)
r("    rw [← Nat.pow_succ] at this\n","    rw [Nat.mul_assoc, ← Nat.pow_succ] at this\n",2)
r("theorem single_dip {C a d i j k","theorem single_dip {C e a d i j k")
r("Nat.lt_or_ge (d ^ (j + 1)) (pull","Nat.lt_or_ge (e * d ^ (j + 1)) (pull")
r("obtain ⟨x, e⟩ := Nat.exists_eq_add_of_le hjk\n      subst e","obtain ⟨x, q⟩ := Nat.exists_eq_add_of_le hjk\n      subst q")
r("obtain ⟨x, e⟩ := Nat.exists_eq_add_of_le hij\n    subst e;","obtain ⟨x, q⟩ := Nat.exists_eq_add_of_le hij\n    subst q;")
r("      have e : d * (i + (k + 1)) = a * (i + (k + 1) + 2) := Nat.le_antisymm t this\n","")
r("have e : d * (i + (k + 1)) = a * (i + (k + 1) + 2) := e\n      lin_int [] [a, d, i, k] [q, e, had]","have w : d * (i + (k + 1)) = a * (i + (k + 1) + 2) := Nat.le_antisymm t this\n      lin_int [] [a, d, i, k] [q, w, had]")
open(R+'/work/tmp/Windows.lean','w').write(s)
v=open(R+'/deliverable/verify/verify_eim1.py').read()
o="""    for C in range(1, 9):
        for d in range(2, 14):
            for a in range(1, d):
                r = F(a, d)
                cost = [F(1, m) + C * (1 - r ** m) for m in range(1, 40)]
                up = [i for i in range(len(cost) - 1) if cost[i + 1] > cost[i]]
                need(not up or up == list(range(up[0], up[-1] + 1)), "two dips", C, r)
                n += 1
"""
if v.count(o)!=1: raise SystemExit('py')
v=v.replace(o,"""    for lines in (1, 2, 5, 20):
        for p in (F(1, 40), F(1, 12), F(1, 5), F(2, 5)):
            for b in (F(0), F(1, 3), F(3, 4), F(9, 10)):
                # the two-level code when whole lines are never empty
                cost = [(1 + F(1, lines)) / m + 1 - (1 - p) * (1 - p * (1 - b)) ** (m - 1) for m in range(1, 60)]
                up = [i for i in range(len(cost) - 1) if cost[i + 1] > cost[i]]
                need(not up or up == list(range(up[0], up[-1] + 1)), "two dips", lines, p, b)
                n += 1
""")
open(R+'/deliverable/verify/verify_eim1.py','w').write(v)
