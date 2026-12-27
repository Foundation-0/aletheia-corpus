p='PackingGyroFab/Basic.lean'
s=open(p).read()
s=s.replace('''theorem root_pos [Nonsquare d]''','''theorem intCast_le {a b : Int} : (a : Quad d) ≤ b ↔ a ≤ b :=
  (ofRat_le (a := a) (b := b)).trans Rat.intCast_le_intCast

theorem intCast_lt {a b : Int} : (a : Quad d) < b ↔ a < b :=
  (ofRat_lt (a := a) (b := b)).trans Rat.intCast_lt_intCast

theorem intCast_inj {a b : Int} : (a : Quad d) = b ↔ a = b :=
  ⟨fun h => Rat.intCast_inj.mp (congrArg re h), fun h => by rw [h]⟩

theorem intCast_mul (a b : Int) : ((a * b : Int) : Quad d) = a * b := Lean.Grind.Ring.intCast_mul a b
theorem intCast_add (a b : Int) : ((a + b : Int) : Quad d) = a + b := Lean.Grind.Ring.intCast_add a b
theorem intCast_sub (a b : Int) : ((a - b : Int) : Quad d) = a - b := Lean.Grind.Ring.intCast_sub a b
theorem intCast_neg (a : Int) : ((-a : Int) : Quad d) = -a := Lean.Grind.Ring.intCast_neg a

theorem root_pos [Nonsquare d]''',1)
open(p,'w').write(s)
