import DG
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace UniversalCertUnification

/-! ## 7. From accepted programs back to the seven domains

An accepted box is a statement about every concrete state inside it. Read register by register, that
statement is exactly the domain of the matching certificate, so the certified margin follows. -/

namespace IR
section Readout
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem inj_lit (n : Nat) : inj (K := K) (no_index (OfNat.ofNat n) : Rat) = OfNat.ofNat n := by
  rw [show (OfNat.ofNat n : Rat) = (n : Rat) from rfl, inj_natCast]; exact (Semiring.ofNat_eq_natCast n).symm

def plain : Inst → Bool
  | .input _ _ => false
  | _ => true
/-- Value of an instruction when its operands are read by `g`. -/
def value (g : Nat → K) : Inst → K
  | .const c => inj c
  | .input lo _ => inj lo
  | .neg a => -g a
  | .add a b => g a + g b
  | .sub a b => g a - g b
  | .mul a b => g a * g b
  | .div a b => g a / g b
/-- Registers after a program without inputs. -/
def out : List Inst → List K → List K
  | [], env => env
  | i :: is, env => out is (env ++ [value (cget env) i])
/-- One register of the result, computed from the reversed program without building the others. -/
def reg (xs : List K) : Nat → List Inst → Nat → K
  | n + 1, i :: is, r => bif Nat.beq r n then value (reg xs n is) i else reg xs n is r
  | _, _, r => cget xs r

theorem exec_iff_out : ∀ {is : List Inst} {env ys : List K}, is.all plain = true → (Exec is env ys ↔ ys = out is env)
  | [], _, _, _ => Iff.rfl
  | i :: is, env, ys, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have v : ∀ x, Val env i x ↔ x = value (cget env) i := by
      intro x; cases i <;> first | exact Iff.rfl | (simp [plain] at h)
    simp only [Exec, v, exists_eq_left, out]; exact exec_iff_out h.2

theorem out_snoc (i : Inst) : ∀ (is : List Inst) (env : List K),
    out (is ++ [i]) env = out is env ++ [value (cget (out is env)) i]
  | [], _ => rfl
  | j :: is, env => out_snoc i is (env ++ [value (cget env) j])
theorem out_length : ∀ (is : List Inst) (env : List K), (out is env).length = is.length + env.length
  | [], env => by simp [out]
  | i :: is, env => by simp only [out, out_length is, List.length_append, List.length_cons, List.length_nil]; omega
theorem out_reg (xs : List K) : ∀ ris : List Inst, cget (out ris.reverse xs) = reg xs (ris.length + xs.length) ris
  | [] => by funext r; cases xs.length <;> simp [out, reg]
  | i :: ris => by
    have ih := out_reg xs ris
    funext r
    rw [List.reverse_cons, out_snoc, cget_snoc, out_length, ih, List.length_reverse,
      show (i :: ris).length + xs.length = ris.length + xs.length + 1 by simp only [List.length_cons]; omega, reg]
    by_cases e : r = ris.length + xs.length
    · rw [ite_eq_left e, e, Nat.beq_refl]; rfl
    · have : Nat.beq r (ris.length + xs.length) = false := by
        cases b : Nat.beq r (ris.length + xs.length) with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true b) e
      rw [ite_eq_right e, this]; rfl

variable {C : Cert} {is ris : List Inst} {xs : List K}
/-- What an accepted straight program computes in every register that carries a claim. -/
theorem readout (h : check C = true) (hB : C.blocks[0]? = some ⟨is, [], false⟩) (s : is.all plain = true)
    (hr : is.reverse = ris) (hx : InBox C.pre xs) {q : Claim} (hq : q ∈ C.claims) (h0 : q.block = 0) :
    Within q.lo q.hi q.strict (reg xs (ris.length + xs.length) ris q.reg) := by
  have := (box_sound h hB (reach_sound h (.init hx))).claims _ ((exec_iff_out s).2 rfl) q hq h0
  subst hr
  rw [← out_reg, List.reverse_reverse]; exact this
theorem read_nonneg (h : check C = true) (hB : C.blocks[0]? = some ⟨is, [], false⟩) (s : is.all plain = true)
    (hr : is.reverse = ris) (hx : InBox C.pre xs) (r : Nat) (hq : ⟨0, r, some 0, none, false⟩ ∈ C.claims) :
    0 ≤ reg xs (ris.length + xs.length) ris r := by
  have := (readout h hB s hr hx hq rfl).1 0 rfl
  simpa [inj_zero] using this
theorem read_pos (h : check C = true) (hB : C.blocks[0]? = some ⟨is, [], false⟩) (s : is.all plain = true)
    (hr : is.reverse = ris) (hx : InBox C.pre xs) (r : Nat) (hq : ⟨0, r, some 0, none, true⟩ ∈ C.claims) :
    0 < reg xs (ris.length + xs.length) ris r := by
  have := (readout h hB s hr hx hq rfl).1 0 rfl
  simpa [inj_zero] using this
theorem read_zero (h : check C = true) (hB : C.blocks[0]? = some ⟨is, [], false⟩) (s : is.all plain = true)
    (hr : is.reverse = ris) (hx : InBox C.pre xs) (r : Nat) (hq : ⟨0, r, some 0, some 0, false⟩ ∈ C.claims) :
    reg xs (ris.length + xs.length) ris r = 0 := by
  have a := (readout h hB s hr hx hq rfl).1 0 rfl
  have b := (readout h hB s hr hx hq rfl).2 0 rfl
  simp only [inj_zero, Bool.false_eq_true, ite_false] at a b
  exact Std.le_antisymm b a

/-- Grid: every state of the box obeys the decrease rule, so storage falls. -/
theorem grid_certified {V rate Q loss leak n Vdot : K} (h : InBox gridBox.pre [V, rate, Q, loss, leak, n, Vdot]) :
    gridCert.dom ⟨V, rate, Q, loss, leak, n, Vdot⟩ := by
  have c := read_nonneg gridBox_accepted rfl rfl rfl h
  have c1 : 0 ≤ -Q - loss * n + leak * n - Vdot := c 13 (by simp [gridBox])
  have c2 : 0 ≤ Q - rate * V := c 14 (by simp [gridBox])
  have c3 : 0 ≤ loss - leak := c 15 (by simp [gridBox])
  have c4 : 0 ≤ n := c 5 (by simp [gridBox])
  refine ⟨?_, ?_, c4, ?_⟩ <;> simp only <;> grind
/-- Lattice: any relaxed modulus in the box passes the six loading tests. -/
theorem lattice_certified {v : Nat → K} {E : K} (h : InBox latticeBox.pre [v 0, v 1, v 2, v 3, v 4, v 5, E]) :
    latticeCert.dom ⟨6, v, dirA, dirB, E⟩ := by
  have c := read_nonneg latticeBox_accepted rfl rfl rfl h
  have c0 : 0 ≤ v 0 * inj 1 + v 1 * inj (1 / 9) + v 2 * inj (121 / 5625) + v 3 * inj (121 / 5625) +
    v 4 * inj (169 / 625) + v 5 * inj (169 / 625) - E := c 24 (by simp [latticeBox])
  have c1 : 0 ≤ v 0 * inj (1 / 9) + v 1 * inj 1 + v 2 * inj (169 / 625) + v 3 * inj (169 / 625) +
    v 4 * inj (121 / 5625) + v 5 * inj (121 / 5625) - E := c 42 (by simp [latticeBox])
  have c2 : 0 ≤ v 0 * inj (121 / 5625) + v 1 * inj (169 / 625) + v 2 * inj 1 + v 3 * inj (20449 / 390625) +
    v 4 * inj (2819041 / 3515625) + v 5 * inj (1 / 9) - E := c 60 (by simp [latticeBox])
  have c3 : 0 ≤ v 0 * inj (121 / 5625) + v 1 * inj (169 / 625) + v 2 * inj (20449 / 390625) + v 3 * inj 1 +
    v 4 * inj (1 / 9) + v 5 * inj (2819041 / 3515625) - E := c 78 (by simp [latticeBox])
  have c4 : 0 ≤ v 0 * inj (169 / 625) + v 1 * inj (121 / 5625) + v 2 * inj (2819041 / 3515625) + v 3 * inj (1 / 9) +
    v 4 * inj 1 + v 5 * inj (20449 / 390625) - E := c 96 (by simp [latticeBox])
  have c5 : 0 ≤ v 0 * inj (169 / 625) + v 1 * inj (121 / 5625) + v 2 * inj (1 / 9) + v 3 * inj (2819041 / 3515625) +
    v 4 * inj (20449 / 390625) + v 5 * inj 1 - E := c 114 (by simp [latticeBox])
  simp only [inj_div, inj_lit] at c0 c1 c2 c3 c4 c5
  refine ⟨dir_unit, ?_⟩
  apply forall_lt_six <;> simp only [trialEnergy, sum_six, dirA, dirB, trial] <;> grind

/-- Desalination, work: with hydraulic work and losses read off the balance, the ledger is lawful. -/
theorem ledger_certified {Wk X G p e : K} (h : InBox ledgerBox.pre [Wk, X, G, p, e]) :
    ledgerCert.dom ⟨Wk, p * Wk + e * X, X, G, p * Wk + e * X - X - G, p, e⟩ := by
  have c := read_nonneg ledgerBox_accepted rfl rfl rfl h
  have c1 : 0 ≤ Wk := c 0 (by simp [ledgerBox])
  have c2 : 0 ≤ X := c 1 (by simp [ledgerBox])
  have c3 : 0 ≤ inj 1 - p := c 11 (by simp [ledgerBox])
  have c4 : 0 ≤ inj 1 - e := c 13 (by simp [ledgerBox])
  have c5 : 0 ≤ p * Wk + e * X - X - G := c 9 (by simp [ledgerBox])
  rw [inj_one] at c3 c4
  refine ⟨?_, ?_, ?_, ?_, c1, c2, c5⟩ <;> simp only <;> grind

/-- Desalination, area: every state of the box is feasible, so the area floor binds. -/
theorem area_certified {P R A G X : K} (h : InBox areaBox.pre [P, R, A, G, X]) : areaCert.dom ⟨P, R, A, G, X⟩ := by
  have c1 : 0 < A := read_pos areaBox_accepted rfl rfl rfl h 2 (by simp [areaBox])
  have c2 : 0 < R := read_pos areaBox_accepted rfl rfl rfl h 1 (by simp [areaBox])
  have c3 : 0 ≤ P * X * A - (G * A + R * X * X) := read_nonneg areaBox_accepted rfl rfl rfl h 11 (by simp [areaBox])
  refine ⟨c2, c1, ?_⟩; simp only; grind

/-- Battery, force balance: one weighted depth and one skin node. -/
theorem plate_certified {m load c k lim S : K} (h : InBox plateBox.pre [m, load, c, k, lim, S]) :
    (plateCert 1 1).dom ⟨fun _ => m, fun _ => load, fun _ => c, fun _ _ => k, lim, S, c⟩ := by
  have r := read_nonneg plateBox_accepted rfl rfl rfl h
  have c1 : 0 ≤ m := r 0 (by simp [plateBox])
  have c2 : 0 ≤ c := r 2 (by simp [plateBox])
  have c3 : 0 ≤ lim - (load - k * c) := r 8 (by simp [plateBox])
  have c4 : 0 ≤ S - m * k := r 10 (by simp [plateBox])
  refine ⟨fun _ _ => c1, fun _ _ => c2, fun _ _ => ?_, ?_, fun _ _ => ?_⟩
  · simp only [kernelRoom, sum_one]; exact c4
  · simp only [sum_one]
  · simp only [crackRoom, sum_one]; exact c3

/-- Battery, long duty: the reserve of 3 holds on the whole box. -/
theorem long_pulse_certified {D r z : K} (h : InBox pulseLongBox.pre [D, r, z]) : longDutyCert.dom ⟨D, r, z⟩ := by
  have c := read_nonneg pulseLongBox_accepted rfl rfl rfl h
  have c1 : 0 ≤ inj 1 - r := c 21 (by simp [pulseLongBox])
  have c2 : 0 ≤ z := c 2 (by simp [pulseLongBox])
  have c3 : 0 ≤ inj 2 * D - inj 1 := c 25 (by simp [pulseLongBox])
  rw [inj_one] at c1 c3; rw [inj_ofNat2] at c3
  refine ⟨?_, ?_, c2⟩ <;> simp only <;> grind

/-- Battery, short duty: no certificate family is needed, the checker bounds the rule directly. -/
theorem short_pulse_certified {D r z : K} (h : InBox pulseShortBox.pre [D, r, z]) : pulseRule ⟨D, r, z⟩ < 3 := by
  have c : 0 < inj 3 - ((inj 1 + z) * (inj 1 + z) * (inj 1 + z) - inj 1) * ((inj 1 - r) * (inj 1 - inj 2 * D) / D) :=
    read_pos pulseShortBox_accepted rfl rfl rfl h 19 (by simp [pulseShortBox])
  simp only [inj_lit] at c
  simp only [pulseRule]; grind

/-- Catalysis: the second forward rate is `k² / a`, so the product tie holds by construction. -/
theorem volcano_certified {a c d k : K} (h : InBox volcanoBox.pre [a, c, d, k]) :
    volcanoCert.dom ⟨a, k * k / a, c, d, k⟩ := by
  have hk : 0 < k := Std.lt_of_lt_of_le (inj_pos (a := 3 / 2) (by decide)) (h.2.2.2.2.2.2.1 _ rfl)
  have c1 : 0 < a := read_pos volcanoBox_accepted rfl rfl rfl h 0 (by simp [volcanoBox])
  have c2 : 0 < k * k / a := read_pos volcanoBox_accepted rfl rfl rfl h 5 (by simp [volcanoBox])
  have r := read_nonneg volcanoBox_accepted rfl rfl rfl h
  have c3 : 0 ≤ c := r 1 (by simp [volcanoBox])
  have c4 : 0 ≤ d := r 2 (by simp [volcanoBox])
  have c5 : 0 ≤ k * k - c * d := r 8 (by simp [volcanoBox])
  refine ⟨c1, c2, c3, c4, hk, ?_, ?_⟩ <;> simp only <;> grind

/-- Divertor: every blend of the box satisfies the hull certificate. -/
theorem blend_certified {w A B A' B' ρ : K} (h : InBox blendBox.pre [w, A, B, A', B', ρ]) :
    blendCert.dom ⟨w, A, B, A', B', ρ⟩ := by
  have r := read_nonneg blendBox_accepted rfl rfl rfl h
  have c1 : 0 ≤ w := r 0 (by simp [blendBox])
  have c2 : 0 ≤ inj 1 - w := r 7 (by simp [blendBox])
  have c3 : 0 < A' := read_pos blendBox_accepted rfl rfl rfl h 3 (by simp [blendBox])
  have c4 : 0 < B' := read_pos blendBox_accepted rfl rfl rfl h 4 (by simp [blendBox])
  have c5 : 0 ≤ ρ * A' - A := r 12 (by simp [blendBox])
  have c6 : 0 ≤ ρ * B' - B := r 14 (by simp [blendBox])
  rw [inj_one] at c2
  refine ⟨c1, ?_, c3, c4, ?_, ?_⟩ <;> simp only <;> grind

/-- Divertor fold: the requirement at the target stays below its X-point value, and so does every height
of the box above the X-point. -/
theorem fold_certified {y : K} (h : InBox foldBox.pre [y]) :
    legRequirement7 (0 : K) < 1 ∧ upperRequirement7 y < 1 := by
  have c1 : 0 < inj (K := K) 1 - inj (1 / 58564) := read_pos foldBox_accepted rfl rfl rfl h 6 (by simp [foldBox])
  have c2 : 0 < inj 1 - (inj 1 - y) * (inj 1 - y) * ((inj 1 - y) * (inj 1 - y)) * ((inj 1 - y) * (inj 1 - y)) :=
    read_pos foldBox_accepted rfl rfl rfl h 10 (by simp [foldBox])
  simp only [inj_div, inj_lit] at c1 c2
  constructor
  · simp only [legRequirement7]; grind
  · simp only [upperRequirement7]; grind

/-- Friction and heat exchange between momentum and entropy: signs and two null equations make it lawful. -/
def frictionState (q p a b d : K) : MetriState K :=
  ⟨oscJ, fun | 1, 1 => a | 1, 2 => b | 2, 1 => b | 2, 2 => d | _, _ => 0, vec3 q p 1, vec3 0 0 1⟩
theorem friction_lawful {q p a b d : K} (ha : 0 ≤ a) (n1 : a * p + b = 0) (n2 : b * p + d = 0) :
    (frictionState q p a b d).Lawful 3 := by
  refine ⟨?_, ?_, fun x => ?_, ?_, ?_⟩
  · apply forall_lt_three₂ <;> simp only [frictionState, oscJ] <;> grind
  · apply forall_lt_three₂ <;> simp only [frictionState]
  · have e : dot 3 x (app 3 (frictionState q p a b d).M x) = a * ((x 1 - p * x 2) * (x 1 - p * x 2)) := by
      simp only [dot, app, sum_three, frictionState]; grind
    rw [e]; exact mul_nonneg ha (sq_nonneg _)
  · apply forall_lt_three <;> simp only [app, sum_three, frictionState, oscJ, vec3] <;> grind
  · apply forall_lt_three <;> simp only [app, sum_three, frictionState, vec3] <;> grind
/-- Generic systems: the accepted witness is a lawful state, hence produces entropy and keeps energy. -/
theorem friction_certified :
    (genericCert (K := K) 3).dom (frictionState (inj 1) (inj 2) (inj (1 / 3)) (inj (-2 / 3)) (inj (4 / 3))) := by
  have h : InBox frictionWitness.pre [inj (K := K) 1, inj 2, inj (1 / 3), inj (-2 / 3), inj (4 / 3)] :=
    inBox_point [1, 2, 1 / 3, -2 / 3, 4 / 3]
  have z := read_zero frictionWitness_accepted rfl rfl rfl h
  exact friction_lawful (read_nonneg frictionWitness_accepted rfl rfl rfl h 2 (by simp [frictionWitness, witness]))
    (z 11 (by simp [frictionWitness, witness])) (z 13 (by simp [frictionWitness, witness]))

/-! ### Loops: bounds for all time -/

/-- Grid tube: whatever extra damping each step picks, the storage never leaves the tube. -/
theorem tube_forever {V : K} (r : Reach gridTube 0 [V]) : 0 ≤ V ∧ V ≤ inj (291 / 5000) := by
  obtain ⟨box, ks, e, b⟩ := reach_sound gridTube_accepted r
  simp only [gridTube, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have := b.1 0 rfl
  rw [inj_zero] at this
  exact ⟨this, b.2.1 _ rfl⟩
/-- Entropy clock: whatever friction and momentum each step picks, the entropy never drops below its start. -/
theorem clock_forever {S : K} (r : Reach entropyClock 0 [S]) : 0 ≤ S := by
  obtain ⟨box, ks, e, b⟩ := reach_sound entropyClock_accepted r
  simp only [entropyClock, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have := b.1 0 rfl
  rwa [inj_zero] at this
/-- Battery guard: every current that reaches the working block respects the force budget. -/
theorem guard_forever {j : K} (r : Reach derateGuard 1 [j]) :
    0 ≤ inj (5182891519 / 625000000) - inj (223217 / 40250) * (j - inj (8193 / 100)) := by
  have g := box_sound derateGuard_accepted (B := ⟨_, _, _⟩) rfl (reach_sound derateGuard_accepted r)
  have c := (g.claims _ ((exec_iff_out rfl).2 rfl) ⟨1, 6, some 0, none, false⟩ (by simp [derateGuard]) rfl).1 0 rfl
  simp only [inj_zero, Bool.false_eq_true, ite_false] at c
  have q := congrFun (out_reg [j] [.sub 5 4, .const (5182891519 / 625000000), .mul 3 2, .const (223217 / 40250),
    .sub 0 1, .const (8193 / 100)]) 6
  exact Std.le_trans c (Std.le_of_eq q)

/-- A point witness with a reported fault has a division by zero or a claim that is false there. -/
theorem fault_has_culprit {is : List Inst} {pt : List Rat} {qs : List Claim} (f : ∀ i, i ∈ is → Fixed i)
    (hq : ∀ q, q ∈ qs → q.block = 0) (h : faults (witness is pt qs) ≠ []) :
    ¬Defined is (pt.map (inj (K := K))) ∨
      ∃ ys, Exec is (pt.map (inj (K := K))) ys ∧ ∃ q, q ∈ qs ∧ ¬q.Holds ys :=
  (witness_rejected_iff f hq).1 (Bool.eq_false_iff.2 fun k => h ((faults_nil_iff _).2 k))

/-! ### An interpreted program as a certificate -/

/-- The divertor program itself, read as a `UniversalCert` on its register files. -/
def blendInterpreted : UniversalCert K (List K) :=
  toUniversal blendBox_accepted (i := 0) rfl ⟨19, 10, [0, 7], [12, 14]⟩ (by
    simp [Layout.claims, blendBox]) rfl 0 (by
    intro xs ys hx hy
    obtain ⟨box, ks, e, b⟩ := hx
    simp only [blendBox, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    match xs, b with
    | [w, A, B, A', B', ρ], b =>
      have d := blend_certified b
      have s : 0 < w * A' + (1 - w) * B' := blendCert.scale_pos _ d
      have o := fun r => congrFun (out_reg [w, A, B, A', B', ρ] [.sub 5 18, .div 17 10, .add 15 16, .mul 7 2, .mul 0 1,
        .sub 13 2, .mul 5 4, .sub 11 1, .mul 5 3, .add 8 9, .mul 7 4, .mul 0 3, .sub 6 0, .const 1]) r
      rw [(exec_iff_out rfl).1 hy]
      show cget _ 10 * (cget _ 19 - 0) = sum 2 _
      rw [sum_two]
      show cget _ 10 * (cget _ 19 - 0) = cget _ 0 * cget _ 12 + cget _ 7 * cget _ 14
      have o10 : cget _ 10 = w * A' + (inj 1 - w) * B' := o 10
      have o19 : cget _ 19 = ρ - (w * A + (inj 1 - w) * B) / (w * A' + (inj 1 - w) * B') := o 19
      have o0 : cget _ 0 = w := o 0
      have o7 : cget _ 7 = inj 1 - w := o 7
      have o12 : cget _ 12 = ρ * A' - A := o 12
      have o14 : cget _ 14 = ρ * B' - B := o 14
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at o10 o19 o0 o7 o12 o14
      rw [o10, o19, o0, o7, o12, o14, inj_one]; grind)
end Readout
end IR
end UniversalCertUnification
