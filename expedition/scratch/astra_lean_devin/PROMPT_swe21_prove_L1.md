You are `swe-2-1-xhigh` executing a **Clean-Room Pure-`Init` Lean `4.36.0`** formal proof sprint on **`ProbFormerShift.lean`** inside the current working directory (`studies/astra_lean_sprint_dec05`).

## Exclusive File Ownership
- You MUST create/edit ONLY `ProbFormerShift.lean`.
- Do NOT touch `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `check_sprint_strict.py`, or any other `.lean` file.
- Do NOT run `lake build` (sibling workers may run concurrently); test your file ONLY via single-file `OMP_NUM_THREADS=1 lean ProbFormerShift.lean` and temporary `#print axioms` checks in `/tmp` (delete any `/tmp` file when done).

## Hard Purity & Anti-Vacuity Constraints
1. **ZERO `import` statements** and **ZERO `prelude`** in `ProbFormerShift.lean`.
2. **ZERO forbidden words anywhere in non-comment code:** `import`, `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `noncomputable`, `extern`, `implemented_by`, `csimp`, `native_decide`, `bv_decide`, `decide`, `omega`, `simp`, `grind`, `Float`, `run_cmd`, `run_meta`, `initialize`, `builtin_initialize`, `skipKernelTC`, `byAsSorry`, `proofAsSorry`, `terminalTacticsAsSorry`, `set_option`.
3. **ZERO anonymous `section` / `end`** — wrap everything cleanly inside `namespace ProbFormerShift ... end ProbFormerShift`.
4. **LITERAL `[]` EMPTY AXIOMS ON EVERY SINGLE THEOREM** (including every helper theorem!):
   - Every theorem must print `'<Name>' does not depend on any axioms` under `#print axioms`.
   - Avoid `propext`, `Quot.sound`, `Classical.choice`, `simp`, `omega`, `decide`, `funext`, and avoid `Init` `Int.*` arithmetic lemmas (they pull in `[propext]`!). Use pure `Nat` lemmas (`Nat.add_comm`, `Nat.add_assoc`, `Nat.mul_comm`, `Nat.mul_add`, `Nat.le_trans`, etc. — verify each helper has `[]` axioms!).
5. **ZERO warnings** from `lean ProbFormerShift.lean` (no unused variables, no linter warnings).
6. **AST SIGNATURE LOCK (`daVinci-Prover`):** You MUST include ALL of the exact definitions and ALL 25 exact theorem signatures below VERBATIM (exact names, parameter types, and statements — NEVER weaken, simplify, or alter any of the 25 locked signatures!). Note: do NOT leave `#print axioms` inside `ProbFormerShift.lean` (those go in `VerifyAxioms.lean` later).

## Locked Definitions & 25 Locked Theorem Signatures (MUST MATCH VERBATIM)

```lean
namespace ProbFormerShift

structure ZPair where
  p : Nat
  m : Nat

def ZEq (x y : ZPair) : Prop := x.p + y.m = y.p + x.m

def zdiff : Nat → Nat → Int
  | 0, 0         => .ofNat 0
  | 0, m+1       => .negSucc m
  | p+1, 0       => .ofNat (p+1)
  | p+1, m+1     => zdiff p m

def ZPair.toInt (x : ZPair) : Int := zdiff x.p x.m

def ZPair.ofInt : Int → ZPair
  | .ofNat p   => ⟨p, 0⟩
  | .negSucc m => ⟨0, m+1⟩

def zadd (x y : ZPair) : ZPair := ⟨x.p + y.p, x.m + y.m⟩
def zneg (x : ZPair) : ZPair := ⟨x.m, x.p⟩
def zscale (x : ZPair) (k : Nat) : ZPair := ⟨x.p*k, x.m*k⟩
def zmul (x y : ZPair) : ZPair :=
  ⟨x.p*y.p + x.m*y.m, x.p*y.m + x.m*y.p⟩

structure RatQ where
  num : ZPair
  dp  : Nat

def RatQ.den (x : RatQ) : Nat := x.dp.succ
def prodDP (x y : RatQ) : Nat := x.dp * y.den + y.dp

def cross (x y : RatQ) : Nat := x.num.p * y.den + y.num.m * x.den
def RatEq (x y : RatQ) : Prop := cross x y = cross y x
local infix:50 " ≐ " => RatEq

instance : LE RatQ := ⟨fun x y => cross x y ≤ cross y x⟩
instance : LT RatQ := ⟨fun x y => cross x y < cross y x⟩
instance (k : Nat) : OfNat RatQ k := ⟨⟨⟨k, 0⟩, 0⟩⟩
instance : Add RatQ where
  add x y := ⟨zadd (zscale x.num y.den) (zscale y.num x.den), prodDP x y⟩
instance : Neg RatQ where
  neg x := ⟨zneg x.num, x.dp⟩
instance : Sub RatQ where
  sub x y := x + (-y)
instance : Mul RatQ where
  mul x y := ⟨zmul x.num y.num, prodDP x y⟩

def inv (x : RatQ) : RatQ :=
  match x.num.toInt with
  | .ofNat 0     => 0
  | .ofNat (k+1) => ⟨⟨x.den, 0⟩, k⟩
  | .negSucc k   => ⟨⟨0, x.den⟩, k⟩

def sq (x : RatQ) : RatQ := x*x
abbrev V (n : Nat) := Fin n → RatQ
abbrev K (n d : Nat) := Fin n → Fin d → RatQ

def finSum : (n : Nat) → V n → RatQ
  | 0,   _ => 0
  | n+1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ)

variable {n d : Nat}

def total (f : V n) : RatQ := finSum n f
def C (x : RatQ) : V n := fun _ => x
def omitSum (j : Fin n) (f : V n) : RatQ :=
  total (fun k => if k.val = j.val then 0 else f k)

def Pos (f : V n) : Prop := ∀ j, 0 < f j
def NN (f : V n) : Prop := ∀ j, 0 ≤ f j
def UnitMass (a : V n) : Prop := total a ≐ 1
def Constant (v : V n) : Prop := ∀ i j, v i ≐ v j

def scale (s : RatQ) (e : V n) : V n := fun j => s * e j
def shift (c : RatQ) (v : V n) : V n := fun j => v j + c
def keyShift (b : V d) (k : K n d) : K n d := fun j r => k j r + b r

def softmax (e : V n) : V n := fun j => e j * inv (total e)
def unnormMoment (e v : V n) : RatQ :=
  total (fun j => sq (e j) * sq (v j))

def mu (a v : V n) : RatQ := total (fun j => a j * v j)
def noise (a u : V n) : RatQ := total (fun j => sq (a j) * u j)

def uA (a uS : V n) : V n := fun j =>
  sq (a j) * (noise a uS + (1 - 2*a j) * uS j)

def eq33Var (a uS v uV : V n) : RatQ :=
  noise a uV + total (fun j => uA a uS j * sq (v j))

def repairedVar (a uS v uV : V n) : RatQ :=
  noise a uV + total (fun j => sq (a j) * uS j * sq (v j - mu a v))

def covA (a uS : V n) (j m : Fin n) : RatQ :=
  if j.val = m.val then uA a uS j
  else a j * a m * (noise a uS - a j * uS j - a m * uS m)

def varQ (a : V n) (uQ : V d) (k : K n d) (v : V n) : RatQ :=
  total (fun r => uQ r *
    sq (total (fun j => a j * (v j - mu a v) * k j r)))

def half : RatQ := ⟨⟨1, 0⟩, 1⟩
def a2 : V 2 := C half
def ones1 : V 1 := C 1
def pair2 (x y : RatQ) : V 2 := fun j => if j.val = 0 then x else y
```

### All 25 Locked Target Theorems (must appear verbatim inside `namespace ProbFormerShift` — note: make explicit `{n d : Nat}` or `variable {n d : Nat}` clean so signatures are unambiguous):
1. `theorem int_roundtrip (z : Int) : (ZPair.ofInt z).toInt = z`
2. `theorem pair_roundtrip (x : ZPair) : ZEq (ZPair.ofInt x.toInt) x`
3. `theorem pair_exact (x y : ZPair) : ZEq x y ↔ x.toInt = y.toInt`
4. `theorem unnorm_scale (s : RatQ) (e v : V n) : unnormMoment (scale s e) v ≐ sq s * unnormMoment e v`
5. `theorem unnorm_double_counterexample : (unnormMoment ones1 ones1 ≐ 1) ∧ (unnormMoment (scale 2 ones1) ones1 ≐ 4) ∧ ¬ (unnormMoment (scale 2 ones1) ones1 ≐ unnormMoment ones1 ones1)`
6. `theorem softmax_scale (e : V (n+1)) (s : RatQ) (he : Pos e) (hs : 0 < s) (j : Fin (n+1)) : softmax (scale s e) j ≐ softmax e j`
7. `theorem softmax_partition (e : V (n+1)) (he : Pos e) : total (softmax e) ≐ 1`
8. `theorem uA_mass_identity (a uS : V n) : total (uA a uS) ≐ total (fun j => sq (a j) * (sq (1 - a j) + omitSum j (fun k => sq (a k))) * uS j)`
9. `theorem uA_mass_nonneg (a uS : V n) (hu : NN uS) : 0 ≤ total (uA a uS)`
10. `theorem uA_mass_pos (a uS : V n) (hu : NN uS) (hw : ∃ j, 0 < a j ∧ a j < 1 ∧ 0 < uS j) : 0 < total (uA a uS)`
11. `theorem eq33_shift (a uS v uV : V n) (c : RatQ) : eq33Var a uS (shift c v) uV ≐ eq33Var a uS v uV + 2*c*total (fun j => uA a uS j * v j) + sq c * total (uA a uS)`
12. `theorem eq33_second_diff (a uS v uV : V n) (c : RatQ) : eq33Var a uS (shift c v) uV + eq33Var a uS (shift (-c) v) uV - 2 * eq33Var a uS v uV ≐ 2 * sq c * total (uA a uS)`
13. `theorem eq33_obstruction (a uS v uV : V n) (c : RatQ) (hc : ¬ (c ≐ 0)) (hm : 0 < total (uA a uS)) : 0 < eq33Var a uS (shift c v) uV + eq33Var a uS (shift (-c) v) uV - 2 * eq33Var a uS v uV ∧ ¬ ((eq33Var a uS (shift c v) uV ≐ eq33Var a uS v uV) ∧ (eq33Var a uS (shift (-c) v) uV ≐ eq33Var a uS v uV))`
14. `theorem constant_ten_counterexample : (eq33Var a2 (C 1) (C 10) (C 0) ≐ 25) ∧ 0 < eq33Var a2 (C 1) (C 10) (C 0) ∧ (repairedVar a2 (C 1) (C 10) (C 0) ≐ 0)`
15. `theorem nonconstant_ratio_counterexample : let v := pair2 0 2; let t := shift 2 v; let E := fun x : V 2 => eq33Var a2 (C 1) x (C 0); let R := fun x : V 2 => repairedVar a2 (C 1) x (C 0); ¬ Constant v ∧ (R v ≐ half) ∧ (R t ≐ half) ∧ (E v * inv (R v) ≐ 1) ∧ (E t * inv (R t) ≐ 5)`
16. `theorem covariance_recovery (a uS v : V n) : repairedVar a uS v (C 0) ≐ eq33Var a uS v (C 0) + total (fun j => omitSum j (fun m => covA a uS j m * v j * v m))`
17. `theorem covariance_row_zero (a uS : V n) (ha : UnitMass a) (j : Fin n) : total (fun m => covA a uS j m) ≐ 0`
18. `theorem centered_three_sums (w v : V n) (m : RatQ) : total (fun j => w j * sq (v j - m)) ≐ total (fun j => w j * sq (v j)) - 2*m*total (fun j => w j * v j) + sq m * total w`
19. `theorem repaired_value_shift (a uS v uV : V n) (ha : UnitMass a) (c : RatQ) : repairedVar a uS (shift c v) uV ≐ repairedVar a uS v uV`
20. `theorem repaired_both_shifts (e uS v uV : V (n+1)) (s c : RatQ) (he : Pos e) (hs : 0 < s) : repairedVar (softmax (scale s e)) uS (shift c v) uV ≐ repairedVar (softmax e) uS v uV`
21. `theorem repaired_nonneg (a uS v uV : V n) (hS : NN uS) (hV : NN uV) : 0 ≤ repairedVar a uS v uV`
22. `theorem repaired_zero_iff (a uS v : V n) (ha : UnitMass a) (hp : ∀ j, 0 < a j ∧ 0 < uS j) : (repairedVar a uS v (C 0) ≐ 0) ↔ Constant v`
23. `theorem varQ_both_shifts (a : V n) (uQ : V d) (k : K n d) (v : V n) (ha : UnitMass a) (c : RatQ) (b : V d) : varQ a uQ (keyShift b k) (shift c v) ≐ varQ a uQ k v`
24. `theorem varQ_nonneg (a : V n) (uQ : V d) (k : K n d) (v : V n) (hu : NN uQ) : 0 ≤ varQ a uQ k v`
25. `theorem varQ_constant_zero (a : V n) (uQ : V d) (k : K n d) (v : V n) (ha : UnitMass a) (hv : Constant v) : varQ a uQ k v ≐ 0`

## Verification Before Finishing
1. Run `OMP_NUM_THREADS=1 lean ProbFormerShift.lean` -> MUST exit `0` with `0` warnings and empty stderr.
2. Run a temporary Python/Lean script in `/tmp` to execute `#print axioms` on EVERY `theorem` declared in `ProbFormerShift.lean` and verify EVERY SINGLE ONE prints `does not depend on any axioms` (`[]`), then delete your `/tmp` script.
3. Also verify zero forbidden words (`import`, `sorry`, `axiom`, `simp`, `omega`, `decide`, `native_decide`, `unsafe`, `partial`, `Float`, `set_option`, etc.) appear in non-comment code of `ProbFormerShift.lean`.
4. Return a short summary of total theorem count, `lean` exit code, warning count, and axiom verification result.
