# Qualia Public Pure-Init Lean 4.36.0 (T2-T4) Burn Pack

**Purpose:** Ready-to-run, **100% public**, **CPU-only (`0` GPU credits)** formal verification workload designed to utilize expiring weekly Qualia Pro agent usage before the weekly reset (`2026-12-03 17:00 UTC` / noon ET), while preserving monthly compute credits (90-day rollover).

---

## Pre-Flight Checklist (Mandatory Before Pasting Any Prompt)

1. **Zero Local Load (Recommended):** Open **[Qualia Cloud](https://app.quadrillion.ai)** in your browser and **close the Qualia Desktop app** if you want zero local RAM/CPU overhead on your workstation (`~2.76 GiB` RAM + background backend CPU freed immediately; Cloud workspaces run on remote CPU sandboxes).
2. **Privacy Off (No ZDR on Pro):** Open **Account Settings -> Privacy** and verify **"Help improve our AI models"** is **OFF**. Never paste private code, private repositories, credentials, or local filesystem paths into Qualia Pro.
3. **Pin Non-Claude Models:** Open **Settings -> Models** and set **both**:
   - **Agent Model:** explicitly pick an **OpenAI** (e.g., GPT-5 / o3 / o4-mini) or **Google Gemini** (e.g., Gemini 2.5 / 3 Pro) model.
   - **Sub-agent model** (under *Advanced model overrides*): turn **Use parent agent** **OFF** (or pin explicitly to an **OpenAI** / **Google Gemini** model).
   - **NEVER select `Auto` or any Anthropic/Claude model.**
4. **Zero Compute-Credit Guard:** In **Settings -> Compute** (or the `Independence` menu in chat), set **GPU spending** to **`Always ask`** so agents spend **0** compute credits and use only your included weekly agent usage.
5. **Execution Mode:** Under **Settings -> Agents**, set **Default agent execution mode** to **Script** mode, and toggle **`∞ Independent`** ON in the chat composer (or use `/goal`).

---

## Option A: Single Master `/goal` Prompt (Spawns 6 Parallel Agents in 1 Workspace)

Copy and paste this single prompt into a fresh **Qualia Cloud** workspace (**Script mode**, **`∞ Independent` ON**, pinned to **OpenAI** or **Google Gemini**):

```text
/goal Prove all 6 standalone Pure-Init Lean 4.36.0 formal verification challenges below by spawning 6 parallel sub-agents (one challenge per independent .lean file: challenge_01.lean through challenge_06.lean).

STRICT RULES FOR EVERY SUB-AGENT:
1. CPU-only. Do NOT request any GPU or extra compute node.
2. Pure-Init Lean 4.36.0 ONLY (zero imports: NO `import Mathlib`, NO `import Lean`, NO `Classical`, NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `decide (config := ...)`, NO `run_cmd`, NO `unsafe`, NO `opaque`).
3. First check `command -v lean && lean --version`. If `lean` 4.36.0 is missing in this sandbox and outbound HTTPS works without sudo, install user-space elan + `leanprover/lean4:v4.36.0` under `$HOME/.elan` (CPU-only). If Lean cannot be installed in the sandbox, write complete, minimal Pure-Init proofs carefully checked against Lean 4.36.0 `Init` lemmas and save every `.lean` file in the workspace root.
4. Keep every problem statement and definition verbatim (you may add helper lemmas above the target theorem).
5. Append `#print axioms <TheoremName>` at the bottom of each file and verify `lean challenge_0X.lean` exits 0 with zero warnings/errors and only standard constructive axioms (no `sorryAx`, no `Classical.choice`, no `Lean.ofReduceBool`).
6. Finish by writing `SUMMARY.md` reporting pass/fail, axiom check output, and exact line counts for `challenge_01.lean`..`challenge_06.lean`.

--- CHALLENGE 1 (`challenge_01.lean`, T2) ---
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def sumFibSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumFibSq n + fib (n + 1) * fib (n + 1)

theorem sumFibSq_eq (n : Nat) : sumFibSq n = fib n * fib (n + 1) := by sorry

--- CHALLENGE 2 (`challenge_02.lean`, T3) ---
inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | single (x : Nat) : Sorted [x]
  | cons {x y : Nat} {xs : List Nat} : x ≤ y → Sorted (y :: xs) → Sorted (x :: y :: xs)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (isort xs)

theorem isort_sorted (xs : List Nat) : Sorted (isort xs) := by sorry

--- CHALLENGE 3 (`challenge_03.lean`, T3) ---
inductive Expr where
  | lit : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def evalExpr : Expr → Nat
  | .lit n => n
  | .add a b => evalExpr a + evalExpr b
  | .mul a b => evalExpr a * evalExpr b

def foldConst : Expr → Expr
  | .lit n => .lit n
  | .add a b =>
    match foldConst a, foldConst b with
    | .lit 0, y => y
    | x, .lit 0 => x
    | .lit m, .lit n => .lit (m + n)
    | x, y => .add x y
  | .mul a b =>
    match foldConst a, foldConst b with
    | .lit 0, _ => .lit 0
    | _, .lit 0 => .lit 0
    | .lit 1, y => y
    | x, .lit 1 => x
    | .lit m, .lit n => .lit (m * n)
    | x, y => .mul x y

inductive Instr where
  | push : Nat → Instr
  | addI : Instr
  | mulI : Instr

def execInstr : List Instr → List Nat → Option (List Nat)
  | [], stk => some stk
  | .push n :: is, stk => execInstr is (n :: stk)
  | .addI :: is, b :: a :: stk => execInstr is ((a + b) :: stk)
  | .addI :: _, _ => none
  | .mulI :: is, b :: a :: stk => execInstr is ((a * b) :: stk)
  | .mulI :: _, _ => none

def compileExpr : Expr → List Instr
  | .lit n => [.push n]
  | .add a b => compileExpr a ++ compileExpr b ++ [.addI]
  | .mul a b => compileExpr a ++ compileExpr b ++ [.mulI]

theorem compile_foldConst_correct (e : Expr) (stk : List Nat) :
    execInstr (compileExpr (foldConst e)) stk = execInstr (compileExpr e) stk := by sorry

--- CHALLENGE 4 (`challenge_04.lean`, T4) ---
def runBal : List Bool → Nat → Option Nat
  | [], d => some d
  | true :: xs, d => runBal xs (d + 1)
  | false :: _, 0 => none
  | false :: xs, d + 1 => runBal xs d

theorem runBal_append_balanced (xs ys : List Bool) (d : Nat) :
    runBal xs 0 = some 0 → runBal (xs ++ ys) d = runBal ys d := by sorry

--- CHALLENGE 5 (`challenge_05.lean`, T4) ---
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_dvd_fib_mul (k n : Nat) : fib k ∣ fib (k * n) := by sorry

--- CHALLENGE 6 (`challenge_06.lean`, T3) ---
def qToList {α : Type} (q : List α × List α) : List α :=
  q.1 ++ q.2.reverse

def qEnq {α : Type} (x : α) (q : List α × List α) : List α × List α :=
  (q.1, x :: q.2)

def qDeq {α : Type} : List α × List α → Option (α × (List α × List α))
  | ([], b) =>
    match b.reverse with
    | [] => none
    | x :: xs => some (x, (xs, []))
  | (x :: xs, b) => some (x, (xs, b))

theorem qEnq_spec {α : Type} (x : α) (q : List α × List α) :
    qToList (qEnq x q) = qToList q ++ [x] := by sorry

theorem qDeq_spec {α : Type} (q : List α × List α) :
    match qDeq q with
    | none => qToList q = []
    | some (x, q') => qToList q = x :: qToList q' := by sorry
```

---

## Option B: Individual Standalone Prompts (One Per Tab / Parallel Chat)

Use these if you prefer launching separate independent chats one by one.

### Prompt P1 (`T2` — Fibonacci Sum-of-Squares Identity)

```text
Prove the following theorem in Lean 4.36.0 using Pure-Init ONLY (no imports, no Mathlib, no Classical, no sorry, no admit, no axiom, no native_decide). CPU-only, 0 GPU credits. Save to `challenge_01.lean`, append `#print axioms sumFibSq_eq`, and run `lean challenge_01.lean` if Lean 4.36.0 is available (or install user-space elan + v4.36.0 if needed and network allows).

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def sumFibSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumFibSq n + fib (n + 1) * fib (n + 1)

theorem sumFibSq_eq (n : Nat) : sumFibSq n = fib n * fib (n + 1) := by sorry
```

### Prompt P2 (`T3` — Insertion Sort Structural Sortedness)

```text
Prove the following theorem in Lean 4.36.0 using Pure-Init ONLY (no imports, no Mathlib, no Classical, no sorry, no admit, no axiom, no native_decide). Keep all definitions and the theorem signature exact; add helper lemmas above `isort_sorted`. Save to `challenge_02.lean`, append `#print axioms isort_sorted`, and verify with `lean challenge_02.lean`.

inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | single (x : Nat) : Sorted [x]
  | cons {x y : Nat} {xs : List Nat} : x ≤ y → Sorted (y :: xs) → Sorted (x :: y :: xs)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (isort xs)

theorem isort_sorted (xs : List Nat) : Sorted (isort xs) := by sorry
```

### Prompt P3 (`T3` — Expression Stack-Compiler & Constant-Folder Soundness)

```text
Prove the following theorem in Lean 4.36.0 using Pure-Init ONLY (no imports, no Mathlib, no Classical, no sorry, no admit, no axiom, no native_decide). Keep all definitions and the theorem signature exact; prove helper lemmas for `evalExpr (foldConst e) = evalExpr e`, instruction list composition, and generalized stack compilation. Save to `challenge_03.lean`, append `#print axioms compile_foldConst_correct`, and verify with `lean challenge_03.lean`.

inductive Expr where
  | lit : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def evalExpr : Expr → Nat
  | .lit n => n
  | .add a b => evalExpr a + evalExpr b
  | .mul a b => evalExpr a * evalExpr b

def foldConst : Expr → Expr
  | .lit n => .lit n
  | .add a b =>
    match foldConst a, foldConst b with
    | .lit 0, y => y
    | x, .lit 0 => x
    | .lit m, .lit n => .lit (m + n)
    | x, y => .add x y
  | .mul a b =>
    match foldConst a, foldConst b with
    | .lit 0, _ => .lit 0
    | _, .lit 0 => .lit 0
    | .lit 1, y => y
    | x, .lit 1 => x
    | .lit m, .lit n => .lit (m * n)
    | x, y => .mul x y

inductive Instr where
  | push : Nat → Instr
  | addI : Instr
  | mulI : Instr

def execInstr : List Instr → List Nat → Option (List Nat)
  | [], stk => some stk
  | .push n :: is, stk => execInstr is (n :: stk)
  | .addI :: is, b :: a :: stk => execInstr is ((a + b) :: stk)
  | .addI :: _, _ => none
  | .mulI :: is, b :: a :: stk => execInstr is ((a * b) :: stk)
  | .mulI :: _, _ => none

def compileExpr : Expr → List Instr
  | .lit n => [.push n]
  | .add a b => compileExpr a ++ compileExpr b ++ [.addI]
  | .mul a b => compileExpr a ++ compileExpr b ++ [.mulI]

theorem compile_foldConst_correct (e : Expr) (stk : List Nat) :
    execInstr (compileExpr (foldConst e)) stk = execInstr (compileExpr e) stk := by sorry
```

### Prompt P4 (`T4` — Dyck Parser Shift-Invariance & Concatenation)

```text
Prove the following theorem in Lean 4.36.0 using Pure-Init ONLY (no imports, no Mathlib, no Classical, no sorry, no admit, no axiom, no native_decide). Hint: generalize `runBal xs a = some b → ∀ k, runBal xs (a + k) = some (b + k)` and prove an append decomposition lemma. Save to `challenge_04.lean`, append `#print axioms runBal_append_balanced`, and verify with `lean challenge_04.lean`.

def runBal : List Bool → Nat → Option Nat
  | [], d => some d
  | true :: xs, d => runBal xs (d + 1)
  | false :: _, 0 => none
  | false :: xs, d + 1 => runBal xs d

theorem runBal_append_balanced (xs ys : List Bool) (d : Nat) :
    runBal xs 0 = some 0 → runBal (xs ++ ys) d = runBal ys d := by sorry
```

### Prompt P5 (`T4` — Fibonacci Addition Law & Divisibility)

```text
Prove the following theorem in Lean 4.36.0 using Pure-Init ONLY (no imports, no Mathlib, no Classical, no sorry, no admit, no axiom, no native_decide). Hint: first prove `fib_add (m n : Nat) : fib (m + n + 1) = fib m * fib n + fib (m + 1) * fib (n + 1)` via 2-step induction on `m`, then prove `fib_dvd_fib_mul` by induction on `n`. Save to `challenge_05.lean`, append `#print axioms fib_dvd_fib_mul`, and verify with `lean challenge_05.lean`.

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_dvd_fib_mul (k n : Nat) : fib k ∣ fib (k * n) := by sorry
```

### Prompt P6 (`T3` — Two-List Functional FIFO Queue Specification)

```text
Prove both theorems in Lean 4.36.0 using Pure-Init ONLY (no imports, no Mathlib, no Classical, no sorry, no admit, no axiom, no native_decide). Keep all definitions and signatures exact. Save to `challenge_06.lean`, append `#print axioms qEnq_spec` and `#print axioms qDeq_spec`, and verify with `lean challenge_06.lean`.

def qToList {α : Type} (q : List α × List α) : List α :=
  q.1 ++ q.2.reverse

def qEnq {α : Type} (x : α) (q : List α × List α) : List α × List α :=
  (q.1, x :: q.2)

def qDeq {α : Type} : List α × List α → Option (α × (List α × List α))
  | ([], b) =>
    match b.reverse with
    | [] => none
    | x :: xs => some (x, (xs, []))
  | (x :: xs, b) => some (x, (xs, b))

theorem qEnq_spec {α : Type} (x : α) (q : List α × List α) :
    qToList (qEnq x q) = qToList q ++ [x] := by sorry

theorem qDeq_spec {α : Type} (q : List α × List α) :
    match qDeq q with
    | none => qToList q = []
    | some (x, q') => qToList q = x :: qToList q' := by sorry
```

---

## Option C: Bonus Public Kernel Algebra Prompt (If Extra Weekly Allowance Remains)

Only use if all 6 Lean challenges are complete and weekly allowance remains before `17:00 UTC` (strictly public repository `whitecircle/halo` at tag `competition`, CPU-only, 0 GPU credits):

```text
CPU-only (`0` GPU credits). Clone ONLY the public repository `https://github.com/whitecircle/halo` (`competition` branch/tag) into this cloud workspace. Do not request any GPU. Analyze the public reference benchmark arithmetic and dispatch/tile geometry in CPU Python (`sympy`/`numpy`/`torch` CPU if installed): (1) derive exact algebraic identities and finite-precision rounding bounds for RMSNorm + RoPE + NVFP4 block-scale folding in FP32 vs BF16, and (2) write a standalone CPU-only unit-test script verifying exact numerical tolerances across randomized synthetic shapes (1024x1, 4096x1, 8192x1). Save results to `public_halo_algebra_notes.md` and `test_public_algebra.py` and run `python3 -B test_public_algebra.py`.
```

---

## Local Post-Download Verification

Once Qualia finishes and you export `challenge_01.lean`..`challenge_06.lean` from the cloud workspace to a local folder:

```bash
for f in challenge_01.lean challenge_02.lean challenge_03.lean challenge_04.lean challenge_05.lean challenge_06.lean; do
  lean "$f"
done
```

Confirm each file prints zero errors/warnings (`sorry` absent) and `#print axioms` lists no `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, or custom axioms.
