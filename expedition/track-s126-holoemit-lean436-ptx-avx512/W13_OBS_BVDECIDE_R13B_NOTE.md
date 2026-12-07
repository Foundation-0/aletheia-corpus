# `W13-OBS-BVDECIDE`: Closing the `Lean 4.36.0` `bv_decide` Native-Evaluation Blind Spot in `aletheia --lean-audit` (R13b)

**Observation ID:** `W13-OBS-BVDECIDE` (`Track S126` / `EXP-Q29a`)  
**Target Upstream Component:** `Foundation-0/aletheia` — `aletheia/audit_check.py` (`_LEAN4_HARD_LINE_RULES` lines `688–697`, `STANDARD_LEAN4_AXIOMS` lines `680–682`, and `audit_lean4_source` lines `899–904`)  
**Discovered On:** Cold `Lean 4.36.0` replay of `aeyakovenko/lean-svm @ 2e3695729651b56d17db0d5aba93b1e66da3adf9` (`WAVE13_LEAN_SVM_LEAN436_AUDIT.md`)

---

## 1. Mechanism of the R13b Blind Spot in `Lean 4.36.0`

In `aletheia/audit_check.py`, static R13b Lean 4 auditing currently enforces pure-kernel reduction by blocking `native_decide`, `Lean.ofReduceBool`, and `Lean.trustCompiler` (`lines 688–697`), while permitting `Init.*` and `Std.*` module imports (`line 903`: `if root_pkg not in ("Init", "Std") and not is_allowed_proj:`):

```python
_LEAN4_HARD_LINE_RULES: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\bsorry\b"), "LEAN4_SORRY"),
    (re.compile(r"\badmit\b"), "LEAN4_ADMIT"),
    (re.compile(r"(?<!\.)\baxiom\b"), "LEAN4_AXIOM"),
    (re.compile(r"(?<!\.)\bunsafe\b"), "LEAN4_UNSAFE"),
    (re.compile(r"\bnative_decide\b"), "LEAN4_NATIVE_DECIDE"),
    (re.compile(r"\bsorryAx\b"), "LEAN4_SORRY_AX"),
    (re.compile(r"\bLean\.ofReduceBool\b|\bofReduceBool\b"), "LEAN4_OF_REDUCE_BOOL"),
    (re.compile(r"\bLean\.trustCompiler\b|\btrustCompiler\b"), "LEAN4_TRUST_COMPILER"),
)
```

However, in **`Lean 4.36.0`**, `import Std.Tactic.BVDecide` (`by bv_decide`) passes both gates silently while expanding the Trusted Computing Base (TCB) outside Lean's logical kernel:

1. **Import Gate Bypassed:** `Std.Tactic.BVDecide` has `root_pkg == "Std"`, so `audit_lean4_source` allows the import with `0` findings and `0` notices.
2. **Tactic Gate Bypassed:** Source files invoke `by bv_decide` (never mentioning `native_decide`, `ofReduceBool`, or `trustCompiler`).
3. **Kernel Axiom Renaming in `Lean 4.36.0`:** Instead of emitting the legacy global constant `Lean.ofReduceBool`, `Lean 4.36.0` generates **per-declaration native-evaluation axioms** of the form:
   ```lean
   axiom <DeclName>._native.bv_decide.ax_1_15 :
     Std.Tactic.BVDecide.Reflect.verifyBVExpr
       <DeclName>._expr_def_1_11
       <DeclName>._cert_def_1_11 = true
   ```
   Rather than reducing `verifyBVExpr` inside Lean's small trusted kernel (`by decide`), Lean compiles `_expr_def`, `_cert_def`, and `verifyBVExpr` to native C/machine code, executes the compiled binary at elaboration time, and axiomatizes `= true` in the kernel environment.
4. **Live Empirical Impact (`aeyakovenko/lean-svm @ 2e36957296`):** `36 / 91` (`39.6%`) public theorems — including `24 / 60` compiler soundness theorems in `LeanSVM/Compiler/Proofs.lean` and `3 / 3` memory-frame theorems in `LeanSVM/Runtime.lean` — depend on `<decl>._native.bv_decide.ax_*` axioms, yet `aletheia audit-check --lean-audit --allow-project-import LeanSVM` reported **`0` findings and `0` notices** on all four proof modules.

---

## 2. Exact Drop-In Specification for `Foundation-0/aletheia`

### 2.1 Static R13b Source Scanner (`aletheia/audit_check.py`)
1. **Hard Rule Addition (`_LEAN4_HARD_LINE_RULES`) — Default Strict Pure-Kernel Mode:**
   Add `bv_decide` (and explicit references to `_native.bv_decide` / `verifyBVExpr`) to `_LEAN4_HARD_LINE_RULES` unless an explicit `--allow-bv-decide` flag is passed (for bitvector-SAT projects that intentionally accept compiled LRAT certificate checking into their TCB):
   ```python
   (re.compile(r"\bbv_decide\b|\bbv_normalize\b"), "LEAN4_BV_DECIDE_NATIVE"),
   (re.compile(r"\._native\.bv_decide\.ax_"), "LEAN4_NATIVE_BV_AXIOM"),
   ```
   *(If `--allow-bv-decide` is supplied on CLI, downgrade `LEAN4_BV_DECIDE_NATIVE` and `Std.Tactic.BVDecide` imports from hard `findings` to explicit `notices` `LEAN4_BV_DECIDE_NOTICE` so audit receipts never conflate native LRAT reflection with pure-kernel `Init` proofs.)*
2. **Import Classification (`Std.Tactic.BVDecide`):**
   In `audit_lean4_source` (`line 899`), check `if mod == "Std.Tactic.BVDecide" or mod.startswith("Std.Tactic.BVDecide."):` before the generic `root_pkg in ("Init", "Std")` pass-through so importing `Std.Tactic.BVDecide` emits `LEAN4_BV_DECIDE_IMPORT` (finding by default; notice under `--allow-bv-decide`).

### 2.2 Dynamic `#print axioms` / `Lean.collectAxioms` Gate
Any verifier parsing `#print axioms` or `Lean.collectAxioms` output MUST validate **whitelist membership** (`axiom_set <= {"propext", "Classical.choice", "Quot.sound"}`, or `<= {"propext", "Quot.sound"}` for `0`-`Classical.choice` tracks like `HoloSphere` and `HoloEmit`), NEVER blacklist substring matching on `sorryAx` / `ofReduceBool` alone:
```python
PURE_CONSTRUCTIVE_LEAN4_AXIOMS = frozenset({"propext", "Quot.sound"})
STANDARD_LEAN4_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
NATIVE_EVAL_AXIOM_RE = re.compile(
    r"(?:\bLean\.(?:ofReduceBool|trustCompiler)\b|\._native\.(?:bv_decide|decide|ax_))"
)
```

---

## 3. Clean Pure-Kernel Replacement Pattern Demonstrated in `Track S126` (`HoloEmit`)

`HoloEmit` (`track-s126-holoemit-lean436-ptx-avx512/lean/HoloEmit/Proofs.lean`) proves `24/24` bit-level hardware LUT (`lop3.b32 0x96`, `vpternlogd 0x96`, `0xE8`, `0xCA`), zero-spill register allocation (`checkValidAlloc_zero_spill`, `checkValidAlloc_sound`, and `ptx_r31_scratch_clobber_rejected`), and `[16, 11, 4]` `A_16` SECDED (`100%` SEC + `100%` DED across all `280,576` clean/1-bit/2-bit codeword states) theorems with **`0` `bv_decide`, `0` `native_decide`, and `0` `Classical.choice`** (`4/24` `[propext]` only and `20/24` `[propext, Quot.sound]`) via two composable techniques:
1. **Per-Bit `getLsbD` Case-Splitting (`8` Boolean Cases Instead of `2^{96}` SAT):** `UInt32.eq_of_toBitVec_eq` + `BitVec.eq_of_getLsbD_eq` reduces any bitwise 3-operand `UInt32` identity (`lop3_0x96_exact`, `lop3_0xE8_majority_exact`, `lop3_0xCA_mux_exact`, `u32_xor_and_distrib`) to `2^3 = 8` `Bool` cases closed by `rfl` (`[propext, Quot.sound]` only — `0` `Classical.choice`, `0` `_native` axioms, `< 20 ms`).
2. **$GF(2)$ Linearity + Bounded Basis Kernel `decide` (`283` Evaluations Instead of `280,576`):** Proving `a16Syndrome_xor_linear` algebraically reduces universal `[16, 11, 4]` SECDED verification over all $2^{11} = 2,048$ codewords to `11` basis words + `16` single-bit masks + `256` double-bit pairs evaluated directly inside Lean's logical kernel via `by decide` (`0` `_native` axioms, `< 50 ms`).
