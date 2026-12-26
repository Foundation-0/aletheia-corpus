# Cloud Frontier Strike 2: New Certified World-Record Bounds & Exact Closed-Form Solves (`teorth/optimizationproblems` & Extremal Analysis)

Goal: Achieve **>= 1–2 genuinely NEW CERTIFIED WORLD RECORDS or EXACT CLOSED-FORM SOLVES** on open optimization / extremal analysis constants from `teorth/optimizationproblems` or classical analytic-combinatorial optimization!

## High-Yield Targets (Use Python3 Exact-Q LP / Branch-and-Bound / SOS / Bernstein / Rational Certificates!)
1. **Beat a current world record with an exact-$\mathbb{Q}$ (`fractions.Fraction`) certificate** (0 floats, 100% deterministic replayable proof + `>= 5` negative controls!):
   - Examples:
     - **Autoconvolution constant (`C_1a` / `C_1b`)**: find a sharper exact-$\mathbb{Q}$ step-function primal/dual certificate beating known discrete-level bounds!
     - **Sidon / difference-set / sum-free / overlapping-set / Moser-type / Kakeya-type / Littlewood-type extremal constants** (e.g. `C_98a > 1.568320049862615`, `C_100a`, `C_49a`, `C_90a`, `C_21c`, or an untouched open `C_*` constant with an exact rational primal-dual certificate or exact closed-form characterization!).
     - **OR an EXACT CLOSED-FORM EXTREMAL THEOREM** where matching primal construction + dual LP/SOS rational certificate prove `inf = sup = exact rational/algebraic value` unconditionally!
2. Do NOT claim a record unless you know the exact prior record and strictly beat it (or prove an exact closed-form value previously open), verified in exact `fractions.Fraction` arithmetic (`3× R4`, 0 floats) AND accompanied by a Pure-Init Lean 4.36.0 kernel verification of the exact rational certificate!

## Strict Cloud Deliverable & Verification Contract (READ CAREFULLY)
You are running in a Codex Cloud Linux container (`python3` available; `lean` NOT installed in container — our local host will compile and `leanchecker -v` your Lean 4 code immediately upon return!).
Therefore, your final response MUST be **100% self-contained, zero-handwaving, publication-grade**, and contain ALL FOUR fenced blocks clearly labeled:
1. **`### COMPLETE MATHEMATICAL PROOF & NOVELTY AUDIT`** — Exact theorem statement(s), complete rigorous proof (zero gaps, zero handwaving), honest prior-art / novelty check (distinguish genuinely new solves/records/theorems from known results; include explicit negative controls showing every hypothesis is sharp!).
2. **`### EXACT PYTHON ORACLE (3x R4 VERIFIED)`** — Run your exact-$\mathbb{Q}$ (`fractions.Fraction` / `int` / `math.isqrt` ONLY — ZERO `float`s, ZERO bare `assert`s!) verification script INSIDE your container across all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) including `>= 5` negative controls that MUST be rejected! Paste the exact runnable script in a ```python block AND the exact verified stdout!
3. **`### PURE-INIT LEAN 4.36.0 FORMALIZATION (ZERO MATHLIB, ZERO SORRY)`** — Write a complete, self-contained **Pure-Init Lean 4.36.0** module (using ONLY core `Init` — NO `import Mathlib`, NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `unsafe`, only standard `Nat`/`Int`/`List`/`Fin`/decidable or constructive proofs!) inside a ```lean block so our local Lean `v4.36.0` kernel compiles and `leanchecker -v` verifies it in seconds! Double-check every Lean 4.36 syntax detail (`omega`, `decide`, `simp`, exact type annotations, zero missing imports!).
4. **`### HEADLINER JSON ENTRY`** — A JSON object matching `{ "category": "settled" | "theorems", "title": "...", "tex": "...", "text": "...", "evidence": "..." }` written in crisp British-English scientific prose (direct, dense causal connections, honest about scope, ZERO hype, ZERO internal IDs or model names).

Aim HIGH: deliver **>= 1–2 genuinely NEW, COMPLETELY SETTLED problems or ORIGINAL THEOREMS** — NOT toy warmups, NOT textbook lemmas! Verify EVERY calculation in `python3` before outputting!
