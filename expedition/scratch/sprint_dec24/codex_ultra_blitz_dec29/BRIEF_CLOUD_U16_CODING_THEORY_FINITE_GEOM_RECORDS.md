# CLOUD-U16 — Exact Algebraic Coding Theory & Extremal Finite-Geometry Records (Brouwer A(n,d,w), Grassl [n,k,d]_q & Turan/Zarankiewicz)

**Mandate:** You are running on `gpt-6.3-astra` at `ultra` effort on Codex Cloud. Your mission is to hunt for **GENUINE, HONEST, EXHAUSTIVELY VERIFIED NEW RECORDS OR TIGHTENED EXACT BOUNDS** in **classical error-correcting codes and extremal finite geometry** — foundational mathematics with direct impact on communications, storage, and theoretical CS — AND certify every surviving result with **exact zero-float integer/rational Python verification (R4 3/3)** AND **pure-`Init` Lean `4.37.1` proof modules** (0 `sorry`, 0 custom axioms)!

## Target Frontier Domains (Pick the 1-2 Highest-Yield Record Opportunities After Rigorous Prior-Art Verification!)
1. **Constant-Weight Binary Codes $A(n, d, w)$ (Brouwer / Schrijver / Ostergard tables, $n \le 28$):**
   - Attack open gaps between best-known lower bounds (explicit cliques in Johnson graphs $J(n, w)$, cyclic/quasi-cyclic orbits, group-invariant packings) and SDP/LP upper bounds (Delsarte / Schrijver Terwilliger algebra).
   - **STRICT PRIOR-ART AUDIT:** Check current online records (Brouwer's tables / `win.tue.nl/~aeb/codes/Andw.html` / recent 2024-2026 papers via web/curl if available, OR exact classical literature) before claiming `N1`! Never claim an old record as new!
2. **Optimal Linear Codes $[n, k, d]_q$ ($q \in \{2, 3, 4, 5, 7, 8, 9\}$ — Grassl `codetables.de` gaps) & Quantum Stabilizer / Asymmetric Codes:**
   - Hunt quasi-cyclic, quasi-twisted, constacyclic, or algebraic-geometry generator matrices that improve a known $[n, k, d]_q$ lower bound OR tighten an upper bound via exact Griesmer / residual-code / MacWilliams linear-programming infeasibility certificate in exact `fractions.Fraction`!
3. **Extremal Graphs / Turan / Zarankiewicz $z(m, n; s, t)$ & Cap Sets / Sidon / Golomb / Difference Sets:**
   - Exact finite-geometry constructions or exact ILP/SAT/rational-LP infeasibility proofs for open small values of $z(m, n; 2, 2)$ ($C_4$-free bipartite graphs), $z(n, n; 3, 3)$, or projective-plane / generalized-polygon sub-structures.

## Hard Scientific Standards
1. **ZERO FAKE RECORDS (`Law 4`):** If a candidate only ties the known record, tag it honestly as `N0 (MATCHES_RECORD)` and keep hunting! Only tag `N1 (NEW_RECORD_CANDIDATE)` or `N1 (NEW_EXPLICIT_BOUND)` after checking exact current literature / tables AND giving an explicit, self-contained, independently checkable witness (exact codewords / generator matrix / dual LP Farkas certificate in exact `int`/`Fraction`).
2. **Exact Zero-Float Verification (R4 3/3):**
   - Write & execute a standalone zero-float Python verifier (`int`, `fractions.Fraction` ONLY; 0 floats, 0 bare `assert`s) checking EVERY codeword/weight/minimum-distance (for codes) or EVERY Farkas dual inequality (`c^T y < 0`, `A^T y >= 0`, `y >= 0`) for upper bounds, plus negative corruption tests that MUST fail!
   - Run under all 3 R4 modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout!
3. **Pure-`Init` Lean `4.37.1` Formalization (If Cleanly Certifiable):**
   - If you obtain a clean exact Farkas dual certificate, algebraic construction theorem, or exact finite-geometry obstruction, emit a standalone pure-`Init` Lean `4.37.1` module (0 Mathlib, 0 `sorry`, 0 custom axioms) and compile-check it if Lean is available in the cloud sandbox (or state clearly if syntax-checked/uncompiled).
4. **Complete Self-Contained Report:** Emit full explicit witnesses (codewords / generator matrices / exact rational dual certificates), exact prior-art citations & comparison tables, complete runnable Python R4 verifier, and exact Lean code verbatim in your final report!
