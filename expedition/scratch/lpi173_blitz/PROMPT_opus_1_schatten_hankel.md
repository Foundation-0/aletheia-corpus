You are a frontier pure mathematician and Lean 4.36.0 formalization specialist working on `Foundation-0/math0`.

### Mission: Sharp Structural Iff Theorem Bridging Cyclic Schatten-$2^m$ Locks and Symmetric Laurent-Jet Hankel Realizability

We recently proved two landmark pure-`Init` Lean 4.36.0 results in `Foundation-0/math0`:
- **PR #245 (`feat/higher-frobenius-padic-and-schatten-2m-locks`)**: Arbitrary dyadic Schatten-$2^m$ cycle lock $\operatorname{tr}(A_1 \cdots A_k)^{2^m} \le \prod_{i=1}^k S_{2^m}(A_i)$ for $q = 2^m$.
- **PR #248 (`feat/symmetric-laurent-jet-hankel-realization`)**: Exact symmetric Laurent-jet Hankel realization $\operatorname{Budget}(R,r) \iff \operatorname{rank} H \le r$.

Now push **deeply beyond both** in pure mathematics (linear algebra, matrix inequalities, Hankel/Toeplitz/moment realizability, or exact spectral-cycle rigidity):
Find and prove a **genuinely NEW, sharp, exact if-and-only-if (or exact tight-equality + minimal-counterexample obstruction)** theorem family such as:
1. **Exact Equality & Rigidity Classification of Dyadic Schatten-$2^m$ Cycle Locks** (or non-Hermitian / twisted-sign / weighted cyclic matrix trace inequalities): exact algebraic iff conditions characterizing equality vs strict spectral gap in the dyadic Schatten-$2^m$ cycle inequality (including exact rank-one / normal / commuting alignment laws and minimal strict-gap witnesses!).
2. **Multi-Block / Matrix-Valued Hankel & Positive-Definite Moment Realizability Dichotomy**: extending scalar symmetric Laurent-jet Hankel realization (`#248`) to block-Hankel / twisted-moment / Stieltjes-Carathéodory algebraic realizability with exact rank/Sylvester/Schur-complement iff characterization and sharp boundary obstructions!

Choose whichever line yields the **deepest, cleanest, most general exact theorem family** that you can prove **100% unconditionally** in pure-`Init` Lean 4.36.0!

### Strict Verification & Delivery Requirements
1. **Pure `Init` Lean 4.36.0 ONLY (ZERO Mathlib imports!).**
   - Compile cleanly with `lean -DwarningAsError=true`.
   - Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`.
   - Verify `#print axioms` on EVERY public theorem (`⊆ [propext, Classical.choice, Quot.sound]`).
   - Run BOTH `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` (exit 0).
2. **Exact Arithmetic Python Companion (`3× R4` parity):**
   - Exact `int` / `fractions.Fraction` ONLY — ZERO `float`, ZERO bare `assert` (raise `RuntimeError` on mismatch).
   - Exhaustive positive tests + explicit boundary negative controls proving sharpness of every iff condition.
   - Verify 3× byte-identical stdout under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Stage On Disk (NEVER `/tmp`!):**
   - Shallow-clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into:
     `$HOME/Projects/expedition/scratch/pr_stage/pr_math0_opus_schatten_hankel_rigidity`
   - Create branch: `feat/schatten-cycle-equality-and-block-hankel-rigidity`
   - Place study under `studies/schatten-cycle-equality-and-block-hankel-rigidity/` (`README.md`, Lean file(s), Python verifier, `manifest.json`). Do NOT commit `.olean` or `__pycache__`.
   - Set git author & committer to `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
   - Commit cleanly locally ONLY — **DO NOT push or open a PR!**
4. **Prose & Hygiene:**
   - Clean, direct British-English research prose (no stock intros, no filler).
   - ZERO personal paths, ZERO internal IDs, ZERO tool/vendor names, ZERO `Co-Authored-By`.
5. **Write companion artifacts in `$HOME/Projects/expedition/scratch/lpi173_blitz/opus_1_schatten_hankel/`:**
   - `PR_BODY.md`, `HEADLINER_ENTRY.json`, and `SUMMARY.md` (`<=25` lines with exact theorems, Lean count, `leanchecker` pass receipt, SHA-256 hashes, commit SHA, branch name, suggested PR title).
