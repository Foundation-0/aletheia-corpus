You are a frontier pure mathematician and Lean 4.36.0 formalization specialist working on `Foundation-0/math0`.

### Mission: Settle a Genuinely Open Erdős Problem (or Exact Sharp Unconditional Combinatorial/Number-Theoretic Classification) in Pure-`Init` Lean 4.36.0

Our repository `Foundation-0/math0` already has settled Erdős problems (`#782`, `#373`, `#939`, `#52`, plus in-flight work on `#885` and `#364`) and recent exact breakthroughs in Ramsey multiplicity (`K_5`, `K_6`, `K_7`, six-row bipartite `K_{6,n}` vs `K_{2,t}`), interval-weighted Davenport constants, shifted Rado / Schur thresholds, 4-term `5/n` Egyptian fractions, and Towell's 4th Conjecture for all `k >= 1`.

**First check local records** (`[REDACTED_SECRET:unix_home_path]/Projects/math0` and `ls [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/` to avoid duplicating any already-staged or in-flight problem!).
Then target a **genuinely OPEN Erdős problem** (from `erdosproblems.com` / `google-deepmind/formal-conjectures` / classical combinatorial number theory, additive combinatorics, extremal graph theory, covering systems, Sidon / $B_h$ sets, Egyptian fractions, or Ramsey–Turán thresholds) — especially one where **exact algebraic/combinatorial structure, finite-template induction, exact linear-programming duality, or sharp modular congruence obstructions** can close an open problem (or settle an exact infinite family / sharp threshold completely)!

If after deep mathematical analysis your first candidate hits a genuine classical barrier, pivot cleanly to a candidate you can **completely and unconditionally prove** (with honest novelty/prior-art accounting — clearly stating whether it settles an open problem in full, resolves an open subcase, or establishes a new exact universal threshold!).

### Strict Verification & Delivery Requirements
1. **Pure `Init` Lean 4.36.0 ONLY (ZERO Mathlib imports!).**
   - Compile cleanly with `lean -DwarningAsError=true`.
   - Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`.
   - Verify `#print axioms` on EVERY public theorem (`⊆ [propext, Classical.choice, Quot.sound]`).
   - Run BOTH `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` (exit 0).
2. **Exact Arithmetic Python Companion (`3× R4` parity):**
   - Exact `int` / `fractions.Fraction` ONLY — ZERO `float`, ZERO bare `assert` (raise `RuntimeError` on mismatch).
   - Positive verification + explicit boundary negative controls.
   - Verify 3× byte-identical stdout under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Stage On Disk (NEVER `/tmp`!):**
   - Shallow-clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into:
     `$HOME/Projects/expedition/scratch/pr_stage/pr_math0_opus_erdos_wave5`
   - Create a descriptive branch `feat/<descriptive-slug>` and study directory `studies/<descriptive-slug>/`.
   - Do NOT commit `.olean` or `__pycache__`.
   - Set git author & committer to `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
   - Commit cleanly locally ONLY — **DO NOT push or open a PR!**
4. **Prose & Hygiene:**
   - Clean, direct British-English research prose (no stock intros, no filler).
   - ZERO personal paths, ZERO internal IDs, ZERO tool/vendor names, ZERO `Co-Authored-By`.
5. **Write companion artifacts in `$HOME/Projects/expedition/scratch/lpi173_blitz/opus_2_erdos_wave5/`:**
   - `PR_BODY.md`, `HEADLINER_ENTRY.json`, and `SUMMARY.md` (`<=25` lines with exact problem/theorems, honest novelty status, Lean count, `leanchecker` pass receipt, SHA-256 hashes, commit SHA, branch name, suggested PR title).
