# Surgical Guard, Counterexample-Degree & Driver Repair (`VIBE-OPUS64C-GUARDS`) — $J_3(\mathbb{O})$ 13 MUBs / $G_9$ / $Q_8$

Work in: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus64_j3o_g9_octonionic_mubs`

Read `REAUDIT_OPUS64B_VERDICT.md` first! The independent re-audit confirmed ALL core mathematical theorems (`Theorem 4` + 8 steps + ranks, `B2` stabiliser hierarchy `1, 27, 108, 648`, `W1` phase law, `W2` reduction & `4/27` bound, `W5` prior art, 3-mode verifier parity) and identified **4 concrete fixes** needed before final pass and publication:

## Required Fixes (Zero Exceptions)

1. **`B1` Counterexample Multidegree Correction (`MANUSCRIPT.md`, `OPUS64_J3O_G9_MUBS_REPORT.md`, `verify_j3o_g9_mubs.py`):**
   - Fix the claimed multidegree of $f(A,B,C) = Q_8(A, [L_A, L_C]B, C)$ from `(4,3,4)` to **`(6,3,6)`** everywhere (since $[L_A, L_C]B$ has multidegree `(1,1,1)` and the middle argument of $Q_8$ is cubic, giving total multidegree `(3+3, 3, 3+3) = (6,3,6)`).
   - Add an explicit exact rational homogeneity check in `verify_j3o_g9_mubs.py` verifying $f(2A,B,C) = 2^6 f(A,B,C)$, $f(A,2B,C) = 2^3 f(A,B,C)$, and $f(A,B,2C) = 2^6 f(A,B,C)$ (with $Q_8(A,B,C) = 0$ and $f(A,B,C) = -1/4 \ne 0$ so $f(2A,B,C) = -16$, $f(A,2B,C) = -2$, $f(A,B,2C) = -16$)!

2. **`B3` Fail-Closed Evaluation-Operand Binding & Strict CLI (`verify_j3o_g9_mubs.py`):**
   - Fix ALL surviving mutation vectors in `REAUDIT_OPUS64B_VERDICT.md` §5.2–5.4:
     - `:981–985`: Only append triple `t` to `seen` / update determinant histogram **inside the exact branch that actually evaluated `q8_sixth(*[X[g] for g in t]) == [d, 0, 0, 0]`** (never record `t` as seen if skipped!), and verify `seen == set(index)` (exact 286 distinct triples evaluated).
     - `:607–608`: Assert non-empty exact operand count for innermost trace-associativity domain (reject empty domain!).
     - `:954–955`: Track set of distinct unordered frame pairs `(i, j)` actually evaluated and require `len(evaluated_pairs) == 78` (reject repeating one pair 78 times!).
     - `:1085–1096`: Track set of distinct phase tuples actually evaluated and require `len(evaluated_tuples) == 27` (reject repeating the zero tuple 27 times!).
     - `:1154–1162`: Require distinct tangent basis directions across all mixed and side tangents actually evaluated (reject reusing one mixed/one side tangent!).
     - `:1169–1181` (**also `W3`**): Explicitly verify that the non-grading 4th frame witness is NOT equal (up to permutation/sign) to ANY of the 13 grading frames (e.g. explicitly reject `u[(2,2,0)]` and verify nonzero components on at least 3 distinct grading lines `(2,2,0), (2,2,1), (2,2,2)`!).
     - `:1216–1223`, `:1239–1240`, `:1269–1272`, `:1679–1682`: Validate nonzero domain coordinates AFTER construction / directly on the actual evaluated arguments passed to `G_9`, `grad`, Jordan, and Freudenthal checks (so setting `B[:3] = 0` or `B[3] = 0` after the domain check or repeating component 0 / `E(0)` 27 times MUST fail!); verify all 9 distinct diagonal derivatives and all 27 distinct `E(k)` directions are evaluated!
     - `:1586`: Explicitly verify `len(pts) == 130` (reject 127!).
     - `:1822–1824`: Verify all 30 distinct multidegrees are evaluated in the character-table comparison (reject repeating the trivial multidegree 30 times!).
     - `:1979–2006`: Replace permissive manual CLI parsing with strict `argparse` rejecting unknown flags (`--bogus`, `--input`), rejecting repeated conflicting `--only` flags or unknown section names with clean exit code 2 (no uncaught `KeyError`/`IndexError`!), and marking partial `--only` runs with `"partial_run": true` and `"full_certificate": false` (so a partial run can NEVER masquerade as a full certificate!).

3. **`W3` & `W4` Polish (`verify_j3o_g9_mubs.py`, `mutate_j3o_g9_mubs.py`):**
   - Align step numbering labels at `:1524–1546` with the 8-step manuscript proof, and qualify `:1432–1433` accurately (numerical inequality on checked locus, not uniqueness of maximising orbit).
   - Fix `mutate_j3o_g9_mubs.py`: replace the degenerate `ab != ba` predicate at `:256–257`, ensure EVERY named mutant uses a strictly unique `(section, old, new)` replacement (zero duplicate textual replacements — enforce this uniqueness programmatically in `mutate_j3o_g9_mubs.py`!), and add new regression mutants covering EVERY surviving attack from `REAUDIT_OPUS64B_VERDICT.md` §5.2–5.4 (omitting `q8_sixth` evaluation on `index[2]`, empty inner trace-assoc domain, repeated frame pair, repeated zero phase tuple, reused tangent, substituting `u[(2,2,0)]` for non-grading frame, zeroing `B[:3]` / `B[3]` post-check, repeating `E(0)`, reducing 130->127 rank points, repeating trivial multidegree, and CLI `--only hygiene --bogus`).

4. **`B4` Clean `run_r4.py` & Full Reseal:**
   - Remove the brittle positional `read(SEALED[0]) == read(SEALED[1])` check! If checking manuscript parity locally, check `MANUSCRIPT.md` cleanly by explicit filename (and only when `OPUS64_J3O_G9_MUBS_REPORT.md` exists on disk, never by positional `SEALED[0]==SEALED[1]`!).
   - Fix the hygiene record in `run_r4.py` so EVERY Python file (including `run_r4.py` itself!) gets a uniform hygiene dict (`bare_asserts`, `inexact_literals`, `true_divisions` — NOT a SHA-256 string for the driver!).
   - Keep `MANUSCRIPT.md` and `OPUS64_J3O_G9_MUBS_REPORT.md` synchronized byte-for-byte.
   - Run full `python3 -I -B run_r4.py` (`3x R4` across `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout+JSON, `0` stderr, `100%` mutant kill rate, `0` survivors, `0` misattributed, `all_ok: true`), verify `sha256sum -c SHA256SUMS.txt` RC=0, and write `OPUS64C_GUARDS_RECEIPT.md`!
