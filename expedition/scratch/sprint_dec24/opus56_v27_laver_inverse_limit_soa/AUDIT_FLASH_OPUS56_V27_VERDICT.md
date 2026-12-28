# Blinded Verification Audit — Laver Inverse Limit & Second-Order Arithmetic

Independent blinded verifier report. CPU-only throughout (`CUDA_VISIBLE_DEVICES=""`,
`PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`). No existing file was modified.
Auditor's independent checker lived in `/tmp` and was deleted after use; the Lean
replay directory `/tmp/audit_laver_lean` was deleted cleanly (verified gone).

Scope note: only `deliverable/` ships. The parent `OPUS56_V27_LAVER_SOA_REPORT.md`
was used for claim reconciliation only.

---

## Gate 1 — Hygiene, Privacy & apros Gate: PASS

- Regex scan of every file in `deliverable/` for `/home/<user>` paths, secrets,
  `Co-Authored-By`, agent/model/vendor/CLI names, and internal IDs (`OPUS56`, `V27`,
  `CLOUD*`, `LOCAL*`, `LPI-*`, `SOP-*`, `AUDIT-*`, `Track S*`, `EXP-Q*`): **zero matches**.
- `verify_apros_gate.py README.md --dupes --strict`: **PASS, 0 failures, 0 warnings** (exit 0).
- `verify_apros_gate.py MATHEMATICS.md --dupes --strict`: **PASS, 0 failures, 0 warnings** (exit 0).

## Gate 2 — SHA256SUMS & Build Hygiene: PASS

- `sha256sum -c SHA256SUMS` inside `deliverable/`: **all 21 files OK**, exit 0.
- Zero `.lake/`, `__pycache__/`, `.o`, executables, or binary files anywhere in `deliverable/`
  (`find` + `file` sweep: all files are text/JSON).

## Gate 3 — Independent Lean 4.37.1 Fresh Build, Kernel Replay & Axiom Audit: PASS

- Copied `deliverable/lean/` to `/tmp/audit_laver_lean` (deliverable never dirtied).
- `lake-manifest.json`: `"packages": []` confirmed. `lean-toolchain`: `leanprover/lean4:v4.37.1`;
  `lake env lean --version` reports **Lean 4.37.1** exactly.
- Grep across all `.lean` files for `sorry|admit|axiom|native_decide|unsafe|implemented_by|Mathlib`:
  the only matches are the 18 `#print axioms` **commands** in `Audit.lean`; zero declarations.
- `timeout 180 lake build --wfail`: **Build completed successfully (23 jobs)**, exit 0.
- `timeout 180 lake env $HOME/.local/bin/leanchecker --fresh -v LaverInverseLimit`:
  `replaying LaverInverseLimit with --fresh`, **exit 0**.
- `#print axioms` on all 18 headline theorems (fresh run, diffed against
  `results/axioms.txt` — **identical**): 16 theorems depend only on
  `[propext, Classical.choice, Quot.sound]`; `table_three` and `leftDistrib_small`
  depend on **no axioms** (`decide +kernel`).
- `/tmp/audit_laver_lean` deleted; confirmed absent.

## Gate 4 — Python R4 Parity & Zero Bare Asserts: PASS

- AST scan of `py/verify_laver.py`: **0 `ast.Assert` nodes** (all checks go through
  `require()` raising `CheckFailed`).
- Ran under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`:
  **all exit 0, byte-identical stdout, zero stderr** (no ResourceWarnings), and stdout
  **matches `results/laver_checks.json` exactly**.

## Gate 5 — Independent Mathematical Audit (zero shared code): PASS

**Line-by-line Lean read** (`Table, Row, Shift, Absorb, Bound, Limit, Definable,
Partition, Concrete, Audit`): no vacuous hypotheses found. Specifically:

- `laverMul_leftDistrib`, `laverMul_one`, `laverMul_reduce` are stated for **all**
  `m a b c : Nat` with no hypotheses (mod-wrapping is inside the definition) — nothing vacuous.
- Indexing convention (0-based, `0` stands for `2^m`) is used consistently across Lean,
  Python, and `MATHEMATICS.md`; no off-by-one found. The auditor's independently built
  **1-based standard** tables match Lean's kernel-checked `table_two`/`table_three` exactly
  after convention conversion.
- Definability chain is complete and non-vacuous: `isComp_iff` (∘ definable, uniqueness via
  `c*1 = c+1` and `faithful`), `isNum_iff` (number codes are **exactly** `code k`, via
  `idem_mask` — no extra idempotents), `next_iff` (exactly one successor, so `Mem` is not
  vacuously true), `mem_iff` (membership = bit k), `maxMask_iff` (Max ⇔ Full),
  `period_iff` (Per ⇔ IsOrd), `add_iff` (**both directions** of `i+j=k`), `rigid`
  (bijective hom ⇒ identity). `Mem`/`MaxMask`/`Period` antecedents are all proved
  equivalent to meaningful conditions, so no formula is vacuously satisfiable.
- Formulas in `MATHEMATICS.md` §2 match the Lean definitions in `Definable.lean`
  symbol-for-symbol (`Comp`, `Num`, `Same`, `≤`, `Next`, `∈`, `Max`, `Per`, `i+j=k`).

**Independent zero-shared-code Python check** (auditor's own builder: standard 1-based
recursion `a*1=a+1`, `a*(b+1)=(a*b)*(a+1)`, top-down rows — shares no code with the
deliverable's complement-row builder). All passed:

- Left distributivity on **all triples of A_1..A_5** (8/64/512/4096/32768 triples).
- `a*1 = a+1` and reduction homomorphisms `A_{m+1} → A_m`, m=1..7.
- ∘-idempotents exactly `{0} ∪ {2^m − 2^k}`, m=1..8.
- **Period of `e_k = −2^k` is exactly `2^k`** in every `A_m`, m ≥ k, m ≤ 8.
- Membership bit extraction `e_k∘x = e_{k+1}∘x ⇔ bit k of x` and truncation
  `e_k∘x = x | e_k`, m=1..8; order `e_j∘e_k = e_j ⇔ j ≤ k`.
- Maximal-mask counts (2,4,8,14,24,38,58,84) and **partition counts for m=1..12 match
  `results/laver_checks.json` exactly**; every count positive (existence holds).
  The auditor also cross-validated the two full-mask criteria (row-set vs period)
  against each other for m ≤ 8.
- Naive-mask failure confirmed: element `1` in `A_4` has 3 zero bits but period 4 (not 8).
- Period exponents of `1` match recorded values, m=1..8.
- `Aut(A_m)` trivial: brute force m=1..3, generator-forced enumeration m=4,5.

**Honesty of "on paper only" items (Law 4): PASS.** README's table marks multiplication,
converse translation, and countable-subalgebra remarks as Lean=no / paper=yes;
`MATHEMATICS.md` §6–7 presents them as paper arguments; §7 explicitly states the false
side claim ("a claim that every dense countable subalgebra is elementarily different
from `L` is false") and what survives. The parent REPORT's "Gap found" section matches.
No overclaiming found. One disclosure worth carrying into the PR (see Gate 7): the
kernel-checked `stored_row_one_four/five` in `Concrete.lean` use a `stored` function
**not proved equal** to the `laverMul` rows — they are illustrative only and support no
headline theorem (the general `laverMul_leftDistrib` covers all `m`); the parent REPORT
discloses this, the deliverable's comment could be sharper.

## Gate 6 — Security / Shell / CodeQL Pre-Check: PASS

- `reproduce.sh`: `set -eu`; quoted `cd "$(dirname "$0")"`; flag list is hardcoded
  literals (the unquoted `$flags` is intentional word-splitting of constants, no user
  input); no `eval`, `curl`, `wget`, `rm`, `sudo`, backticks, or temp files; `bash -n` OK.
  Pipeline failure semantics are safe (`cmp` is the last command in each pipe).
- `py/verify_laver.py`: stdlib only (`json`, `sys`); **no file I/O at all** (nothing to
  leave unclosed), no network, no subprocess, no `eval`/`exec`, no weak crypto, no
  path construction from input. No CodeQL Python/Actions alert patterns present.
- Minor (non-security) portability note carried to Gate 7: `reproduce.sh` invokes
  `lake env leanchecker`, which requires `leanchecker` on `PATH`.

## Gate 7 — PR-Readiness for `Foundation-0/math0` (`studies/laver-inverse-limit-second-order-arithmetic/`): PASS WITH FIXES

Target repo confirmed at `repos/math0` (origin `github.com/Foundation-0/math0`);
`studies/` exists; the study directory would be **new** in PR #101.

**Exact file list to copy (21 files, from `deliverable/`):**

```
README.md
MATHEMATICS.md
reproduce.sh
SHA256SUMS
lean/Audit.lean
lean/lakefile.toml
lean/lake-manifest.json
lean/lean-toolchain                 (keep = leanprover/lean4:v4.37.1)
lean/LaverInverseLimit.lean
lean/LaverInverseLimit/Absorb.lean
lean/LaverInverseLimit/Bound.lean
lean/LaverInverseLimit/Concrete.lean
lean/LaverInverseLimit/Definable.lean
lean/LaverInverseLimit/Limit.lean
lean/LaverInverseLimit/Partition.lean
lean/LaverInverseLimit/Row.lean
lean/LaverInverseLimit/Shift.lean
lean/LaverInverseLimit/Table.lean
py/verify_laver.py
results/axioms.txt
results/laver_checks.json
results/leanchecker.txt
```

**PR-copy fixes needed before shipping:**

1. **Add a study-local `.gitignore` containing `lean/.lake/` (and `__pycache__/`).**
   The math0 root `.gitignore` pattern `lean/.lake/` is root-anchored; `git check-ignore`
   confirms it does **not** cover `studies/<name>/lean/.lake/`. Without a local
   `.gitignore`, a build inside the study risks committing `.lake/` build artifacts.
2. **README "Reproduce" section**: mention that `reproduce.sh` also needs `leanchecker`
   on `PATH` (it invokes `lake env leanchecker`), or make the path configurable.
3. **`Concrete.lean` comment**: sharpen the doc comment on `stored_row_one_four/five`
   to state explicitly that `stored` is an illustrative re-implementation not proved
   equal to the `laverMul` rows (the parent REPORT already discloses this; the shipping
   file should too).
4. Keep `lean/lean-toolchain` at `leanprover/lean4:v4.37.1` (note: some existing studies
   pin v4.36.0; do not "normalize" this downgrade/upgrade — the axioms receipt and
   leanchecker replay were produced on 4.37.1).
5. Re-run `sha256sum` to regenerate `SHA256SUMS` if any file (e.g. README, Concrete.lean
   comment) is touched during PR copy, and re-record `results/` if output changes.

---

## Claim reconciliation (parent REPORT vs deliverable)

All REPORT claims checked against the deliverable hold: axiom profile, build receipt,
Python parity, idempotent classification, `Aut(A_m)` for m=1..5, period exponents of 1,
maximal-mask and partition tables (auditor reproduced every number independently),
the naive-mask gap, and the countable-subalgebra gap. The REPORT's computation table
matches `results/laver_checks.json` exactly. No discrepancy found.

## Auditor's additional spot predictions (all confirmed, see SOP-27 file)

- Period of `e_k` = `2^k` also holds for m = 9, 10, 11, 12 (all k).
- `Aut(A_6)` is trivial (generator-forced enumeration).

---

VERDICT: PASS_WITH_PR_COPY_FIXES
