# AUDIT FLASH — Blinded 7-Gate Verdict

VERDICT: PASS_WITH_PR_COPY_FIXES

| Gate | Name | Result | Notes |
|---|---|---|---|
| 1 | Hygiene, Privacy & apros | PASS_WITH_FIXES | apros 0/0; no `/home/` paths or secrets in SHA256SUMS files; **internal ID `V24`/`opus56_v24` present in 10 PR-facing files**; third-party vendor names in NOTICE/LICENSE |
| 2 | SHA256SUMS Integrity | PASS | 54/54 OK; no binary/`.o`/`__pycache__`; 8 untracked meta-files (PROMPT*, *.log, REPORT.md, SHA256SUMS itself) |
| 3 | Lean 4.37.1 Fresh + Axioms | PASS | `lake build --wfail` 13 jobs OK; `leanchecker --fresh -v V24` exit 0; 0 sorry/admit/axiom/native_decide/unsafe/Mathlib; axioms = `[propext, Classical.choice, Quot.sound]` only |
| 4 | Python R4 Parity & Zero Bare Asserts | PASS | 0 bare asserts (AST scan, 8 files); `r36_n17.py`, `verify_mu.py jac`, `cayley_verify.py Z17`, `toy_small.py` all reproduce under `-I -B`, `-I -O -B`, `-I -B -W error` |
| 5 | C++ Build & CodeQL Pre-Check | PASS_WITH_FIXES | All 5 compile (`-O3 -Wall -Wextra`); **4/5 fail `-Werror`** (unused var/param, misleading indentation); **3 CodeQL `cpp/int-overflow` candidate lines**; **1 potential buffer overflow** in `mu2.cpp` |
| 6 | Math & Novelty Honesty (Law 4) | PASS | Lean proofs verified; both `mu=2` witnesses (`c3` mode 2, `optf445` mode 1) independently re-verified mod 4; N0/N1/N2 tags and open caveats (D21 C++-only, f444 dim-2 unverified, `mu_i ≥ 3` open) all accurately stated |
| 7 | PR-Readiness for `Foundation-0/math0` | FIXES_REQUIRED | See remediation list below |

---

## Gate 1 — Hygiene, Privacy & apros

**apros gate:** `python3 -I -B verify_apros_gate.py README.md --dupes --strict` → `PASS`, 0 failures, 0 warnings.

**`/home/<user>` paths in SHA256SUMS-listed files:** None found.

**Secrets/credentials:** None found.

**Internal IDs in PR-facing (SHA256SUMS-listed) files — MUST FIX before PR:**

| File | ID found | Location |
|---|---|---|
| `lean/lakefile.toml` | `opus56_v24`, `V24` | lines 1, 3, 10 (`name`, `defaultTargets`, `lean_lib.name`) |
| `lean/lake-manifest.json` | `opus56_v24` | line 4 (`"name"`) |
| `lean/V24.lean` | `V24` | lines 1–4 (imports) |
| `lean/V24/ParityDeficit.lean` | `V24` | lines 19, 286 (`namespace V24.Parity`) |
| `lean/V24/R36Witness.lean` | `V24` | lines 5, 11, 13, 14, 106 |
| `lean/V24/LiftingCore.lean` | `V24` | lines 20, 493 (`namespace V24.Lifting`) |
| `lean/V24/LiftingToy.lean` | `V24` | lines 2, 12, 14, 15, 87 |
| `lean/PrintAxioms.lean.txt` | `V24` | throughout (15 `#print axioms V24.*` lines) |
| `trackA/gen_r36_lean.py` | `V24` | lines 1, 30, 36, 38, 39, 131, 133 |
| `README.md` | `V24` | line 38 (`lake env leanchecker --fresh -v V24`) |

**Third-party names in license files (SHA256SUMS-listed):**
- `trackB/seeds/NOTICE`: mentions "DeepMind Technologies Limited", "alphatensor", "viftode4", "Dumas, Pernet, Sedoglavic, Stapleton and Tichavský", "Kauers and Moosbauer", and references a `PORTAL_EXCAVATION.md` that **does not exist** in the tree (dangling reference).
- `trackB/seeds/LICENSE.flips`: GPL-3.0 full text (copyleft — needs legal review before PR).
- `trackB/seeds/LICENSE.paths`: MIT, "Copyright (c) 2026 Andrew Perminov".

These are third-party attribution/license files, not first-party internal IDs. They are
legally required attributions but the GPL-3.0 copyleft and the dangling `PORTAL_EXCAVATION.md`
reference need resolution before shipping.

## Gate 2 — SHA256SUMS Integrity

`sha256sum -c SHA256SUMS` → **54/54 OK**.

**Untracked files on disk (not in SHA256SUMS):** 8 files, all meta/audit artifacts:
`FLASH_AUDIT_OPUS56_V24.log`, `OPUS56_V24_RAMSEY_FMM.log`, `OPUS56_V24_REPORT.md`,
`OPUS56_V24_RESUME_FINISH.log`, `PROMPT_FLASH_AUDIT_OPUS56_V24.md`,
`PROMPT_OPUS56_V24_RAMSEY_FMM_PURE_MATH.md`, `PROMPT_OPUS56_V24_RESUME_FINISH.md`, `SHA256SUMS`.

**Binary/`.o`/`__pycache__`:** None found. All files are text (ASCII/UTF-8/JSON/source).

## Gate 3 — Lean 4.37.1 Fresh Verification & Axiom Audit

- `lake build --wfail`: **13 jobs, success** (reproduced fresh).
- `lake env leanchecker --fresh -v V24`: **exit 0** (reproduced fresh).
- `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/Mathlib imports: **0 code hits** (one
  comment line mentions "no Mathlib" — not a code hit).
- `lake-manifest.json` packages: `[]` (empty, Init-only confirmed).
- `#print axioms` on 15 headline theorems (from `PrintAxioms.lean.txt` and
  `leanchecker_fresh.log`): all depend only on `[propext, Classical.choice, Quot.sound]`.
  No `sorryAx`, no `Lean.ofReduceBool`.

## Gate 4 — Python R4 Parity & Zero Bare Asserts

- **AST bare-assert scan** (8 `.py` files): **0 bare asserts**. All checks use explicit
  `raise SystemExit`.
- **Reproduced under `-I -B`:**
  - `r36_n17.py`: 256 circulants, 0 feasible (219 triangle, 37 indep6); witness 42 edges,
    degrees `5^16 4^1`, 0 triangles, 0 independent 6-sets. **Matches report.**
  - `verify_mu.py jac seeds/c3.fac`: dims (16,16,16), R 47, rankJ 2117, leftkernel 1979,
    `b_in_imJ False`. **Matches report.**
  - `verify_mu.py jac seeds/f444.fac`: same rankJ/leftkernel. **Matches.**
  - `verify_mu.py jac seeds/optf445.fac`: dims (16,20,20), R 60, rankJ 3158, leftkernel 3242.
    **Matches report.**
  - `cayley_verify.py "17:Z17" 3 6`: 256/256 leaves, 0 feasible. **Matches log.**
  - `toy_small.py`: reproduces the Lean toy instance (terms, T, beta0, certs 15/48/15/255).
- **Parity under `-I -O -B` and `-I -B -W error`:** identical outputs. (`-W error` emits
  `ResourceWarning` for unclosed files on stderr but exit code 0 — cosmetic, not a failure.)

## Gate 5 — C++ Build & CodeQL `cpp/int-overflow` Pre-Check

**Build results (`g++ -O3 -Wall -Wextra -std=c++17`):**

| File | `-Werror` | Without `-Werror` |
|---|---|---|
| `trackA/hverify.cpp` | OK | OK |
| `trackA/hsym.cpp` | **FAIL** (unused `napex`, line 85) | OK |
| `trackA/cayley.cpp` | **FAIL** (unused `argc`, line 28) | OK |
| `trackB/mu.cpp` | **FAIL** (misleading indentation line 142; unused `rho` line 130) | OK |
| `trackB/mu2.cpp` | **FAIL** (same as mu.cpp) | OK |

All 5 compile and link successfully without `-Werror`. Test binaries removed from `/tmp`.

**CodeQL `cpp/int-overflow` candidate lines:**

| File | Line | Code | Risk |
|---|---|---|---|
| `trackB/mu.cpp` | 43 | `NT = A * B * Cc;` (int×int×int) | Signed int multiplication; safe for current inputs (max 6400) but CodeQL will flag the pattern |
| `trackB/mu2.cpp` | 43 | `NT = A * B * Cc;` (same) | Same |
| `trackA/cayley.cpp` | 10 | `r \|= 1ULL << T[x][y];` | Shift by `int` value; safe for n≤43 but CodeQL may flag shift-width |
| `trackA/cayley.cpp` | 33 | `(1ULL << x) \| (1ULL << inv[x])` | Same shift-width pattern |

**Potential buffer overflow (not int-overflow but critical):**
- `trackB/mu2.cpp` lines 295, 321, 324: `u64 v[16]` and `u64 sg[16]` are fixed-size
  buffers holding `PW = KP/64` words. If `KP > 1024`, these overflow. The `pairs` function
  takes `KP` from `argv[4]` with no bounds check. **Must add a guard `if (KP > 1024) exit`.**

**Already fixed (prior session):** `idx()` in mu.cpp/mu2.cpp uses `size_t` widening;
`nvars` at line 216 uses `size_t` multiplication before cast. Confirmed correct.

## Gate 6 — Mathematical & Novelty Honesty (Law 4)

**Lean proof verification (independent read):**
- `lift_expand`: correct — inductively applies `triple_expand` per term, sums via `LS_cons`.
- `coset_reduction`: correct — from `lift_expand` and the hypotheses, `omega` closes the
  divisibility goal. The witness `-(quadL P i j k)` is valid.
- `dual_certificate_excludes`: correct — pairs `lambda` against the coset representative
  and the flat1 sum; uses `pair_jac_even` (kernel condition) and `pair_flat1_even`
  (annihilation condition) to derive a contradiction with `odd`.
- `lifting_lower_bound_mode1/2/3`: correct — mode 1 chains `coset_reduction` →
  `dual_certificate_excludes`; modes 2/3 reduce to mode 1 via `Term.sw12`/`sw13` with
  `evenIdx12/13` remapping, all lemmas proved.
- `ParityDeficit` (`handshake_uniform`, `parity_deficit_not_regular`, `deficient_count_bounds`,
  `regular_odd_order_even_degree`, `r36_n17_extremal_not_regular`, `r36_n17_regular_le_34`,
  `r3k_regular_gap`): all proofs are elementary double-counting + `omega` arithmetic.
  Read line-by-line; no gaps.

**Mod-4 witness re-verification (independent, via `verify_mu.py echeck`):**
- `c3` mode 2: E in b+imJ (True), flattening ranks [6,2,7], explicit integer decomposition
  with 47 lifted + **12 extra** even-factor terms = T mod 4: **True**. Matches report.
- `optf445` mode 1: E in b+imJ (True), flattening ranks [2,7,8], explicit integer
  decomposition with 60 lifted + **9 extra** even-factor terms = T mod 4: **True**. Matches report.

**Law-4 novelty tags — verified accurate:**
- `N0` (re-verification): R(4,4,4;3)≥102, R(6,6;5)≥87 witness audits, abelian Cayley
  exclusions, R(3,6) n=17 graph — all correctly tagged as known-material re-verification.
- `N1` (new exact computation): non-abelian order-42 and F39 Cayley exclusions, full mu
  table with 21 independently checked mod-4 witnesses, mu=2 exactly for c3/optf445 —
  all reproduced in this audit.
- `N2` (new theorem + formalisation): General Rank-Deficit Lifting Lower Bound with dual
  criterion, Init-only Lean, 0 custom axioms — **provisional** (prior-art search not done),
  correctly labeled.

**Open caveats — verified present and accurate:**
- D21 C++-only (Python recheck exceeded 120s): confirmed in `cayley_verify.log` ("Terminated").
- f444 dim-2 feasible (p1=16, p2=2184) unverified: confirmed in `mu2_f444_mode1.out`;
  no E_hex written; table correctly keeps [2,3].
- `mu_i ≥ 3` open on 14/15 4×4 modes: confirmed; no table entry claims ≥3.
- f444 dual-certificate stream unverified (time cap): confirmed in report Section 0.

## Gate 7 — PR-Readiness Remediation List for `Foundation-0/math0/studies/ramsey-and-mod4-lifting-bounds/`

### Must fix before PR (blocking):

1. **Rename Lean namespace `V24` → neutral name** (e.g. `RamseyMod4` or `LiftingBounds`)
   in: `lean/V24.lean`, `lean/V24/*.lean` (4 files), `lean/lakefile.toml`,
   `lean/lake-manifest.json`, `lean/PrintAxioms.lean.txt`, `trackA/gen_r36_lean.py`,
   `README.md`. Update all imports, namespaces, and the `lakefile.toml` `lean_lib.name`.

2. **Rename lake package `opus56_v24` → neutral name** in `lean/lakefile.toml` (line 1)
   and `lean/lake-manifest.json` (line 4).

3. **Fix C++ `-Werror` failures** (required for 1st-run CI GREEN):
   - `trackA/hsym.cpp:85`: remove or use `napex` variable.
   - `trackA/cayley.cpp:28`: add `(void)argc;` or remove parameter name.
   - `trackB/mu.cpp:142` and `trackB/mu2.cpp:142`: split `if (sel < 0) continue; swap(...)`
     onto two lines.
   - `trackB/mu.cpp:130` and `trackB/mu2.cpp:130`: add `(void)rho;` or remove parameter.

4. **Fix CodeQL `cpp/int-overflow` candidates:**
   - `trackB/mu.cpp:43` and `trackB/mu2.cpp:43`: widen `NT = A * B * Cc` to
     `NT = (int)((size_t)A * (size_t)B * (size_t)Cc);`.
   - `trackA/cayley.cpp:10,33`: add explicit bounds check or cast shift amount.

5. **Fix `mu2.cpp` buffer overflow risk:** add `if (KP > 1024) { fprintf(stderr, "KP too large\n"); exit(2); }`
   at the top of `pairs()` (the `u64 v[16]` / `u64 sg[16]` buffers hold at most 16 words = 1024 bits).

6. **Resolve third-party license issues:**
   - `trackB/seeds/LICENSE.flips` is **GPL-3.0** (copyleft). Confirm the target repo
     `Foundation-0/math0` accepts GPL-3.0 content, or replace the flips-derived seeds with
     clean-room alternatives.
   - `trackB/seeds/NOTICE` references `PORTAL_EXCAVATION.md` which **does not exist** in
     the tree. Either add the file or remove the reference.

7. **Regenerate `SHA256SUMS`** after all renames/fixes above.

### Should fix (non-blocking):

8. Add `PORTAL_EXCAVATION.md` or scrub the reference from `NOTICE`.
9. The `-W error` Python runs emit `ResourceWarning` for unclosed files — cosmetic;
   consider using `with open(...)` context managers.
10. Consider adding the 8 untracked meta-files (PROMPT*, logs, REPORT.md) to a `.gitignore`
    or removing them from the PR branch.

### Verified clean (no action needed):

- apros gate: 0/0.
- No `/home/` paths, no secrets, no model/vendor/CLI names in first-party prose.
- Lean: 0 sorry/axiom/native_decide/Mathlib; axioms within `[propext, Classical.choice, Quot.sound]`.
- Python: 0 bare asserts; all checks reproduce across flag combinations.
- Both mu=2 mod-4 witnesses independently re-verified.
- All Law-4 novelty tags and open caveats accurately stated.
