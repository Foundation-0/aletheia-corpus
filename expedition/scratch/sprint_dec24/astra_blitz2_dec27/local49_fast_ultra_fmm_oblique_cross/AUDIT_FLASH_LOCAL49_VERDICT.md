# Blinded Independent Audit — FMM Oblique & Fast Matrix Multiplication Deliverable

Method: source tree read-only; all execution in a disposable copy in the audit workspace; `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`; no GPU, no network, no external-repo replays, no sleeps.

## 1. Manifest & File Integrity — PASS
- `sha256sum -c SHA256SUMS` in the source tree: **166/166 OK**, zero failures. Disk holds 167 files = 166 manifest entries + `SHA256SUMS` itself; zero extra/unverified files; zero `__pycache__`/`.pyc`/`.o`/binaries.
- Case-insensitive forbidden-pattern grep over all staged files (including inside `.gz`): exactly **one** match — `seeds/LICENSE.flips:674` (`.html` URL inside third-party GNU license boilerplate; benign). No `/home/`, sprint, localNN, `lpi-`, `exp-q`, `sop-`, `cs-`, `track s`, or co-authored-by leaks anywhere.

## 2. Clean Rebuild & Exact Identity — PASS
- Full `reproduce.sh` (default mode; its only flag is `--arithmetic`, no network flag exists) in the audit copy: hash check, `basis.cpp` (62,852 coefficient checks), `exact.py`, `summary.py`, `portal_binary`, `oblique.sh`, `search.sh` ("33 intermediate schedules verified"; both reduced entries reproduced byte-exact), `lift.sh` ("21 Jacobian checks, 43 mutations rejected"), `proofs.sh` — all clean, outputs byte-identical to committed `results/`.
- All 8 improvements confirmed live: sym32 Z **126** sums; fsym F2 **118** XORs; sym30 dyadic **157**; skew22 rank 22 height **1**; binary 4x4x5 rank 60: **206** XORs; 2x6x8: **301**; 3x8x8: **485**; oblique 9x11x11 max denom **16** (max |numerator| 16; 1,185,921 exact checks).
- **58/58** oblique identities (witness CSV + live recount); **7/7** mod-4 `noLift` obstructions in `Lifting.lean`.
- Verifiers re-run under `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0 with byte-identical outputs.
- Skipped per no-external-replay rule: `tests/portal.sh`, `tests/patches.sh` (require external GitHub checkouts) — the 117-schedule portal comparison was not re-run; the 2 staged reduced entries + 33 intermediates were re-verified locally and the portal CSVs hash-verified.

## 3. Adversarial Tamper & Negative Tests — FAIL
- `tests/*.py`: zero asserts; verifiers use explicit `check()`→`raise`.
- `src/*.py`: **19 bare asserts** — `strip.py` lines 19,25,28,36,42,48,54,69,78,83,86,97 (12); `identities.py` lines 10,16,27,31,36 (5); `reduced.py` lines 37,50 (2). The strict "zero bare asserts in tests/ **and** src/" criterion is unmet.
- Mitigation proven live: single-wire tamper in `circuits/sym32.slp` (gate row `11 3 1`→`11 4 1`) makes `exact.py` exit 1 (`ValueError: circuit or coefficient mismatch`) and the independent `basis.cpp` abort (`runtime_error: invalid circuit or tensor`); header tamper caught at parse level. All verifiers pass byte-identically under `-O`, so no check is assert-dependent — no vacuous passes.

## 4. Lean 4.37.1 Fresh Replay & Axiom Audit — PASS
- Toolchain v4.37.1 confirmed live; `lake build --wfail` clean (17 jobs, run twice independently, zero warnings).
- `leanchecker --fresh -v`: **all 4 modules checked** (Identities, Rectangles, Lifting, Oblique), exit 0.
- **90 theorems** (9+12+34+35); 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`; imports = `import Init` only (zero Mathlib); `#print axioms` shows only the standard triad (propext, Classical.choice, Quot.sound).

## 5. Mathematical & Claims Honesty — PASS
- README cites upstream Issue #37 by URL, states its files were unavailable for checking, records all 31 claims in `results/portal_issue37.csv`, and disclaims global minima ("No count here establishes a global minimum"; "found no lower rank for these nine formats"; oblique 20 products "still exceed the known 15"; the 172-op square honestly noted as worse than existing 169/166). Every headline count matches live verifier output; `MATHEMATICS.md` derivations match the code.

## 6. Prose & Privacy Gate — PASS
- `verify_apros_gate.py --dupes --strict` on all 3 markdown files (README.md, MATHEMATICS.md, PORTAL_EXCAVATION.md): each **PASS, 0 failures, 0 warnings**.

## 7. Ship-Readiness, CodeQL Pre-Check & Target Repo — FAIL
- C/C++ (6 `src/*.cpp` + `maps.hpp` + `tests/basis.cpp`): no realistic `cpp/int-overflow` hazard — `portal.cpp` uses int64 with explicit overflow guards and input bounds; `lift.cpp` int products guarded by `a*b*c<=6400`; all compile `-Wall -Wextra -Werror` clean.
- Canonical target repo `Foundation-0/math0` is confirmed at expedition level but is named **nowhere** in the deliverable or its receipt.
- The two staged upstream reader fixes (`peer_contributions/sparse_reader.patch`, `rational_parity.patch`; `results/readers.txt` shows 8 sparse + 5 parity failures before, all green after) are **not logged** in `cartography/UPSTREAM_PR_QUEUE.md` (0 matches in 1051 lines) despite that queue's rule that staged items be logged immediately — they should be entered as STAGED awaiting PI approval before ship.

## OVERALL VERDICT: FAIL (5/7)
