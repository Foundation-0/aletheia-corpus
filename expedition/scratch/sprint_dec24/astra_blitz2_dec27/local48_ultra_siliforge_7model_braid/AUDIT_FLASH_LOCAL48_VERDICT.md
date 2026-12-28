# AUDIT FLASH — LOCAL48 — SiliForge v1 (independent blinded adversarial audit)

Isolated copy only (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, zero GPU/downloads); copy destroyed after audit; source tree re-verified pristine (47/47 OK, no `__pycache__`).

## Gate 1 — Manifest & File Integrity: PASS
`sha256sum -c`: 47/47 OK; 48 files on disk = 47 listed + SHA256SUMS itself (sole, unavoidable self-reference exception; no other unlisted files). Zero `__pycache__`/`*.pyc`/`*.o`/ELF (`forge` is a 162-byte bash script). Case-insensitive leak scan (sprint_dec|local4x|local5x|lpi-|exp-q|sop-|cs-|track s|/home/|.html|co-authored-by): ZERO matches in all 48 files.

## Gate 2 — Clean Rebuild & Exact Replay: PASS
Fresh `reproduce.sh` in isolation: EXIT=0, "All CPU checks passed". `-O3` and ASan/UBSan builds compile clean under `-Wall -Wextra -Werror -ffp-contract=off`; both binaries match NumPy on all 61,440 records (10 seeds x 6 lengths x 32 queries x 2 guards x 16 masks). 25/25 tests pass; regenerated matrix.csv/trials.csv/matrix.json byte-identical (`cmp`), manifests `diff -r` clean, footprints.csv `cmp` clean. Fresh numbers confirm every claim: 4,732/30,720 naive vs 0/30,720 guarded flips; ABCD 998/1,920 naive vs 0/1,920 guarded; guarded graph errors 0 (1,920/1,920 destinations on ABCD); 42/42 plans fit (RTX 3080 budget = exactly 7.2 GiB, M1 Max = 52 GiB; tightest free 681,612 B, matching README). R4 parity: 25/25 tests OK under `-I -B`, `-I -O -B`, `-I -B -W error` (with `BRAID_BINARIES` set); zero bare asserts, so `-O` stripping changes nothing.

## Gate 3 — Adversarial Tamper & Negative Tests: PASS
Zero bare `assert` (only unittest `self.assert*` methods; C++ uses a throwing `check()`). Destructive interference genuinely fires with guards off (naive flips up to 998/arm, 5 paired early clashes; every guarded arm zero). Independent tampers, all detected with explicit non-zero failure: (a) 1-byte manifest flip -> `sha256sum -c` FAILED, exit 1; (b) 1-byte source flip -> FAILED, exit 1; (c) guard neutered (`require_margin` -> `if False`) -> test suite FAILED, exit 1; (d) 1-byte fixture corruption -> native binary exit 2 (CRC check).

## Gate 4 — Lean 4.37.1 Fresh Replay & Axiom Audit: PASS
Toolchain v4.37.1 confirmed; `lake build --wfail` exit 0 and `leanchecker --fresh -v SiliForge` exit 0, each run twice (inside reproduce.sh and directly by me in a fresh copy). `import Init` only; lake-manifest packages [] (zero Mathlib); zero `sorry|admit|axiom|unsafe|native_decide`; exactly 32 theorems; my own `#print axioms` probe: 32/32 "does not depend on any axioms" — zero kernel axioms, stronger than the required propext/choice/Quot.sound allowance.

## Gate 5 — Mathematical & Claims Honesty: PASS
README: "Real checkpoint quality, peak device memory and elapsed inference time remain unmeasured"; "synthetic study"; layouts and sensitivities labeled assumptions. Report labels 2.9853x "modelled speedup", states "No throughput advantage ... has been measured", and discloses that guard bounds require reference projections and that injected-fault frequency "gives no estimate of its prevalence in deployed systems". Runbook: converter "never fetches a checkpoint"; exporter and device kernels "remain integration work". No overstatement found.

## Gate 6 — Prose & Privacy Gate (apros): PASS (environmental caveat)
The mandated path `~/.agents/skills/apros/scripts/verify_apros_gate.py` does NOT exist on this machine; the script lives at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py` (the same script the deliverable's own verification.txt cites). Ran it `--dupes --strict` on all 3 `.md` files: PASS, 0 failures, 0 warnings each. Caveat is environmental, not a deliverable defect.

## Gate 7 — Ship-Readiness & CodeQL Pre-Check: PASS (one advisory)
Advisory pattern-match (provably safe, but may trip default `cpp/int-overflow` on the first PR run because the bound is enforced via user-defined `check()`, which CodeQL may not model as a constraint): `src/cpp/braid.cpp:44` (`const int size = n*66+...`), `:47` (`count>size*8 && count<size*8+11000`), `:53` (`memcpy(...,size*8)` — int*int implicitly widened to size_t), `:54` (`frame.data()+size*8`). Safety proof: `n<=2048` enforced at braid.cpp:41 => size <= 152,928 => size*8 <= 1,223,424 << INT32_MAX; recommend explicit `size_t` casts to silence the query. `packed.hpp` uses unsigned arithmetic throughout (`rows*cols`:156, `groups`:152, `64*i+j`:182/185, `i*8*bits`:163) with checked bounds (rows,cols <= 4096) — outside signed int-overflow scope; no other hazards found.

## OVERALL VERDICT: PASS (7/7)

Blockers: none. Non-blocking advisories: (1) Gate 6 script-path discrepancy is environmental (mandated path missing on this machine; substitute used and disclosed); (2) Gate 7 CodeQL advisory at `src/cpp/braid.cpp:44,47,53,54` — provably safe int arithmetic widened to `size_t`; consider explicit casts so the downstream PR passes CodeQL on the first run.
