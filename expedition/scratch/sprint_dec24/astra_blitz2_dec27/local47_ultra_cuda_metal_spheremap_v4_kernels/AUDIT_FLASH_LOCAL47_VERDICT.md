# AUDIT FLASH — local47 deliverable (independent blinded adversarial audit)

Source tree untouched (post-audit `sha256sum -c` at origin: 44/44 OK). All execution in an isolated copy under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/local47_audit/` with `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`. No GPU execution; nvcc compile-only. Isolated copy cleaned up afterwards.

## Gate 1 — Manifest & File Integrity: PASS
`sha256sum -c`: 44/44 OK; 45 files on disk = 44 listed + SHA256SUMS, exact 1:1 match, zero unlisted. Zero `.o`/`__pycache__`/`.pyc`/ELF binaries. Case-insensitive leak scan (`sprint_dec|local4[0-9]|local5[0-9]|lpi-|exp-q|sop-|cs-|track s|/home/|\.html|co-authored-by`): ZERO matches.

## Gate 2 — Clean Rebuild & Exact Numerical Replay: PASS
`reproduce.sh` exit 0. g++ 16.2.1 C++17 `-O3` and ASan/UBSan (`-fno-sanitize-recover=all`) both exit 0. Projection: 1028 cases, 110,593 outputs, 0 bit mismatches, max fp64 rel L2 6.51e-07; attention: 300 cases, max abs 2.98e-08, 3038 early + 277 full labels agree. `banks.csv` and `roofline.csv` replay byte-identical. nvcc 13.4 compile-only sm_86 + sm_90 exit 0 (cubin + object; SASS LDGSTS/SHFL.IDX/FFMA spot-check pass). Python under `-I -B`, `-I -O -B`, `-I -B -W error`: all scripts pass, CSV byte-identical in all three modes.

## Gate 3 — Adversarial Tamper & Negative Tests: PASS
Zero bare `assert` (only unittest `self.assert*`, which survive `-O`, plus 3 `static_assert`); failures are explicit throws / non-zero exits. Built-in negatives verified live: 6368 single-bit + 47 malformed + 15 invalid rejected; 7 corrupt peer fixtures rejected; 4/4 Lean proof mutations rejected; 9/9 invalid attention inputs rejected. My mutation A: single bit flip mid-payload `lut3/raw` → C++ replay aborts exit 134 (`std::runtime_error`). Caveat: Python `check()` is shape/range-only and accepts payload flips; detection happens at the replay layer. My mutation B: exponent bias 24→23 at `src/cpp/projection.hpp:70` → test exit 1, "FP64 relative error".

## Gate 4 — Lean 4.37.1 Fresh Replay & Axiom Audit: PASS
Toolchain v4.37.1 confirmed; single `import Init`, zero Mathlib. `lake build --wfail` exit 0; `leanchecker --fresh -v Certified` exit 0. Exactly 43 theorems; all 43 `#print axioms` → "does not depend on any axioms" (not even propext/choice/Quot.sound). Zero sorry/admit/axiom/unsafe/native_decide/implemented_by.

## Gate 5 — Claims Honesty (Law 4): PASS
README discloses: neither device ran; Metal compiler unavailable; CPU replay cannot test barriers/matrix units/compiler rounding; bank counts from simulation not hardware; roofline figures are estimates; no bound on code-choice error; weight fitting out of scope. All README numbers match my reproduced log; bank-wave arithmetic (11,136/38,512/522,000) independently re-derived from banks.csv. Fixtures synthetic, no model weights. No overstated claim found.

## Gate 6 — Prose & Privacy (apros): PASS
All 3 `.md` files pass `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings. Deviation: script was not at `~/.agents/skills/apros/scripts/`; used `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`.

## Gate 7 — CodeQL int-overflow Pre-Check: FAIL
CodeQL CLI not installed; findings from manual pattern review (not confirmed by an actual CodeQL run). Production `src/` is CLEAN (consistent cast-before-multiply). Credible hazard sites in `tests/` (uint32 arithmetic implicitly widened to `size_t`/`ptrdiff_t`): `tests/metal_cpu.cpp:131` `p[4]*rows*cols/64`, `:136` `batch*cols`, `:138` `batch*rows`, `:182-184,188` `n*d`, `:187` `14*n` → `load(..., size_t)` (file-controlled uint32, highest confidence), `:190` `vector<float> y(n*d)`; `tests/benchmark.hpp:17` `x(batch*cols)`, `:24` `(t*experts+route[t])*rows`; `tests/lanes.cpp:22` `4*((base+row)*pitch+t*width+c)`, `:33` `a.meta[(base+row)*ng+k]`; `src/cuda/projection.cuh` fetch(): `t*width+col` in a `size_t` expression (lower confidence). `tests/projection.cpp` lookalikes are `rng%`-bounded — likely suppressed by range analysis.

## OVERALL VERDICT: FAIL (6/7)
Blocker: Gate 7 — potential `cpp/int-overflow` hazards in `tests/` (prime sites `tests/metal_cpu.cpp:131,136,138,182-188,190`; `tests/benchmark.hpp:17,24`; `tests/lanes.cpp:22,33`). Fix by casting before multiply (e.g. `std::size_t(batch) * cols`) and re-run CodeQL. Gates 1-6 pass cleanly: the deliverable is reproducible, honest, tamper-evident, and proof-sound.
