# EXP-LPI58-3 Findings: `visual-taint-jacobian-nulls` (`Moissanite-Labs/transverse-interp`)

- **PR URL:** https://github.com/Moissanite-Labs/transverse-interp/pull/12 (`feat/visual-taint-jacobian-nulls` -> `main`)
- **HEAD SHA:** `84a1789390941693b4491e8dfd1611ccac91f363` (unsquashed follow-up commit over `2a7d244be20c86de0c092da7099788cf3d5a5ec3`)
- **CI Status:** **9/9 PASS** (`CodeQL`, `Analyze (python)`, `Analyze (actions)`, `hygiene-and-theory-python` 3.11/3.12/3.13, `empirical-arms-cpu-verify`, `paper-assets-verify`, `lean436-formal-kernel` `12m52s`)
- **Local Audits:** `./check.sh` PASS; `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --allow-project-import VisualTaint --scripts verify.py` PASS (`0` findings); `make test-hygiene` & `make test-theory` PASS

## Audit Hardenings Applied
- **Lean 4.36.0 (`lean/VisualTaint/*.lean`, `VerifyAxioms.lean`):** Deleted untracked `.lake/`; replaced all hardcoded-literal `rfl`/`decide` theorems with universally quantified pure-`Init` proofs: full interleaved taint non-interference (`run_strip_data_ctrl`, `run_cap_noninterference`), universal 1-token necessity witnesses (`broken_write_escalates`, `broken_guard_escalates`), arbitrary-length `List ZZ` Cauchy-Schwarz (`cs_list_le`), row/col/checkerboard 2x2 Nyquist annihilation + general 2x2 box L2 contraction (`box4_l2_contraction`), general seam-attenuation & radial-clip bounds, selective WHT sign-mask invariance (`energy_applySignMask`), arbitrary-size 4-patch shuffle conservation, and 2D WHT Parseval `64x` scaling (`energy_wht8_two_stage`).
- **Python (`verify.py`, `certificate.json`):** Fixed critical overwrite-before-audit bug (now strictly read-only default with symlink/duplicate-key/NaN rejection; `--write-cert` explicit); added interleaved NI check across all `1555` traces, strict reduced-fraction checks, full Lean manifest/toolchain/111-theorem audit, and aligned deterministic stdout.
- **C11 (`verify.c`):** Fixed array-size typos, missing overflow guards, incomplete Nyquist check, and stdout mismatch; added strict RFC-8259 integer-only JSON DOM parser, FIPS 180-4 SHA-256, overflow-checked `int64_t` + pure C11 128-bit Cauchy-Schwarz, independent recomputation from loaded `signal`/`router`, Lean audit, byte-identical stdout parity with `verify.py`, and `--bench` mode.
- **Docs & Runner (`README.md`, `check.sh`):** Rewrote `README.md` in `apros` prose with honest toy-operator scope limits (`0` internal IDs/host paths/AI names), fixed `CYA-GAP-03` (`rm -rf "${VAR:?}"`), added reproducible temp-dir `check.sh`.

## Verification Metrics
- **Lean:** `111/111` theorems report `[]` axioms (`0` Mathlib/`sorry`/`axiom`/`native_decide`/`Classical.choice`); cold `lake build` `RC=0` (`0` warnings); `leanchecker --fresh VisualTaint` `RC=0`, peak RSS `584,796 KiB` (`571.1 MiB`).
- **C11:** `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` throughput `18,045.2 passes/s` (`2000` passes / `3,110,000` taint sequences in `110.83 ms`, checksum `4209139`); `-O1 -g -fsanitize=address,undefined` `0` errors across clean & `16` negative tamper paths; byte-identical (`0 B` diff) to `verify.py` (`797 B`, stdout `sha256=5e8564735d45785bfe61d7b74fc3cde3f0451f9ed386517ca1113ebb31697d58`).
- **Python & Mutants:** `0` bare `assert`s; byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`; `461/461` forged certificate mutants killed (`0` false accepts, `18` tamper classes); canonical certificate `sha256=686dd61f3cb81df2458d4c7f3bc6e8b3522944cf0492c86dcd7fbd8ef4f5b255`.

## Key Exact Toy-Model Findings (`8x8` Grid, `||w||^2 = 178`, `0` Floats)
- **Defences:** Raw (`E=1024, L=416, sink=32, CS^2=182272`) -> 2x2 box (`128, 40, 8, 22784`, ratio `52/5`), seam attenuation (`544, 224, 32, 96832`, ratio `13/7`), radial clip `lambda=1/4` (`64, 104, 8, 11392`, ratio `4/1`).
- **Quotient-Safe Nulls:** Flat-gray confounds energy (`E=16 = 1/64 * 1024`, `L=5, sink=1`); odd-parity 2D WHT sign-flip (`L=0, sink=0`) & 4x4 patch-shuffle (`L=128, sink=0`) hold `E=1024` invariant (`sum X^2 = 65536 = 64 * 1024`).
- **Taint Automaton:** Exhaustive `1555` sequences (`len <= 4`): `data_only_delta_cap_max=0`, `interleaved_ni=ok`, `fidelity=ok`, minimal 1-token witnesses `0->1` for broken write isolation and broken guard independence.
- **Scope / Cleanup:** Exact finite toy operators only (not live VLM weights/routers); `/tmp/work_lpi58_3_transverse` deleted post-push.
