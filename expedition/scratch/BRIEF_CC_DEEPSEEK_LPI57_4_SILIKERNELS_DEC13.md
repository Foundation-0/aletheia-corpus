# Assignment: Clean-Room Lagged-Epoch Ring-Buffer Doorbell & 0-ULP Argmax Guard
Working repo: `/tmp/work_lpi57_4_silikernels` (`Moissanite-Labs/silikernels`).
Create branch `feat/lagged-epoch-doorbell-gumbel-guard` off `HEAD` and place all new files cleanly inside a single self-contained top-level study directory `ring_doorbell_gumbel_guard/` (matching `exact16_freivalds_secded/` and `had16_avx512_rht/`; do NOT edit existing files or CI workflows).

## Scientific Core (Clean-Room Exact Operators)
Build and independently verify two clean-room kernel safety theorems + executable certificates:
1. **Lagged-Epoch Zero-Draft Ring-Buffer Doorbell (`R >= lag_max + 2`):**
   - Producer writes monotonically increasing epochs `e = 0, 1, 2, ...` into a ring buffer of capacity `R >= 2` at slot `e % R`. Consumer may lag by up to `lag_max` epochs (`0 <= head - c <= lag_max`), reading while the producer prepares `head + 1`.
   - Prove the sharp necessary and sufficient non-aliasing capacity theorem:
     - **Sufficiency (`R >= lag_max + 2`):** For all `head, c, R, lag_max : Nat` with `c <= head`, `head - c <= lag_max`, and `R >= lag_max + 2`, the next producer write slot `(head + 1) % R` is strictly disjoint from every active consumer slot `k % R` for `c <= k <= head` (`0` torn/aliased writes!).
     - **Sharpness / Minimal Counterexample (`R = lag_max + 1`):** Construct explicit witnesses showing that when `R = lag_max + 1`, `(head + 1) % R = c % R` at `head - c = lag_max`, causing an immediate slot collision / torn read!
   - Also verify monotonic doorbell progress & wrap-free 64-bit epoch visibility across a multi-step deterministic producer/consumer trace (`>= 1024` steps across multiple `(R, lag_max)` configs: valid configs yield `0` collisions, boundary `R = lag_max + 1` yields deterministic collision witness).
2. **Exact-Interval 0-ULP Gumbel-Max / Argmax Stability Guard:**
   - Model logits + Gumbel perturbations via exact rational brackets `[L_i, U_i]` (`int` / `fractions.Fraction` with denominator `D > 0`) for candidate tokens `i in 0..K-1`.
   - Prove that whenever a candidate `i*` satisfies strict rational margin `L_{i*} > U_j` for all `j != i*` (equivalently cleared-denominator integer inequality `num_L(i*) * den_U(j) > num_U(j) * den_L(i*)`), ANY rounding implementation (fused CUDA kernel, CPU reference, BF16/FP32 re-association) whose rounded value lies inside `[L_i, U_i]` MUST select the exact same `argmax = i*` (`0`-ULP winner flip!).
   - Construct an explicit **Negative Control / Rounding-Cliff Witness** in `binary32`/`binary64` (volatile float comparison ONLY inside the negative control — never serialized into exact arithmetic!) where a tight margin smaller than 1 ULP flips the winner between fused and unfused orderings, whereas our exact margin guard rejects uncertified near-ties (`margin <= eps_ulp`) and accepts all certified margins.

## Mandatory 4-Language Independent Verification
1. **Pure-`Init` Lean 4 Proofs (`ring_doorbell_gumbel_guard/lean/`):**
   - Match installed Lean (`lean --version`, expect `4.36.0`). Pure `Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `Classical.choice`).
   - Prove `>= 25` **genuinely universally quantified, non-tautological** theorems (STRICTLY ZERO hardcoded `9 = 9` or `rfl`-on-literals tautologies!): e.g. modular arithmetic non-aliasing `forall head c R lag_max`, exact sharpness witness `R = lag_max + 1 -> (c + lag_max + 1) % (lag_max + 1) = c % (lag_max + 1)`, ring-slot bijection on intervals of length `< R`, cleared-denominator rational interval argmax uniqueness & transitivity, and perturbation margin preservation.
   - Include `#print axioms <thm>` for EVERY theorem (every single one must report `[]` / no axioms).
   - Run `lake build` (`RC=0`) and `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, record peak RSS `<200 MiB`).
2. **Exact Python Oracle (`ring_doorbell_gumbel_guard/verify.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`, `hashlib`, `json`, `sys`); ZERO bare `assert`s (explicit `if not ...: raise RuntimeError(...)`); deterministic `certificate.json` + SHA-256.
   - Kill `>= 64` forged/mutated certificates across `>= 6` tamper classes (`0` false accepts).
   - Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Independent C11 Strict Verifier (`ring_doorbell_gumbel_guard/verify.c`):**
   - Independently recomputes ALL ring-buffer traces, modular non-aliasing checks, cleared-denominator `__int128` argmax margins (with explicit overflow checks), and mutant rejections directly from parsed inputs (ZERO hardcoded expected literals!).
   - Compile & pass BOTH `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` (report benchmark checks/s) AND `-std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic`. Output must be byte-identical to Python.
4. **End-to-End Script, Hygiene & PR Ship:**
   - Include `ring_doorbell_gumbel_guard/check.sh` and concise technical `ring_doorbell_gumbel_guard/README.md` (ZERO internal IDs like `LPI-*`/`EXP-*`/`SOP-*`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/model names, ZERO secrets).
   - Remove `.lake/`, compiled binaries, and `__pycache__` before commit (add `.lake/` to `.gitignore`).
   - Run `$HOME/.local/bin/aletheia audit-check ring_doorbell_gumbel_guard --safety-scan --include-host-hygiene --lean-audit --json` (`PASS`, `0` findings).
   - Commit cleanly on `feat/lagged-epoch-doorbell-gumbel-guard`, push to `origin`, and open a clean PR on `Moissanite-Labs/silikernels` via `gh pr create`.
   - Write a compact `<=28L` findings receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CC_DEEPSEEK_LPI57_4_SILIKERNELS_DEC13.md` with PR URL, HEAD SHA, Lean theorem count + RSS, C11 throughput, mutant count, key exact results, and CI status.
