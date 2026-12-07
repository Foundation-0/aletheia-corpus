# External 3-Family Pre-PR Audit: `Moissanite-Labs/silisense` `PR #1` (`AUDIT-SILISENSE-PR1-EXT`)

- **Audit Date (UTC):** 2026-11-26
- **Audited Repository & Branch:** `silisense` (`feat/razor-30khz-ber-canary-and-krein-holonomy @ 4894a0aaf9b72e15dddbb283aa80c4e1701b6045`, off `origin/main @ b549354396a8`, `5` files `+2,038` insertions, `DCO=1`, `git merge-tree --write-tree origin/main HEAD` `RC=0`, `0` pushes)
- **External Verifier Cohort (`SOP-11` Zero-Model-Pollution Prompts Used Throughout):**
  1. **Anthropic Claude (`claude 2.1.332`, `--permission-mode dontAsk --effort medium --max-turns 14`):** Full code, math, ABI, license, and README audit (`5,980 B`, `CLAUDE_RC=0`) -> **`NEEDS_FIX`**
  2. **Mistral Vibe (`vibe 3.1.4`, `--model zai-glm-5-3`, unified session `644f5163-33a6-c3b6-a9b3-d99834476376`):** Adversarial trust-boundary, R1–R5 refusal-site, cross-repo parity, and zero-sensor-open red-team (`9,396 B`, `VIBE_RC=0`) -> **`NEEDS_FIX`**
  3. **xAI Grok (`grok 1.0.92`, `-m grok-4.7-build-fast --reasoning-effort low`):** C11 / C++17 / CUDA ABI, struct layout, UBSan, and PTX engineering audit (`4,025 B`, `GROK_RC=0`) -> **`NEEDS_FIX`**
- **Overall Pre-PR Push Verdict:** **`NEEDS_FIX`** (`4` reproducible Blocking defects across runtime overflow, hysteresis latch bypass, mapping/type refusal gaps, and C11/C++17 atomic UB + stale `README` facts — while the mathematical SECDED/Krein core, `17/17` suite, `91/91` mutation kill, zero sensor opens, and `864/864` cross-repo SHA parity all hold)

---

## 1. Blocking Findings (`NEEDS_FIX` Before Pushing `Moissanite-Labs/silisense` `PR #1`)

1. **`B1` (CRITICAL Runtime Crash — `claude` catch, independently reproduced live): Exact-`Fraction` EWMA Denominator Overflows `4,300`-Digit `int->str` Limit at Epoch `2,856` (`~24.4s` @ `30 kHz`) (`silisense/razor.py:980`, `:912`, `:90`)**
   - In `step_epoch()`, `self.ewma_ber_q = (Fraction(1) - self.ewma_alpha_q) * self.ewma_ber_q + self.ewma_alpha_q * rate_q` multiplies the exact rational denominator by `32` (`5` bits/epoch) on every clean epoch after any `sec_delta > 0` without quantization.
   - **Live Reproducer:** Running `step_epoch()` with `sec_count_u32 = 1` from `epoch = 1` crashes inside `_frac_str(self.ewma_ber_q)` at **Epoch `2,856`** (`730,880` tokens = `24.4 s` at `30 kHz`) with **`ValueError: Exceeds the limit (4300 digits) for integer string conversion`**! Step cost also grows superlinearly.
   - **Fix:** Quantize `ewma_ber_q` deterministically onto the ABI's `Q16` fixed-point grid (`ewma_ber_q16_u32` in `razor_abi_4byte_sys.h:55`, or `Fraction(floor(x * 65536), 65536)` / fixed power-of-2 grid), and add a `>3,000`-epoch stress test in `tests/test_razor_r5.py`.

2. **`B2` (HIGH Safety-State Escape — converged `claude` & `zai-glm-5-3`, reproduced live): `step()` Bypasses `step_epoch()`'s `64`-Epoch DED Latch, `4`-Epoch Hold, & Clean-Streak (`silisense/razor.py:925-968` vs `:984-1035`)**
   - After `step_epoch()` trips `TIER2_DED_ROLLBACK_LATCH64` (`ded_latch_remaining = 64`), calling `step()` on the **same** controller instance with a clean/unchanged delta returns **`TIER0_NOMINAL_RAZOR_DESCENT`** and lowers `margin_mv_q` (`65/1 -> 63/1`) while `ded_latch_remaining` stays at `64`! Additionally, `step()` Tier `2` increments `epoch_u32` (shifting bit-plane rotation) whereas Tier `0`/`1` leave `epoch_u32` frozen.
   - **Fix:** Either enforce `ded_latch_remaining > 0` / `hold_remaining > 0` inside `step()` (if retained on the stateful controller), or separate zero-hysteresis polling into a stateless helper/controller so stateful safety latches cannot be bypassed.

3. **`B3` (MEDIUM Fail-Closed / R1-R5 Gaps — converged `claude` & `zai-glm-5-3`, reproduced live): `_validate_nibbles16` Accepts `dict`/`set` & Raw `TypeError`/`AttributeError` Crashes (`silisense/razor.py:141-148`, `:512-514`, `:942-943`, `:993-994`)**
   - `_validate_nibbles16` lacks `isinstance(..., Sequence) and not isinstance(..., (str, bytes, bytearray, Mapping))` (or `isinstance(..., (list, tuple))`): passing `{k: "JUNK" for k in range(-8, 8)}` to `block_crc16_ccitt` / `a16_folded_upper_parity_bit` returns `(62026, 0)` (silently ignoring dict values!), and passing a `set` iterates in arbitrary hash order (`B3_SET: 0`).
   - Passing a generator to `block_crc16_ccitt`, non-sequence `l_mat=5` to `nonscalar_krein_holonomy_detector`, or `"bad"` as `rollback_buf` to `step()`/`step_epoch()` escapes typed `SiliSenseValueError` (`ERR_*`) with raw `TypeError` / `AttributeError`.
   - **Fix:** Guard `_validate_nibbles16`, `_req_mat3_q`, and `rollback_buf` (`isinstance(rollback_buf, WeftHolonomyRollbackBuffer)`) explicitly with `require_ok(...)`.

4. **`B4` (MEDIUM ABI UB & Documentation Parity — `grok`, `claude`, `zai-glm-5-3`, & direct read): C11/C++17 Atomic Type-Punning UB + Stale `H15c` / ABI Claims (`include/razor_abi_4byte_sys.h:121-145`, `README.md:52-74`, `tests/test_razor_r5.py:547-553`)**
   - **`include/razor_abi_4byte_sys.h:121-130, 136-145` (`holosphere_razor_poll_acquire`):** `reinterpret_cast<const std::atomic<uint32_t>*>` (C++17) and `(const _Atomic uint32_t*)` (C11) operate on plain non-atomic `uint32_t` struct members — technically UB under C++17 `[atomics.types.operations]` and C11 `7.17` (relies on host GCC/Clang ABI coincidence; note `holosphere/include/razor_abi_4byte_sys.h` has identical code!). Replace with `__atomic_load_n(&line->..., __ATOMIC_ACQUIRE)` (with `#if defined(__BYTE_ORDER__)` little-endian compile check matching Python `<16I>` and documenting torn multi-field snapshots).
   - **`README.md:74` (Stale `H15c` Numbers / Ratchet Claim):** Still states **`0.1885–0.1941`** and `"rejected 2/2 suboptimal candidates (accepted = false)"` — sync with the audited `Track S115` truth (`0.1901–0.1941` scalar 3-seed baselines; Seed-42 Composite `0.1837` `+14.16%`; `accepted = false` on **`3/3` seeds** because `G5` tripped `9/9` under `OBS-S115-01` while `G2+G3` rejected Seeds `137`/`2026`).
   - **`README.md:60, 63, 65` & `tests/test_razor_r5.py:547-553`:** (a) Clarify `WeftHolonomyRollbackBuffer` (`Fraction` quaternion + `S_fast` + index) vs packed `16 B` `HoloSpherePiRollback16` float ABI (or add packed 16 B serializer/deserializer); (b) fix `"1 spare codeword bit"` (`[16,11,4]` uses all `16` bits; fold parity uses `1` separate side-channel bit), note rotated plane takes `4` epochs (`16/48` per epoch) for `48/48`, note `4` `.sys` release ops (`3 atom + 1 st`) vs `3` claimed and `12–15` registers vs `14` (unshipped probe); (c) upgrade `test_06` beyond substring checks (`sizeof`/`alignof`/endian/mask verification + optional compiler check when present).

---

## 2. Non-Blocking Findings

- **`WeftHolonomyRollbackBuffer.step_token()` Boundary Overwrite (`silisense/razor.py:477-480`):** Unconditionally updates `ckpt_pi_t0` at `token_idx % chunk_size == 0` BEFORE checking whether the finished chunk was clean (`ded_delta == 0`); if a fault occurs at `t=30` and DED fires at `t=34`, `rollback_to_last_clean_chunk()` restores `t=32` instead of `t=0`. Recommend double-buffering `prev_clean_ckpt` or explicit clean-commit API.
- **Cross-Repo Boundary & Dead Helper (`silisense/holosphere_bridge.py:40, 90-97`):** `_require_finite_float` at `:40` is unused dead code whose `OverflowError` raises bare `ValueError(code)` rather than `SiliSenseValueError`, and `silisense` enforces stricter upper caps (`MAX_TOKEN_DIM = 1e9`, `r_loops <= 65536`) than `holosphere/telemetry.py`.
- **`tests/run_all.py` Child-Spy Scope:** Parent-process spy wraps `builtins.open`, `io.open`, `os.open` (`0` opens), though `subprocess` children in `test_03`/`test_06` run in separate processes (`pure` stdlib checks).
- **Krein Phase Slot Constant (`silisense/razor.py:599`):** At `Delta U = I`, `3 - tr(I)^2 = 3 - 9 = -6` contributes `-1` inertia slot in `k4_total_inertia` (noted as semantic; `overshoot_or_phase_active` checks `block3` `b_neg > 0`).
- **Sibling ABI Header (`include/razor_abi_4byte_sys.h`):** Duplicated between `silisense` (`MIT`) and `holosphere` (`Apache-2.0`); layout is byte-identical except SPDX, guard macro, and comment phrasing (coordinate fix across both!).

---

## 3. Verified Core Strengths & Local Execution Summary (`CUDA_VISIBLE_DEVICES=""`)

- **Core Cryptography/SECDED/Krein Mathematics Verified Sound:** `2048/2048` codewords clean (`synd=0`), `32768/32768` single-bit LSB corrected, `245760/245760` double-bit LSB detected; `48/48` single upper-bit flaws caught by folded parity & CRC-16 (`0/1128` 2-bit / `0/17296` 3-bit missed by CRC-16); `200/200` randomized SPD `K_t` Sylvester congruence checks exact; `100%` pure stdlib (`0` third-party imports, `dependencies = []`, `MIT` license matched across `LICENSE`, `pyproject.toml`, header, and `README`); `0` bare `assert`s.
- **`tests/run_all.py` (`-I -B`, `-I -O -B`, `-I -B -W error`):** **`17/17 OK ×3`** (`skipped = 0`), bit-identical `summary_sha256: ba5d9cfbd75f5e76692672bea97e9279ebc8bb009ec15d67f2e9cc5cc02dbed2`, **`DEVOPENS = 0 ×3`**.
- **Cross-Repo `profile_sha256()` Parity (`silisense` <-> `holosphere`):** **`64/64`** checked in local harness (`864/864` vector grid + `108/108` telemetry JSON checked externally -> **`0` mismatches**).
- **Header Multi-Compiler Verification (Self-Cleaned `/tmp`):** `gcc -std=c11 -Wall -Wextra -Werror -pedantic`, `g++ -std=c++17 -Wall -Wextra -Werror -pedantic`, and `nvcc -O3 -std=c++17 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror` all compile clean (`12` regs / `0 B` spills in synthetic probe; `3` `atom.release.sys.global.add.u32` + `1` `st.release.sys.global.u32`).
- **`aletheia mutate silisense/razor.py`:** **`91 / 91` (`100.0%`, `survived = 0`)**.
- **`aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`:** **`PASS`** (`files_scanned=25, py=18, crlf=0, pycache=0, leak=0, bare_assert=0, unseeded=0, safety=0, ancestors=0`).
- **Repository Hygiene:** **`22/22` files** `PRE == POST SHA-256 OK`, `DIRTY_COUNT = 0`.
