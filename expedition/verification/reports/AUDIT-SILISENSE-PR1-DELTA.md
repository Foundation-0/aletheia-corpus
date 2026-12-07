# External 3-Family Pre-PR Delta Audit: `Moissanite-Labs/silisense` `PR #1` (`AUDIT-SILISENSE-PR1-DELTA`)

- **Audit Date (UTC):** 2026-11-26
- **Audited Commit:** `silisense` (`feat/razor-30khz-ber-canary-and-krein-holonomy @ 3f61ae39080592e248a636e88e678817251c1f07`, `6` files `+2,193/-15` vs `origin/main @ b549354396a8`, `DCO=1`, `MERGE_TREE_RC=0`, `0` pushes)
- **Mirrored ABI Header Checked:** `holosphere` (`include/razor_abi_4byte_sys.h @ bb782b43447a212f2dd9ecbeeca0796ebe396175`) & `track-s118-holosphere-silisense-razor-loop/`
- **External Verifier Cohort (`SOP-11` Zero-Model-Pollution Prompts Used Throughout):**
  1. **Anthropic Claude (`claude 2.1.332`, `--permission-mode dontAsk --effort medium --max-turns 14`):** `5,550 B`, `CLAUDE_DELTA_RC=0` -> **`NEEDS_FIX`**
  2. **xAI Grok (`grok 1.0.92`, `-m grok-4.7-build-fast --reasoning-effort low`):** `4,922 B`, `GROK_DELTA_RC=0` -> **`NEEDS_FIX`**
  3. **Mistral Vibe (`vibe 3.1.4`, `--model zai-glm-5-3-flash`, unified session `a87aa8de-63fc-0dfa-636e-07bff36b7017`):** `7,395 B` (`VIBE_FINAL_RC=0` resumed dump) -> **`NEEDS_FIX`** *(note: its internal spy-wrapped suite pass was interrupted before finish; our local deterministic run executed `DEVOPENS=0`, `17/17 OK ×3` directly)*
- **Overall Pre-PR Push Verdict:** **`NEEDS_FIX`** (`3` clean surgical remaining fixes `R1–R3` + `2` low-risk fail-closed hardening notes; all prior `B1`, `B3`, `B4_README_H15c`, `test_06`, GCC/G++ UBSan, `93/93` mutate, and `17/17` suite checks closed cleanly)

---

## 1. Prior Blockers Closed Cleanly

1. **`B1` (Q16 EWMA Overflow) — CLOSED:** `step_epoch()` quantizes `ewma_ber_q` on the `EWMA_Q16_SCALE = 65536` grid (`ewma_ber_q = Fraction(ewma_ber_q16_u32, 65536)`), saturating cleanly at `U32_MAX` and keeping denominator `<= 65536` (`65536 % denom == 0` verified across `5,000` continuous epochs locally and in `tests/test_razor_r5.py:336-348`).
2. **`B3` (`dict`/`set`/Type Guards & `Weft` Packing) — CLOSED:** `_validate_nibbles16`, `expected_plane_syndromes`, `_req_mat3_q`, and `_consume_canary_deltas(rollback_buf=...)` all reject `dict`, `set`, generators, `str`, `bytes`, `int`, and invalid containers with typed `SiliSenseValueError` (`ERR_*`); `QuatQ.to_pi16_bytes()` / `WeftHolonomyRollbackBuffer.pack_checkpoint_pi16()` / `commit_boundary: bool = True` verified exact (`<4f` IEEE-754 LE `16 B`), and dead `_require_finite_float` removed cleanly from `silisense/holosphere_bridge.py`.
3. **`B4_README_H15c` & `test_06` & GCC/Clang Path — CLOSED:** `README.md:74` synced cleanly (`0.1901–0.1941`, `0.1837`, `3/3` ratchet); `test_06` verifies `offsetof` & `sizeof` assertions parsed from `include/razor_abi_4byte_sys.h`; GCC (`gcc -std=c11`) and G++ (`g++ -std=c++17`) compile and execute `__atomic_load_n(..., __ATOMIC_ACQUIRE)` cleanly with `-Wall -Wextra -Werror -pedantic -fsanitize=undefined`.

---

## 2. Remaining Findings (`NEEDS_FIX` — Converged Across External Verifiers)

1. **`R1` (`B2` Partial Closure — converged `claude` + `zai-glm-5-3-flash`, reproduced live): `step()` Still Allows Immediate Margin Flip-Flop & Bypasses `16`-Clean-Epoch Warmup (`silisense/razor.py:977-1000`)**
   - `step()` Tier-1 (`:977-984`) raises `margin_mv_q` and zeroes `clean_streak` without arming `hold_remaining = max(hold_remaining, hold_epochs)`, and Tier-0 (`:986-997`) drops margin whenever `ded_latch_remaining == 0` and `hold_remaining == 0` without checking `clean_streak >= step_up_clean_epochs` (`16`) or resetting `clean_streak` / `hold_remaining` on descent.
   - **Live Reproducers:**
     - `1` SEC `step()` raises `50/1 -> 52/1` (`hold = 0`), then next clean `step()` immediately descends **`52/1 -> 50/1`** (`TIER0_NOMINAL_RAZOR_DESCENT` flip-flop).
     - `1` SEC `step_epoch()` + `4` clean `step_epoch()` (`clean_streak = 4 < 16`, `hold = 0`) followed by clean `step()` immediately descends **`52/1 -> 50/1`**, bypassing the `16`-clean-epoch requirement.
   - **Fix:** Arm `self.hold_remaining = max(self.hold_remaining, self.hold_epochs)` on `step()` Tier-1, gate `step()` Tier-0 descent on `self.clean_streak >= self.step_up_clean_epochs` (or increment/reset `clean_streak` consistently), and reset `clean_streak = 0; hold_remaining = hold_epochs` on descent — plus add explicit unit tests mixing `step()` and `step_epoch()`.

2. **`R2` (`B4_MSVC` Atomic Fallback Defect — converged `grok` + `claude` on `include/razor_abi_4byte_sys.h:124-131` across `silisense`, `holosphere`, & `track-s118`):**
   - `#elif defined(_MSC_VER)` invokes `_InterlockedCompareExchange((volatile long*)ptr, 0, 0)` **without `#include <intrin.h>`** (fails MSVC C++ compilation / C4013 in C), drops `const` (`const uint32_t*` -> `volatile long*`), and performs an actual locked CAS **store-`0`-back write** through a `const` pointer rather than a pure acquire load!
   - **Fix Across All `3` Copies (`silisense`, `holosphere`, `track-s118`):** Guard `#include <intrin.h>` cleanly under `#ifdef _MSC_VER`, and perform `_ReadWriteBarrier(); uint32_t v = *(const volatile uint32_t*)ptr; _ReadWriteBarrier(); return v;` (pure load without mutating `*ptr`, or MSVC `__iso_volatile_load32` + `_ReadWriteBarrier()`), plus note MSVC lacks `__BYTE_ORDER__` in the endian check (`:28-30`).

3. **`R3` (`B4_README_ABI` Precision — converged `grok` + `claude`, verified locally on `README.md:65`):**
   - **`2–4` vs `"4"` `.sys` release ops:** `razor_canary_emit_sys` always emits `1` `st.release.sys.global.u32` on fault cycles plus `1..3` conditional `atom.release.sys.global.add.u32` ops (`SEC`-only fault = `2` ops, all `3` masks active = `4` ops) — reword `"emits 4 .sys release ops"` to **`"emits up to 4 .sys release ops (2–4 on fault cycles: 1 st + 1–3 conditional atom ops)"`**.
   - **`nvcc -pedantic` fails (`NVCC_PEDANTIC_RC=2` reproduced live):** `nvcc -O3 -std=c++17 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-pedantic` aborts in `cc1plus` with `error: style of line directive is a GCC extension [-Werror=pedantic]` on nvcc's `# 1` markers; state accurately that `gcc -std=c11` and `g++ -std=c++17` pass `-Wall -Wextra -Werror -pedantic` while `nvcc -O3 -std=c++17 -arch=sm_86` passes `-Xcompiler -Wall,-Wextra,-Werror` (without `-pedantic`).

4. **Low-Risk Notes (`N1–N2`):**
   - **`QuatQ.to_pi16_bytes()` Overflow & Subnormal Underflow (`silisense/razor.py:429-431`):** `QuatQ(Fraction(10**400), ...).to_pi16_bytes()` raises raw `OverflowError` instead of typed `SiliSenseValueError`, and `Fraction(1, 10**400)` silently packs `00000000` (`0.0f`). Adding finite/range bounds (`abs <= 3.4e38` or unit-norm validation if intended for `S^3`) closes the raw exception path cleanly.
   - **Q16 Floor Quantization Underflow for `epoch_tokens > 2048` (`silisense/razor.py:1021-1023`):** Default `epoch_tokens=256` (`8/65536` per SEC, settling at `225` vs exact `256` `-12%`) works safely, though constructor permits `epoch_tokens >= 1` (`>= 4096` truncates `1`-SEC updates to `0` under `floor`; optionally cap `epoch_tokens * 32 <= 65536` or round up).

---

## 3. Verified Deterministic Gates (`CUDA_VISIBLE_DEVICES=""`)

- **`tests/run_all.py` (`-I -B`, `-I -O -B`, `-I -B -W error` + `/dev/*` Open-Spy):** **`17/17 OK ×3`** (`skipped = 0`, `summary_sha256: ba5d9cfbd75f5e76692672bea97e9279ebc8bb009ec15d67f2e9cc5cc02dbed2`, **`DEVOPENS = 0 ×3`**).
- **`aletheia mutate silisense/razor.py`:** **`93 / 93` (`100.0%`, `survived = 0`)**.
- **`aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`:** **`PASS`** across all `3` repos (`silisense`: `25` files `0` leaks/safety; `holosphere`: `67` files `4` Lean files `0` findings; `track-s118`: `4` files `0` findings).
- **`profile_sha256()` Cross-Repo Parity:** **`0`** mismatches across canonicalization matrix.
- **`gcc -std=c11`, `g++ -std=c++17` (`-Wall -Wextra -Werror -pedantic -fsanitize=undefined`) & `nvcc -O3 -std=c++17 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror`:** Compile clean (`12` regs, `0 B` spills in synthetic probe).
- **Hygiene:** **`22/22` files** `PRE == POST SHA-256 OK`, `DIRTY_COUNT = 0`, `DCO = 1`, `MERGE_TREE_RC = 0`.
