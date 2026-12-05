# Upstream PR Drafts for `kindelia/Kindelia` (Pre-Audit Stage)

> Prepared for blinded pre-submission audit. Do not open on `kindelia/Kindelia` until audit clears `0 P0 | 0 P1`.

---

## PR 1 — `fix/diff-at-overflow-and-type-root-oob`

**Title:**
`block, nanobend: fix signed overflow in diff_at and OOB pointer in type_root`

**Body:**

Two undefined-behavior defects in the C client affect difficulty calculation and type loading:

1. **Signed integer overflow and C-vs-Bend divergence in `clang/block.c` (`diff_at`):**
   Computing `x` via signed `int64_t` subtraction and `q` via `-((1023 - x) / 1024)` overflows `int64_t` on `1023 - x` for all 1,024 values `x` in `[-2^63, -2^63 + 1023]` (and on `time - START` when `time` lies near `2^63`). Under two's-complement wraparound at `-O2`, this splits consensus against `bend/block.bend`'s `Diff.at`, which performs unsigned modular subtraction and unsigned right shift. For `START = 0`, `LEVEL = 21`, `height = 0`, `time = 2^63 - 1022`:
   - `bend/block.bend` (`Diff.at` / `Diff.work`): `q = -2^53`, `mant = 2046`, `expo = -9007199254740981`, `work = 1`.
   - `clang/block.c` before this change: UBSan aborts on `1023 - -9223372036854774786`; uninstrumented `-O2` wraps to `q = +2^53 - 1`, `mant = 3070` (outside `[1024, 2047]`), `expo = 9007199254741002`, `work = 2^127`.

   Computing `ux = height - (time - START)` in `u64`, `q = (int64_t)(ux >> 10) - ((ux >> 63) ? ((int64_t)1 << 54) : 0)`, and `mant = 1024 + (ux & 1023)` eliminates signed overflow across all `u64` inputs and matches `Diff.at` bit-for-bit. Because `LEVEL` is `u32` and `q` lies in `[-2^53, 2^53 - 1]`, `(int64_t)LEVEL + q - 10` cannot overflow `int64_t`.

2. **Out-of-bounds pointer formation in `clang/nanobend.c` (`type_root`):**
   `type_root` formed `&SAME[t - L.types_from]` before checking `type_own(t)`. Whenever a file references a Book type (`@0`, `@1`, `@2`) or a type from an earlier file (`t < L.types_from`), `t - L.types_from` underflows `u32` (for example `65542 - 65565 = 4294967273`), producing a pointer roughly 16 GiB past `SAME` (C11 §6.5.6p8 UB) before the short-circuit guard runs. Returning `t` immediately when `!type_own(t)` avoids forming the pointer.

### Verification

- **Before patch (`main`):**
  - Calling `diff_at(0, (1ULL << 63) - 1022ULL)` with `START = 0, LEVEL = 21` under `gcc -O1 -g -fsanitize=address,undefined,pointer-overflow -fno-sanitize-recover=all` aborts at `clang/block.c:91` (`signed integer overflow`). Under `-O2`, it produces `mant = 3070`, `work = 2^127` instead of `mant = 2046`, `work = 1`.
  - Calling `body_load` after `vm_init()` passes `t = 65542 < L.types_from = 65565` into `type_root`, evaluating `&SAME[4294967273]` before `type_own(t)`.
- **After patch:**
  - `diff_at` passes 196,656 boundary cases across `ux` neighborhoods around `-2^63`, `0`, and `2^63 - 1` (multiple `START` and `LEVEL` values) with 0 mismatches against `bend/block.bend` semantics and 0 bytes of stderr under both `ASan+UBSan+pointer-overflow` and `-O2`.
  - `type_root` passes `body_load` checks covering `@0`/`@1`/`@2`, local type alias equality, type-mismatch rejection, and a direct `SAME = NULL` guard test with 0 bytes of stderr; `-O0` disassembly confirms `type_own(t)` branches to return `t` before `SAME` is read.
  - Full `clang/kindelia.c` builds cleanly under `-O2 -Wall -Wextra` and `-fsanitize=address,undefined,pointer-overflow -fno-sanitize-recover=all` with zero new warnings.

---

## PR 2 — `fix/net-recv-part-spoof-kind`

**Title:**
`net: reject mismatched count/kind fragments and reset part->last`

**Body:**

Multi-packet UDP reassembly in `clang/net.c` (`net_recv`) and `bend/net.bend` (`Net.recv.part` / `Part.take`) had three coupled consistency gaps: `Part` did not record the message `kind`, incoming fragments were written into `have`/`data` and counted in `seen` before checking `part->count == count`, and `part->last` was not cleared when opening a slot.

Because `peer->parts` is strictly per-peer and allocated only for `known` peers (`clang/net.c:283-295`), this is a per-peer reassembly consistency and stale-length corruption defect rather than a cross-peer issue: the same peer already controls `packet[0]` (`*kind`) and its own earlier buffered bytes. Still, three inconsistent packets from that peer for one `name` could mix fragments into an open slot and complete reassembly under a different `kind` with a recycled slot's stale `part->last`:

1. Send `(kind='b', name=42, index=0, count=2, 1017 bytes)` into a recycled slot (for instance one whose previous message left `part->last = 500`, or `0` on a fresh slot). The slot opens with `count = 2`, `have = 0b01`, and `last` untouched.
2. Send `(kind='b', name=42, index=1, count=3, 1017 bytes)` (mismatched `count = 3`). Before checking `part->count == count`, `net_recv` sets bit 1 (`have = 0b11`) and writes `data[1017..2033]`, skipping the `last` update because `index 1 != count - 1`, then returns `0`.
3. Resend `(kind='t', name=42, index=0, count=2, 1017 bytes)` (mismatched `kind = 't'`). Both `part->count == count` and `have == 0b11` now pass, delivering a 1,517-byte payload (`1017 + stale 500`, or silently truncated to `1017` bytes on a fresh slot where `last == 0`) tagged as `'t'`.

### Changes

- `clang/net.c`: add `u8 kind` to `Part` (fits in the existing 4-byte padding before `u64 last`, adding 0 bytes to `sizeof(Part)`), initialize `part->kind = *kind` and `part->last = 0` when opening a slot, and return `0` before touching `net->seen`, `part->seen`, `part->have`, `part->data`, or `part->last` whenever an open slot's `count` or `kind` disagrees with the incoming fragment.
- `bend/net.bend`: mirror the same `kind: Char` field, `Part.fits` check, `last = 0n` slot reset, and early drop `(net, None{})` in `Net.recv.part` / `Net.recv.part.go`.
- `bend/LAWS.bend`: add `law net_mismatch`, proving that any fragment whose `count` or `kind` disagrees with an open part of the same name leaves `Net` unchanged and returns `None{}` (the existing `net_whole` law statement is unchanged).
- `bend/PROOF.bend`: update the `laws.net_whole` proof term for the added `Part.kind` field (including `Net.feeds` passing explicit `Net.packet` and `U32.low(count)` terms to match `Net.recv_finds`'s updated non-erased `+packet`/`+count` signature) and add the `laws.net_mismatch` proof. Together, `net_mismatch` covers rejection on count/kind disagreement while `net_whole` covers matching acceptance and full multi-packet reassembly (with `Part.take` resetting `last = 0n` on slot open).

### Verification

- **C loopback UDP test suite (`ASan+UBSan+pointer-overflow` and `-O2`):**
  - On `main`, the 3-packet inconsistent sequence over loopback UDP delivers `kind='t'`, `size=1517` using the recycled slot's stale `part->last`.
  - After this change, all 7 tests pass with 0 bytes of stderr (`sizeof(Part) = 32576`, unchanged):
    1. recycled-slot 3-packet mismatched-`count`/mismatched-`kind` sequence rejected while the honest final fragment still completes cleanly,
    2. fresh-slot 3-packet mismatched-`count`/mismatched-`kind` sequence rejected,
    3. direct final-packet mismatched-`kind` rejected while the honest final fragment still completes cleanly,
    4. duplicate fragment retransmission (idempotent `have`, preserved `last`),
    5. out-of-order 5-packet reassembly,
    6. max `count=32` (`32,544`-byte) reassembly,
    7. zero-length final fragment (`last = 0`) on a recycled slot whose previous message had non-zero `last`.
- **Bend verification (`bendlang/bend`):**
  - `bend/net.bend` and `bend/node.bend`: `ALL PROOFS CHECK`.
  - `bend/PROOF.bend`: both updated `laws.net_whole` and new `laws.net_mismatch` check cleanly. (Note: running `bend/PROOF.bend` against current `bendlang/bend` `main` stops later at line 27,508 in `Map.seek.go.same`, unrelated to `net.bend` and identical to unmodified `main`.)

---

## PR 3 — `feat/lean4-consensus-laws`

**Title:**
`lean: add standalone zero-axiom Pure-Init Lean 4.36.0 consensus laws`

**Body:**

`PAPER.md` (§1.4, §5) plans formal consensus proofs in Lean alongside Bend and lists them as not yet built. This adds a standalone `lean/` package pinned to `leanprover/lean4:v4.36.0` with zero external packages (`packages: []`, no Mathlib) and zero axioms (`#print axioms` prints `does not depend on any axioms` across all 119 public theorems — no `propext`, `Classical.choice`, `Quot.sound`, `sorryAx`, or `Lean.ofReduceBool`): five consensus-law modules (69 public theorems covering the headline protocol laws and witnesses — four matching `bend/LAWS.bend` and `StackBound.lean` formalizing `SPEC.md §2` / `§13 Gap 2`) backed by 50 constructive `Init` helper theorems.

### Coverage

- `KindeliaLaws/SignGuard.lean` (8 theorems; `SPEC.md §4`, `sign_guard`, `sign_opens`): constant-sum Winternitz antichain (`sign_guard_antichain`, specialized to 32-byte sum-4,080 digests in `sign_guard_digest32`), full multi-chain opening (`sign_opens_all_chains`), and a non-vacuity witness (`sign_guard_needs_under`).
- `KindeliaLaws/DiffAt.lean` (11 theorems; `SPEC.md §9`, `diff_least`): exact Euclidean floor/remainder theorem across all `2^64` unsigned differences (`diff_at_u64_floor_exact`), exact model parity between unsigned-shift `diffQ` (also proposed for `clang/block.c` in `#332`) and `bend/block.bend:106-112` `Diff.at.q` (`diff_at_matches_bend_q`), mantissa `[1024, 2047]` and `int64_t` exponent overflow-freedom bounds for `level < 2^32` (`diff_expo_no_i64_overflow`, matching C `u32 LEVEL` at `clang/tx.c:70`), `1 ≤ diffWork ≤ 2^127` (`diff_work_bounds`, `diff_work_ge_one`, matching `clang/block.c:97-103` and `bend/block.bend:129-154`), and `diff_at_counterexample_exact`, which models the signed `int64_t` `diff_at` currently on `main` (`clang/block.c:89-94`, `034f4b09`) under two's-complement `-O2` wraparound alongside the Bend/unsigned-shift reference at `ux = 2^63 + 1022` and proves the concrete divergence (`mant = 2046, work = 1` vs `mant = 3070, work = 2^127`).
- `KindeliaLaws/RewardSupply.lean` (10 theorems; `SPEC.md §9`, `PAPER.md §3.8`, `reward_sum`): per-era reward identity, era zeroing from era 24 onward, exact supply `rewardSum 24 = 1,342,176,743,129,088`, monotonicity across all eras and constancy for all `eras ≥ 24`, strict upper bounds `< 2^53` and `< 2^64`, and the era-23 nonzero control.
- `KindeliaLaws/TxCoinFork.lean` (32 theorems; `SPEC.md §7–§8` `tx_coin`; `SPEC.md §9`, `§13 Gap 15` fork work):
  - Transaction coin conservation over an explicit ledger + contract call-stack model matching `clang/exec.c:171-449`, `clang/state.c:198-207`, and `bend/state.bend:10, 38-41`: exact `totalCoin(after) + fees = totalCoin(before)` (`tx_coin_conservation`) across step-1 fee deduction/key rotation and step-2 `Send` (self-sends, new accounts, nested contract calls with `Busy` re-entrancy locking, and `Done` returns), `Inst`, `Defn`/`Hash` (`noop` on success, `fail` on load/work/size error), and atomic rollback at any call depth, together with `BusyAligned` stack-to-ledger invariant preservation and concrete nested-call and re-entrancy-rejection witnesses.
  - Single-step wrapping `u128` fork-choice work accumulation matching `clang/chain.c:450` (`l.work += diff_work(diff)`) and `bend/chain.bend:1225` / `bend/word.bend:486-492` (`word.U128.add`, wrapping modulo `2^128`): exactness (`wrapAdd128_exact`), monotonicity (`fork_choice_wrap_u128_mono`), and strict per-block growth (`fork_choice_wrap_u128_strict_inc`) below `2^128`; safety for any valid block (`1 ≤ w ≤ 2^127`) when cumulative work is `< 2^127` (`fork_choice_wrap_u128_safe_below_2p127`); the exact overflow-inversion biconditional (`fork_choice_wrap_u128_inverts_iff`: `wrapAdd128 a w < a ↔ 2^128 ≤ a + w`); and concrete overflow witnesses at `(2^128 - 1) + 1` and `2^127 + 2^127` (`SPEC.md §13 Gap 15`).
- `KindeliaLaws/StackBound.lean` (8 theorems; `SPEC.md §2`, `§13 Gap 2`, `PAPER.md §5`): inductive call-trace invariant `peak ≤ 16 * work + 72 * fileBytes` conditional on assumed per-frame and per-file linear rates, derivation of the `2^22`-byte (`4,194,304`-byte) multi-file block reach ceiling from `SPEC.md §2` (`2^6` work/byte against `2^28` block work, `reach_budget_le_block_file_max`), and the block-level `< 2^33` (8 GiB) headroom corollaries (`16 * 2^28 + 72 * 2^22 = 4,596,957,184 < 8,589,934,592`).
- `KindeliaLaws/Basic.lean` (50 helper theorems): constructive zero-axiom `Nat.div`/`Nat.mod` uniqueness, `Int.subNatNat` ring/order bridges, and kernel-reducible bignum inequality helpers.
- `VerifyAxioms.lean`: `#print axioms` audit covering all 119 public theorems across all 6 modules.

### Scope Boundaries

- `SignGuard.lean` proves chain opening up to the vector of per-chain tops (`sign_opens_all_chains`); the final `H(tops)` public-key hash (`clang/sign.c:62-69` `sign_key`, `SPEC.md §4`, `bend/LAWS.bend:58-62` `sign_opens`) is unmodeled and follows by congruence.
- `DiffAt.lean` proves `diffQ` equal to `bend/block.bend:106-112` `Diff.at.q`; on current `main` (`034f4b09`), `clang/block.c:89-94` still carries the signed `int64_t` formula modeled by `oldCWrappedQ`/`oldCWrappedMant`, while `#332` proposes replacing it with the unsigned-shift formula modeled by `diffQ` (the counterexample models `-O2` wraparound UB without claiming mainnet exploitability, since clock-ahead blocks over 8 s wait under `SPEC.md:549-550`). `diff_expo_no_i64_overflow` assumes `level < 2^32` (C `u32 LEVEL` at `clang/tx.c:70`; `SPEC.md §2` (`SPEC.md:75`) and `bend/tx.bend:43-44` type `level` as `U64`).
- `TxCoinFork.lean` models coin conservation over an unbounded `Nat` finite ledger (whereas `bend/LAWS.bend:478-479, 503-537` `tx_coin` operates modulo `2^64`, justified by `reward_sum < 2^64` at `bend/LAWS.bend:225-227` — tightened to `< 2^53` in `SPEC.md:560-561` and `RewardSupply`, which is not linked here), and depth-1 `stepSend` assumes `fromAddr` stays an `Account` (`USER`) across step 2 (strictly stronger than `clang/exec.c:240-246`, which debits `self.coin` without testing entry kind; reachable only via an `Inst` deploying at `tx->from`, i.e., a SHA3 preimage). NanoBend bytecode execution, work/size metering, and equivalence with the binary radix trie in `clang/state.c` / `bend/state.bend` remain separate. Part 2 covers single-step wrapping `u128` addition only (`TxCoinFork.lean` does not import `DiffAt.lean`, so `1 ≤ w ≤ 2^127` appear as explicit hypotheses; `l.work > best.work` selection, tie-breaking, and chain-level folds are not modeled).
- `StackBound.lean` proves the inductive bound and `2^33`-byte headroom conditional on assumed per-frame (`≤ 16 * stepWork`) and per-file (`≤ 72 * fileBytes`) linear rates; proving that the x86-64 and arm64 code generator in `clang/nanobend.c` emits frames within those measured rates remains open under `SPEC.md §13 Gap 2`, and the separate machine-code memory ceiling (`2^31 - 2^27` bytes) remains open under `SPEC.md §13 Gap 26` and is not modeled here.
- `Basic.lean`'s zero-axiom `Nat.div`/`Nat.mod` lemmas rely on pinned Lean `4.36.0` `Init` internals (`Nat.div.go.eq_def`, `Nat.modCore.go.eq_def`, `Nat.div_rec_fuel_lemma`), so `lean-toolchain` is load-bearing.

### Verification

```sh
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh KindeliaLaws
lake env leanchecker --fresh VerifyAxioms
```

All 19 Lake jobs build with 0 warnings, all 119/119 `#print axioms` checks print `does not depend on any axioms`, and `leanchecker --fresh` exits `0` on every module (`KindeliaLaws.Basic` through `KindeliaLaws.StackBound`, `KindeliaLaws`, and `VerifyAxioms`).
