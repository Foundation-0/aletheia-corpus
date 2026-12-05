# Blinded 2-Architecture Pre-Submission Audit Raw Critiques — `kindelia/Kindelia` PR2 & PR3 (R2)

- **Date:** `2026-12-05 UTC`
- **Target Fork Branches (`ahrazzle/Kindelia` vs `kindelia/Kindelia:main` @ `034f4b09`):**
  - PR 2: `fix/net-recv-part-spoof-kind @ a58263c9d847468ebe016ec39ef71701defb5f1c`
  - PR 3: `feat/lean4-consensus-laws @ 1a324f581c58188198ed44e9112341e80ddb3e73`
- **Prompt Blindness:** Verified `CLEAN_PROMPT=1` (`8,250 B`, `sha256: 0a0a604656ee791f7d8f4b3b2da5219a63433bc3d1112526251dd83a5220ce20`; `0` model/vendor/tier/CLI/internal-ID/host-path/legal tokens).
- **Auditor 1 (`hermes` CLI, `deepseek/deepseek-v4.1-flash-1017`, Tier-P1 off-peak):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --timeout 600` (`--oneshot -Q --max-turns 48 --run-budget 600` on `chmod -R a-w` RO snapshot), `rc=0`, `412.1s`, `29` API calls, `route=PASS`, `h4=PASS`.
- **Auditor 2 (`claude` CLI, `claude-sonnet-5-5`, Tier-P1):** `ext_worker_run.py --cli claude --model claude-sonnet-5-5 --read-only --thinking low --scope pure-lean --timeout 600` (`-p --model claude-sonnet-5-5 --effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`), `rc=0`, `325.6s`, `63` assistant turns / `47` RO tool calls, `route=PASS`, `h4=PASS` (`H4` N/A — non-RL/non-inference C/Bend/Lean protocol verification).

---

## Auditor 1 Verbatim Output (`hermes` / `deepseek/deepseek-v4.1-flash-1017`)

# Independent Pre-Submission Audit — `kindelia/Kindelia` PR2 & PR3

Basis: every claim below is read out of the workspace (`pr2/`, `pr3/`, `upstream_refs/`, `PR_DRAFTS_FOR_SUBMISSION.md`). No builds, no edits. Where a claim in the packet cannot be checked from the supplied files (Bend proof transcript, `bend/word.bend`, full `PROOF.bend`, the type of `LEVEL`) it is marked as an evidence gap rather than a defect.

---

## 1. Verdict Summary

```
PR2 VERDICT: PASS (P0=0 | P1=0 | P2=3)
PR3 VERDICT: HOLD (P0=0 | P1=1 | P2=6)
```

(P3's shared Prose & Hygiene item is counted separately and does not affect either verdict.)

---

## 2. Findings

### PR2 — `fix/net-recv-part-spoof-kind`

**P0 — None.**

Independently confirmed sound:

- `Part` layout: `u32 name; u32 count; u32 have; u8 kind; u64 last; u64 seen; u8 data[32*1017]` (`pr2/net.c:56-64`). `kind` lands at offset 12, consuming 1 of the 3 padding bytes before `u64 last` (offset 16). `sizeof(Part)` = 16 + 16 + 32 544 = 32 576, unchanged, and `32 576 % 8 == 0`. The `sizeof(Part) = 32576` claim in `PR_DRAFTS_FOR_SUBMISSION.md:64` is exact.
- C semantic parity with Bend: C opens a slot when `!part->count || part->name != name` and otherwise rejects on `part->count != count || part->kind != *kind` (`pr2/net.c:296-304`); Bend's `same = Part.same(part,name)` (= `count != 0 && name == n`) with `take = !same || Part.fits(...)` (`pr2/net.bend:770-772`) and `Part.fits = U32.is_eq(c,count) && Char.is_eq(k,kind)` (`pr2/net.bend:630-634`) is the identical predicate. `Part.take`'s new-slot branch now sets `0n` for `last` (`pr2/net.bend:719-720`), matching `part->last = 0` (`pr2/net.c:301`).
- Early return: the C rejection at `pr2/net.c:302-304` precedes `part->seen = ++net->seen` (305), `part->have |=` (306), `memcpy` (307) and the `last` update (308-310), so `net->seen`, `part->seen`, `part->have`, `part->data`, `part->last` are all untouched. Bend returns `(net, None{})` with the net value unmodified (`pr2/net.bend:745-747`).
- Edge cases: `count = 1` short-circuits before `parts` (`pr2/net.c:283-285`), so single-packet messages can neither poison nor be poisoned; `count = 32` gives mask `(u64)1<<32 - 1` cast to `u32` = `0xFFFFFFFF`; duplicates re-OR the same bit and re-write the same `last`; the reader length `(count-1)*CHUNK + last` is always exactly covered by the union of accepted chunks because non-final fragments are forced to `n == PACKET` (`pr2/net.c:271-274`), so a reset `last = 0` cannot leak stale bytes. No regression found.
- `law net_whole` statement: `diff upstream_refs/bend/LAWS.bend pr2/LAWS.bend` shows one hunk, a pure insertion after line 951; the `net_whole` body is byte-identical.
- `law net_mismatch` (`pr2/LAWS.bend:953-971`) is faithful (`same -> bad -> recv.part(...) == (n, None{})`) and non-vacuous: take a part `{name=7, count=2, have=1, kind='b',…}` and an incoming `count=3`, then `same = True` and `fits = False` simultaneously. The proof term (`pr2/PROOF_net_excerpt.txt:1465-1498`) is the standard two-rewrite `Equal.sym` chain that reduces `!same || fits` to `False` and then `recv.part.go False` to `(n, None{})`; no `_` hole is left unconstrained.
- The `+packet`/`+count` non-erasure change in `Net.recv_finds` and the inlining in `Net.feeds` (`Net.packet(kind,(i+1),count,take(1017,drop(1017,d)))`, `U32.low(count)`) is internally consistent: the replaced `-next`/`-c` were erased locals, and `Net.Takes`' remaining `index`/`count` positions are type-level (erased), so `U32.low(next)` may stay.
- Trace arithmetic in `PR_DRAFTS_FOR_SUBMISSION.md:49-51` reproduces exactly against `upstream_refs/clang/net.c:295-309` (`have = 0b01 → 0b11`, `data[1017..2034)` written, `last` skipped because `1 != count-1`, then `count == count` and `have == mask(2)`, delivering `1017 + last` = 1517 or 1017). Test 6's `32 × 1017 = 32 544` and test 7's recycled-slot `last = 0` case are arithmetically right.
- Framing: "per-peer reassembly consistency and stale-length corruption … rather than a cross-peer issue" is correct and contains no cross-peer claim. `peer->parts` is only written for the peer found by `net_find` and only when `peer->known` (`pr2/net.c:283-295`); no code path can mix one peer's bytes into another's slot.

**P1 — None.**

**P2**

1. `pr2/pr2_commits.txt:13-14` and `PR_DRAFTS_FOR_SUBMISSION.md:47` — "`peer->parts` is strictly per-peer and **allocated** only for `known` peers".
   Evidence: the array is a compile-time member of every peer slot — `Part parts[8]` (`pr2/net.c:87`) — and is zeroed for every peer by `memset(peer, 0, sizeof *peer)` (`pr2/net.c:222`). Line 283 (`if (count == 1 || !peer || !peer->known) return count == 1;`) gates *use*, not allocation.
   Fix: "…is strictly per-peer (`Part parts[8]`, `clang/net.c:87`) and only *used* for `known` peers (`clang/net.c:283`)". Commit messages are immutable after merge, so this must be fixed before opening.

2. `PR_DRAFTS_FOR_SUBMISSION.md:58` — "`net_whole` covers matching acceptance and full multi-packet reassembly (with `Part.take` resetting `last = 0n` on slot open)".
   Evidence: the `net_whole` path (`Net.send → Net.recv_first → Part.take` with `same = False` on `net.Part.zero()`) opens a slot whose `last` is `0n` *before and after* the patch (`pr2/net.bend:243`, `pr2/PROOF_net_excerpt.txt:17613-17615`), so `laws.net_whole` never exercises the new reset. Nor do the two laws compose the per-fragment no-op into a per-packet-list statement; the "no corrupted reassembly" property is implied by an unstated induction.
   Fix: "net_whole covers matching acceptance and full reassembly; net_mismatch covers per-fragment rejection on count/kind disagreement; the `last = 0n` reset is exercised only by loopback test 7, not by a law."

3. `PR_DRAFTS_FOR_SUBMISSION.md:72-74` — "`bend/PROOF.bend`: both updated `laws.net_whole` and new `laws.net_mismatch` check cleanly."
   Evidence: the Bend checker result is not among the host-verified build facts, `PROOF.bend` is supplied only as a 52 KB excerpt (`pr2/PROOF_net_excerpt.txt`), and the same paragraph reports the checker halting at line 27,508 in `Map.seek.go.same`. Nothing in the packet demonstrates `ALL PROOFS CHECK` for the modified file.
   Fix: attach the transcript for the region containing `Net.recv.at` … `laws.net_mismatch` plus the exact `bendlang/bend` commit, and state explicitly that the 27,508 stop is pre-existing and out of scope.

### PR3 — `feat/lean4-consensus-laws`

**P0 — None.**

**P1**

1. `pr3/lean/KindeliaLaws/DiffAt.lean:6` (identical text in `pr3/pr3.diff`) — module header cites `clang/block.c:89-103` as a source of `diff_at`/`diff_work`.
   Evidence: in `upstream/main`, `upstream_refs/clang/block.c:89-94` is
   `int64_t x = (int64_t)height - ((int64_t)time - (int64_t)START); int64_t q = x >= 0 ? x / 1024 : -((1023 - x) / 1024);`
   — the pre-fix form that this same module proves divergent in `diff_at_counterexample_exact` (`DiffAt.lean:424-445`). The proven model `diffQ` (`DiffAt.lean:45-49`, `ux/1024 - (ux < 2^63 ? 0 : 2^54)`) is `clang/block_pr1_patched.c:89-94`, which exists in the tree only if PR1 has merged. Moreover the only cross-implementation parity theorem is `diff_at_matches_bend_q` (Bend), so no theorem establishes parity with any C source at all.
   Fix (one line, two files): cite both, e.g. "`clang/block.c:89-94` (pre-fix, modeled by `oldCWrappedQ`/`oldCWrappedMant`) and the reviewed `ux = height - (time - START)` replacement (`clang/block_pr1_patched.c:89-94`); parity proved against `bend/block.bend:106-110`". If PR3 is intended to open before PR1, say so in the header.

**P2**

1. `StackBound.lean:8-10` — SPEC is presented as a verbatim quote: "A run's stack is at most 16 bytes a unit of work and 72 a byte of its files, so 2^28 work ends first".
   Evidence: `SPEC.md:854-857` actually reads "…72 a byte of its files (measured with no call inlined, 5.33 to 15.56 a work; **not proved**), so 2^28 work ends first". The omitted parenthetical is precisely the caveat that the constants are unmeasured-as-proved.
   Fix: keep the clause or mark the elision with "…".

2. `StackBound.lean:31-32` — `def FILE_BYTES_MAX : Nat := 2 ^ 16` with docstring "Single NanoBend file size ceiling (`SPEC.md §2`: `< 2^16` bytes)".
   Evidence: `SPEC.md:57` is "| file | under 2^16 bytes |" — a strict bound. The value and the docstring disagree. No theorem uses the constant, so there is no proof impact.
   Fix: `2 ^ 16 - 1`, or rename/document it as an exclusive bound.

3. `StackBound.lean:34-37`, `PR_DRAFTS_FOR_SUBMISSION.md:96`, `pr3/lean/README.md` (StackBound row) — `BLOCK_FILE_BYTES_MAX = 2^22` attributed to "`SPEC.md §2`, `§13 Gap 26`".
   Evidence: `2^22` and `4,194,304` do not occur in `SPEC.md` (searched). The number is *derived* from `SPEC.md:52` (`block work 2^28`) and `:69` (`2^6 per byte`), which the theorem itself does — `reach_budget_le_block_file_max` proves it from those two constants. `§13 Gap 26` (`SPEC.md:987-996`) concerns *machine code* memory (2^31 − 2^27 bytes) per reached file byte, not stack.
   Fix: "derived from `SPEC.md §2` (2^6 work/byte against 2^28 block work); cf. `§13 Gap 26` for the separate code-memory budget".

4. `TxCoinFork.lean:372-388` — `stepSend` with `s.frames = []` requires `some (.account sk sc)` and returns `none` for `some (.contract _ _)` / `some .busy`.
   Evidence: `exec_send` at depth 1 (`upstream_refs/clang/exec.c:240-246`) does `Entry self = state_get(*e->root, c->self); if (self.coin < coin) fail; self.coin -= coin; state_put(...)` — no kind test; it debits whatever entry is there. The model is *stricter* than C, so the divergence can only remove behaviours (never fabricate coin), and it is reachable only if an `Inst` deploys at `tx->from` (`stepInst` at `TxCoinFork.lean:566-571` allows `addr = fromAddr`), i.e. a SHA3 preimage. Still, the README claims the model "matches `clang/exec.c:193-449`".
   Fix: state the assumption ("the sender's entry stays `USER` for the whole step-2 trace; no `Inst` retargets `tx->from`") in the module header and in the Scope Boundaries, or branch on the entry kind.

5. `TxCoinFork.lean:875-878` — `wrapAdd128 a w := (a + w) % 2^128` documented as matching `word.U128.add` at `bend/chain.bend:1225`.
   Evidence: the line number and the call are exact (`+work = word.U128.add(Link.work(parent), block.Diff.work(d))`), and `clang/chain.c:450` is exactly `l.work += diff_work(diff);`. But `bend/word.bend`, where `U128.add` is defined, is not in the audit packet, so "wraps" rather than "saturates" is asserted, not shown.
   Fix: cite the `word.U128.add` definition, or state "assumed to wrap as `word.U64.add` does".

6. `Basic.lean:154-192` — the zero-axiom `Nat.div`/`Nat.mod` layer rewrites `Nat.div.go.eq_def` / `Nat.modCore.go.eq_def` and calls `Nat.div_rec_fuel_lemma`.
   Evidence: these are `Init` implementation details, not stable public API; the `leanprover/lean4:v4.36.0` pin is load-bearing for them.
   Fix: note in `pr3/lean/README.md` that these three lemmas tie the package to the pinned toolchain.

**Independently confirmed sound (PR3):**

- Counts and names: source scan of `pr3/lean/KindeliaLaws/*.lean` finds exactly 119 `theorem` declarations — `Basic` 50, `SignGuard` 8, `DiffAt` 11, `RewardSupply` 10, `TxCoinFork` 32, `StackBound` 8 — and `VerifyAxioms.lean` lists exactly those 119 fully-qualified names, one per line, with no missing, extra, or duplicated entry. README and `PR_DRAFTS` per-module tallies (`50/8/11/10/32/8`) show zero drift, and the 9 wrapping-theorem names in `PR_DRAFTS:95` match `VerifyAxioms.lean:125-133` verbatim.
- `Total supply`: hand-recomputed Σ_{e<24} 2^26·floor(10^7/2^e) = 2^26 · 19 999 992 = 1 342 176 743 129 088, matching `TOTAL_SUPPLY` (`RewardSupply.lean:44`), `SPEC.md:560`, and `PAPER.md:453` (1,342,176,743.13 Ki, the same number rounded).
- `StackBound` arithmetic: 16·2^28 + 72·2^22 = 4 294 967 296 + 301 989 888 = 4 596 957 184 < 8 589 934 592; headroom 3 992 977 408, all three quoted figures exact. 2^28/2^6 = 2^22 exact.
- `DiffAt` negative control reproduced by hand at `ux = 2^63+1022`: `bendDiffQ` = −(2^63+1)/1024 = −2^53; `diffMant` = 2046; `diffWork` = 1 (shift ≥ 64 → 0 → floored to 1); wrapped `1023−x` = 2^63+1 → `i64Wrap` = −(2^63−1) → `q = 2^53−1`; `rem = 3070 − 2^64` → `3070`; `expo = 2^53+10 > 116` → 2^127. All six `rfl` conjuncts and both disequalities are therefore true statements, not vacuous.
- `TxCoinFork` Part 1: `creditRecv`'s contract branch (`TxCoinFork.lean:283-284`) is exactly `state_take` (`upstream_refs/clang/state.c:198-207`: slot → `BUSY`, coin returned) plus the `Call` push with `to.coin + coin` (`exec.c:265-272`); `stepRet` (`:499-508`) is exactly `exec.c:340-341` (`CONT` with `c->coin`, then pop); `stepInst` (`:566-571`) exactly `exec.c:213-219` (reject `CONT`/`BUSY`, carry `at.coin`); `stepSend` at depth > 1 debits the top frame exactly as `exec.c:247-252`; busy recipient fails exactly as `exec.c:274-275`; `txApply`'s two rollback branches mirror `exec.c:382-448` (fee + key rotation kept, body discarded). `tx_coin_conservation` is the exact Lean rendering of `bend/LAWS.bend:503-537` (`Tree.coin(after) + fees == Tree.coin(root)`), and is stated over arbitrary ledgers, hence stronger than the Bend law's `Tree.made(sets)` class.
- `BusyAligned` is a genuine invariant, not decoration: `creditRecv_preserves_busyAligned` (`:355-362`) closes the contract case with `Ledger.get_put_eq` + `addrNotInFrames_of_not_busy` + `busyAligned_put_of_not_busy`, which is precisely the `Busy`/re-entrancy discipline; `reentrant_send_to_busy_fails` witnesses the failure and the rollback (`execSteps … = none`, `txApply … = some paid`).
- Part 2: all 9 wrapping theorems are true and non-vacuous, and each matches the stated arithmetic — `inverts_iff` is exactly `wrapAdd128 a w < a ↔ 2^128 ≤ a+w` under `a < 2^128`, `1 ≤ w < 2^128`; `safe_below_2p127` is tight (the `2^127 + 2^127` witness sits exactly on the boundary); `wrapAdd128_wrap_eq`'s single-wrap hypothesis `a < 2^128 ∧ w ≤ 2^128` is sufficient.
- `SignGuard`: `SIGN_SUM = 4080` matches `clang/sign.c:26` (`#define SIGN_SUM 4080`); `signMakeVec`/`signOpenVec`/`signTopVec` mirror `sign_make` (`sign.c:73-78`), `sign_open` (`sign.c:82-92`) and `sign_key` (`sign.c:62-70`) chain-for-chain; `sign_guard_antichain` is the exact Lean form of `bend/LAWS.bend:82-88`; `sign_guard_needs_under` uses (0,1)/(1,0), both sum 1, correctly distinct.
- `PAPER.md` support for the framing is real: `PAPER.md:117-119` ("proved across mirrored clients in Bend and Lean"), `:483-484` ("the laws, … are not built yet"), `:485-486` ("The stack a run can use per unit of work is measured (under 16 bytes), not proved"). Scope Boundaries in both `PR_DRAFTS:99-102` and `lean/README.md:29-33` are therefore honest about what remains open.

### Prose & Hygiene

**P0 — None. P1 — None.**

**P2**

1. `pr3/lean/KindeliaLaws/DiffAt.lean:114` — "Exact parity theorem: **our** unsigned-shift `diffQ ux`…". First-person possessive in submitted prose; the brief calls for no invented team pronouns. (The pre-existing repo voice does use "our", e.g. `bend/LAWS.bend:893`, so this is polish, not a style break.) Fix: delete "our".

Checked and clean across `PR_DRAFTS_FOR_SUBMISSION.md`, `pr2/pr2_commits.txt`, `pr3/pr3_commits.txt`, `pr3/lean/README.md`, `pr3/pr3.diff`, `pr2/pr2.diff` and all 13 added Lean/Lake files: no absolute or home paths, no `file://`, no repository-internal tracking IDs, no ticket keys, no `TODO`/`FIXME`/`XXX`, no SPDX/copyright/licence headers, no tokens or credentials. The only personal data is the git author identity in the two commit objects, which is inherent to the commits and public by construction. Prose is proposition-first and free of hype adjectives; the only "we/our" hits are the one above and pre-existing upstream text.

---

## 3. PR3 Compact Theorem Fidelity Table

```
Module                Thms  Anchor                                   Fidelity
-------------------------------------------------------------------------------------------------
KindeliaLaws/Basic    50    Pure Init (no imports); no C/Bend law     Exact. Constructive Nat
                            counterpart; underpins SPEC §2/§9 floor   div/mod uniqueness and
                            division and Int.subNatNat bridges        Int difference bridges,
                                                                      zero axioms. 50 source
                                                                      theorems = 50 audit lines.
                                                                      Caveat: depends on Init
                                                                      internals (Nat.div.go,
                                                                      Nat.modCore.go,
                                                                      Nat.div_rec_fuel_lemma).

KindeliaLaws/          8    SPEC §4 (sum 4,080); sign.c:26,37,46,     Exact. Pointwise-≤ plus
SignGuard                   62-70,73-92; LAWS.bend sign_guard,       equal sum ⇒ a=b, and
                            sign_opens                               H^(255-d)∘H^d = H^255
                                                                     per chain and across all
                                                                     n chains. Gap (stated):
                                                                     final H(tops) key hash not
                                                                     modeled (implied by
                                                                     congruence); "forger can
                                                                     only hash forward" is the
                                                                     LAWS.bend threat model.

KindeliaLaws/DiffAt   11    SPEC §9 (q=floor(x/2^10), r, mant, expo,   Arithmetic exact; Bend parity
                            floor for x<0, min 1, cap 2^127);        exact (Diff.at.q, mant via
                            block.bend:106-110,129-154; block.c:89-94 low 10 bits). MIS-CITED:
                            (pre-fix); block_pr1_patched.c:89-94      header names block.c:89-103,
                                                                      which holds the pre-fix UB
                                                                      form this module refutes.
                                                                      No C-parity theorem exists.
                                                                      diff_expo needs level<2^32
                                                                      (LEVEL width not in packet).

KindeliaLaws/          10    SPEC §9 reward + 1,342,176,743,129,088    Exact. Formula, era-24
RewardSupply                < 2^53; block.c:81-83,132-135;           zeroing, exact supply
                            LAWS.bend reward_sum                     (hand-verified), monotone,
                                                                     const ≥24, <2^53, <2^64,
                                                                     era-23 = 1.

KindeliaLaws/         32     Part 1: SPEC §7-§8; exec.c:193-449;       Part 1 exact for USER/CONT/
TxCoinFork                  state.c:198-207; LAWS.bend tx_coin.      BUSY, state_take, Done
                            Part 2: SPEC §9 + §13 Gap 15;            restore, Inst carry-over,
                            chain.c:450; chain.bend:1225            Busy reject, rollback-to-
                                                                     paid; BusyAligned preserved;
                                                                     witnesses are real. Abstraction
                                                                     (P2): depth-1 sender must be
                                                                     USER (exec_send has no kind
                                                                     test); no stat/work/size/sig;
                                                                     trace is an input.
                                                                     Part 2 exact: (a+w) mod 2^128,
                                                                     all 9 theorems true, tight at
                                                                     2^127. word.U128.add wrapping
                                                                     asserted, not shown (P2).

KindeliaLaws/          8    SPEC §2 (2^28, 2^6/byte, 2^33); §13      Sound but assumption-laden,
StackBound                  Gap 2 (16/work, 72/file-byte);           and disclosed as such: the
                            PAPER §5                                 two rate constants are
                                                                     hypotheses, codegen check
                                                                     open. 4,596,957,184 < 2^33
                                                                     exact; 2^22 derivation exact.
                                                                     P2: quote drops "not proved";
                                                                     FILE_BYTES_MAX 2^16 vs
                                                                     "under 2^16"; 2^22 is derived,
                                                                     not a SPEC constant.

VerifyAxioms.lean     119   #print axioms over all 6 modules          Exact and complete: 1:1 with
                                                                     the 119 source `theorem`
                                                                     declarations, per-module
                                                                     50/8/11/10/32/8, no dupes,
                                                                     no omissions; host run reports
                                                                     "does not depend on any
                                                                     axioms" for 119/119.
```

**Bottom line.** PR2 is technically correct, faithfully framed as a per-peer reassembly/stale-length defect, and safe to submit once the three wording/evidence P2s are fixed (the "allocated" and `net_whole`/`last` sentences must be corrected before the commit message and PR body become immutable). PR3's mathematics holds up under hand-checking — including the constants, the counterexample model, and all nine wrapping theorems — but its `DiffAt` header attributes the proven formula to `clang/block.c:89-103`, which on `main` holds the very form the module proves wrong, and no theorem establishes parity with any C source; that is a one-line, two-file fix, but it is a fidelity claim a Kindelia reviewer will check first, so it gates submission.

---

## Auditor 2 Verbatim Output (`claude` / `claude-sonnet-5-5`)

I've now read everything in scope, so this is the final report. The only unread material is the `PROOF_net_excerpt.txt` tail (lines 1233–1522), `pr2/net.bend` and `pr2/LAWS.bend` beyond the lines I grepped, and the `Basic.lean` proofs past line 80. I read `Basic.lean` for names and counts only. The `pr2.diff` hunks cover the same content.

## 1. Verdict Summary

PR2 VERDICT: PASS (P0=0 | P1=0 | P2=7)
PR3 VERDICT: HOLD (P0=0 | P1=2 | P2=11)

P2 counts include the shared hygiene items H1 and H3 in both PRs, H2 in PR2, and H4 in PR3.

## 2. Findings

### PR2

**P0:** None.

**P1:** None.

Verified clean:
- **C and Bend parity.**
  - `part->kind` is recorded only on slot open (`pr2/net.c:299`), and `part->last = 0` is reset on open (`:301`).
  - The early `return 0` at `:302-304` precedes every mutation of `net->seen`, `part->seen`, `have`, `data` and `last`.
  - Bend's `take = Bool.not(same) || Part.fits(...)` selects `(net, None{})` before any state is touched (`pr2.diff:687-688`, `:646-648`).
  - `Part.take` on the `False{}` branch sets `last = 0n` (`:625`).
  - C's slot-open condition `!count || name != name` equals Bend's `Part.same` negation.
  - Dropping the redundant `part->count != count` from the completeness test (`pr2/net.c:311`) loses nothing, because the count is now checked on entry.
- **Struct size.** `sizeof(Part)` is unchanged: three `u32`s occupy 12 bytes, the `u8` takes one byte of the former 4-byte pad before `u64 last`, and 32,576 is consistent.
- **Edge cases.** For `count = 1..32`, out-of-order and duplicate packets, zero-length final chunk and recycled slots, I traced the code and found no regression. A duplicate of a matching fragment is idempotent.
- **`law net_mismatch`.**
  - It is non-vacuous. `same ∧ bad` is satisfiable, for example an open part with `count=2` and a packet with `count=3`.
  - It is faithful to the code path and proved by rewriting to `go(False,…)` (`pr2.diff:498-531`).
  - The `net_whole` statement is untouched (the `LAWS.bend` hunk only adds lines).
  - The `PROOF.bend` edits are mechanical `kind` threading plus explicit `Net.packet` and `U32.low(count)` terms in `Net.feeds` (`:467-477`), matching `Net.recv_finds` taking `+packet` and `+count` (`:144,:147`).
- **Framing.** Both texts say per-peer, `known` peers only, and no cross-peer claim. The 3-packet trace math is exact: 1017 + stale 500 = 1517, and 1017 when `last == 0`. The 7/7 enumeration, `32 × 1017 = 32,544` and the `LAWS.bend` versus `PROOF.bend` attribution are all correct.

**P2**
1. **Same-name stale slots are never replaced.**
   - Evidence: `pr2/net.c:302-304`. A slot with the same name but a different `count` or `kind` is dropped until it is evicted.
   - Eviction happens only by an LRU pick, and dropped packets do not refresh `seen`.
   - `net_init` leaves `net->name` at 0, so a restarted sender reuses names.
   - A restarted sender with the same `count` but a different `kind` was previously delivered with correct bytes and is now dropped. Differing `count` never completed before either.
   - Fix: add one sentence to the PR body and commit message saying this is intended. The alternative is to reopen the slot on mismatch, but that requires reproving `net_mismatch`.
2. **Line citation is off by one against the base tree.**
   - Evidence: `PR_DRAFTS_FOR_SUBMISSION.md:47` and `pr2_commits.txt:15` cite `clang/net.c:283-295`. Those are patched-file lines; upstream is 282-294 (`upstream_refs/clang/net.c:282,295`).
   - Fix: cite function names, or say "after this change".
3. **The 7-test suite is not part of the PR.**
   - Evidence: `PR_DRAFTS_FOR_SUBMISSION.md:62-71`. The diff contains no test file.
   - Fix: say the tests are local, or attach the harness.
4. **Line-width style.**
   - Evidence: the `net_mismatch` conclusion at `pr2.diff:27` is about 96 columns, while neighbouring upstream law lines wrap at 80.
   - Fix: wrap it.

### PR3

**P0:** None.

I checked and found no unsoundness or vacuity.
- **`TxCoinFork` Part 1.**
  - `stepSend`, `creditRecv`, `stepRet` and `stepInst` match `exec.c:230-277`, `:340-346`, `:193-226` and `state.c:198-207`.
  - Re-entrancy rejection matches `exec.c:274-275`.
  - Rollback to `paid` matches `tx_apply` (`exec.c:394-400,439`).
  - The witnesses recompute correctly. The nested-call witness yields 390 / 70 / 105 with total 565 = 575 − 10, and the re-entrancy witness fails on the second `send 10`.
  - Quantifying over all traces over-approximates, which is sound.
- **Part 2.**
  - `wrapAdd128` matches `clang/chain.c:439,450` and `chain.bend:1225`.
  - `inverts_iff` has correct and sufficient hypotheses, and both witnesses are exact.
  - `safe_below_2p127` follows from `w ≤ 2^127`, and SPEC §9 caps work at 2^127 and says Gap 15 "needs 2^127 hashes".
- **`StackBound`.**
  - 16·2^28 + 72·2^22 = 4,596,957,184 < 2^33 = 8,589,934,592, with headroom 3,992,977,408.
  - `REACH_WORK_PER_BYTE = 2^6` and the block work 2^28 match SPEC §2.
- **`DiffAt`.**
  - The counterexample arithmetic is correct: `1023 − x = 2^63+1` wraps to `−(2^63−1)`, so `q = 2^53−1`, `mant = 3070` and `work = 2^127`.
  - `diffWork` matches `block.c:97-103`, and `bendDiffQ` matches `block.bend:106-112`.
- **Counts.** 50 + 8 + 11 + 10 + 32 + 8 = 119, with a one-to-one match to `VerifyAxioms.lean` lines 15-143, and the README lists the right names.

**P1**
1. **Motivation is misattributed to `PAPER.md`.**
   - Evidence: `lean/README.md:3`, `PR_DRAFTS_FOR_SUBMISSION.md:85` and the PR body say `PAPER.md` "§1.4, §5 calls for consensus proofs mirrored in both Bend and Lean so that protocol safety does not rest on a single typechecker".
   - `PAPER.md:117-121` says only that consensus is designed to be "proved across mirrored clients in Bend and Lean". `PAPER.md:483-484` lists those proofs as not built yet. Neither section states the "single checker" rationale.
   - Fix: write "`PAPER.md` §1.4 plans Lean proofs alongside Bend; §5 lists them as not yet built", and drop the rationale or present it as the author's own.
2. **`DiffAt` describes `clang/block.c:89-103` as the code it models, and that code only exists after PR1.**
   - Evidence: `DiffAt.lean:6-7,43-44` cite `block.c:89-103` and call `diffQ` the "overflow-free C formula".
   - On upstream main, `upstream_refs/clang/block.c:90-92` is the signed formula that `diff_at_counterexample_exact` proves divergent. The formula `diffQ` models appears only in `block_pr1_patched.c:90-92`.
   - PR3 states no dependency on PR1, and the "pre-fix" wording assumes PR1 is merged.
   - Fix: either state "stacked on PR1" in the body and docstrings, or cite `bend/block.bend` and describe the C formula as the one proposed in PR1.

**P2**
1. **ℕ versus u64 is unstated.**
   - Evidence: `TxCoinFork.lean:42,55-58` use `Nat`. The `tx_coin` law (`LAWS.bend:478,503-537`) is modulo 2^64, justified by `reward_sum`.
   - The README `Scope Boundaries` (`:19`) omit this. The supply bound in `RewardSupply` is not linked to the ledger.
   - Fix: add one sentence.
2. **Bend wrapping is unverifiable here.**
   - Evidence: `word.U128.add` is not defined in `upstream_refs`. The claim at `TxCoinFork.lean:877` and `PR_DRAFTS_FOR_SUBMISSION.md:95` that it wraps is therefore unverifiable from the supplied files.
   - The C side (`u128 +=`) is verified.
   - Fix: cite the `word.bend` definition.
3. **`fork_choice_*` names overstate scope.**
   - Evidence: `TxCoinFork.lean:892-973` prove single-step modular addition only. The `l.work > best.work` comparison, tie-breaking and chain-level folds are not modelled.
   - Fix: state this in README `:20`, or rename the theorems `wrapAdd128_*`.
4. **Gap 26 status is not disclosed.**
   - Evidence: the README table and `StackBound.lean:34-36` cite Gap 26. SPEC Gap 26 (`SPEC.md:987-994`) is about machine-code memory (156 and 111 bytes of code per file byte), which is unproved and not modelled.
   - Only Gap 2 is named as open (`README.md:21`).
   - Fix: add Gap 26 to the open list.
5. **`StackBound` hypothesis is stronger than SPEC's measurement.**
   - Evidence: `StackBound.lean:81-87` assume a per-frame `f ≤ 16·w`. SPEC Gap 2 reports a measured ratio of 5.33–15.56 per unit of work, not proved.
   - The theorem is arithmetic on assumed constants.
   - Fix: say so plainly in the module header and README.
6. **Dead definition.** `StackBound.lean:32` defines `FILE_BYTES_MAX` and never uses it. Remove it.
7. **`level` hypothesis.**
   - Evidence: `DiffAt.lean:262-264` need `level < 2^32`, which matches C's `u32 LEVEL` (`tx.c:70`). SPEC §2 and `bend/block.bend:117` have a `U64` `level`.
   - The README row omits the hypothesis.
   - Fix: name it in the README.
8. **`SignGuard` stops at the per-chain tops.** `sign_opens_all_chains` proves the open of a signature equals the vector of chain tops, not the final key hash that `LAWS.bend:58-62` states. The README should say the key hash is unmodelled.

### Prose & Hygiene

No leaked local paths, tokens, SPDX or copyright headers, internal tracking IDs or invented team pronouns turned up in the Lean tree, the diffs or the commit messages. My grep over `pr3/lean` found none, and `.gitignore` and `lakefile.toml` are clean.

**P2**
- **H1 [both].** `PR_DRAFTS_FOR_SUBMISSION.md:3` ("Prepared for blinded pre-submission audit… Do not open…") is internal text. Strip it before pasting any body.
- **H2 [PR2].** The branch name `fix/net-recv-part-spoof-kind` implies spoofing, which the body explicitly disclaims. Rename it, for example `fix/net-recv-part-consistency`.
- **H3 [both].** `pr2_commits.txt:2-3` and `pr3_commits.txt:2-3` carry a personal name and email that become public on push. Confirm that is the intended identity.
- **H4 [PR3].** "119 public theorems" (`README.md:7`, draft `:85`) counts about 70 arithmetic helpers, including 50 in `Basic`. Lead with the roughly 15 headline laws. The zero-axiom list is also repeated four times (README, draft, commit, `VerifyAxioms`). Keep it once.

## 3. PR3 Compact Theorem Fidelity Table

| Module | Fidelity vs SPEC and C/Bend | Gaps |
|---|---|---|
| `Basic` (50) | Pure arithmetic helpers; no protocol claim. | Counted as "theorems" (H4). |
| `SignGuard` (8) | `sign_guard` and `SIGN_SUM = 4080` match SPEC §2, §4 and `LAWS.bend:82-88`. Hash chain matches `sign.c:46,75,87`. | Stops at the tops, with no key hash (P2-8). |
| `DiffAt` (11) | Exact against `block.bend:106-154` and the PR1-patched `block.c`. The counterexample is correct against upstream `block.c:90-92`. | Depends on PR1 (P1-2). `level < 2^32` is unstated in the README (P2-7). |
| `RewardSupply` (10) | Matches `block.c:81-83,132-135`, SPEC §9, PAPER §3.8 and `reward_sum` (`LAWS.bend:213-227`). Exact total 1,342,176,743,129,088. | None. |
| `TxCoinFork` (32) | Part 1 is faithful to `exec.c:193-449`, `state.c:198-207` and SPEC §7–§8 as an over-approximation over arbitrary traces. Part 2 matches `chain.c:439,450` and `chain.bend:1225`, with an exact and tight inversion threshold. | ℕ versus u64 (P2-1). Bend wrap unverified (P2-2). Single-step scope (P2-3). |
| `StackBound` (8) | Numerics exact (SPEC §2, Gap 2, Gap 26). Kernel arithmetic is correct. | Conditional on assumed constants (P2-5). Gap 26 not disclosed as open (P2-4). Dead `FILE_BYTES_MAX` (P2-6). |
| `VerifyAxioms` | One-to-one with all 119 public theorems (lines 15-143), 50/8/11/10/32/8, matching the README. | None. |
