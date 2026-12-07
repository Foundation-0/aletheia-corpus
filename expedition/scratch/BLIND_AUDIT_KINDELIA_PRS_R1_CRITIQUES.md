# Blinded 2-Architecture Pre-Submission Audit Raw Critiques — `kindelia/Kindelia` 3 PRs (R1)

- **Date:** `2026-12-05 UTC`
- **Target Fork Branches (`ahrazzle/Kindelia` vs `kindelia/Kindelia:main` @ `9ea000c4` / latest `034f4b09`):**
  - PR 1: `fix/diff-at-overflow-and-type-root-oob @ 67604bff1154fc3b33ad3c0d1a9afdee5c2b6283`
  - PR 2: `fix/net-recv-part-spoof-kind @ 32a2e2a504f8f2e708b07e59b883f580f05e33f6`
  - PR 3: `feat/lean4-consensus-laws @ 61b4ee6d4c8007ce7383310f560823550a0bb999`
- **Prompt Blindness:** Verified `CLEAN_PROMPT=1` (`0` model/vendor/tier/CLI/internal-ID/host-path/license tokens).
- **Auditor 1 (`qwen` CLI, `qwen4-max`):** `--read-only` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`), `rc=0`, `646.9s`, `69` turns / `69` RO tool calls.
- **Auditor 2 (`claude` CLI, `claude-opus-5-5`):** `--read-only --thinking low` (`-p --model claude-opus-5-5 --effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`), `rc=0`, `221.4s`, `62` turns / `46` RO tool calls (`H4` N/A — non-RL/non-inference C/Bend/Lean protocol verification, `h4=PASS`).

---

## Auditor 1 Verbatim Output (`qwen` / `qwen4-max`)

Audit complete. I verified PR1/PR2 by reading the patched C/Bend against the upstream references (not by execution), and PR3 by checking every definition/theorem against `SPEC.md`, `PAPER.md`, `LAWS.bend`, and the C/Bend code. Host build/axiom facts for PR3 are taken as given per the brief.

---

## 1. Verdict Summary

- `PR1 VERDICT: PASS (P0=0 | P1=0 | P2=0)`
- `PR2 VERDICT: PASS (P0=0 | P1=0 | P2=1)`
- `PR3 VERDICT: HOLD (P0=0 | P1=3 | P2=2)`

---

## 2. Findings

### PR1 — `fix/diff-at-overflow-and-type-root-oob`
**None (all severities).**

Evidence supporting PASS:
- `diff_at` (`pr1/block.c:89-94`): `ux = height - (time - START)` is u64 modular; `q = (int64_t)(ux>>10) - ((ux>>63) ? 1<<54 : 0)` yields `floor(toInt64(ux)/1024)` for every u64 (negative branch: `(t>>10) - 2^53` for `ux = 2^63 + t`). `q ∈ [-2^53, 2^53-1]`; with `LEVEL` a `u32` (confirmed `upstream_refs/tx.c:70`) and `START` a `u64` (`tx.c:69`), `(int64_t)LEVEL + q - 10` cannot overflow. `mant = 1024 + (ux & 1023) ∈ [1024,2047]`. Bit-for-bit equal to `Diff.at`/`Diff.at.q` (`upstream_refs/block.bend:106-127`). No signed overflow, shift UB, or promotion bug remains.
- `diff_work`/`diff_meets` (`block.c:97-127`, unchanged): shifts guarded to `[0,116]` / `[1,63]`; `-expo` and `256-expo` cannot overflow int64 given the expo range; u128 carry accumulation `< 2^75`. Parity with `Diff.work`/`Diff.meets` holds, including the unsaturated `mant*2^expo` meets-test (SPEC §9 "nothing … capped") and the `expo ≥ 256` → all-limbs-zero case.
- `type_root` (`pr1/nanobend.c:1355-1361`): early `!type_own(t)` return prevents forming `&SAME[t - L.types_from]` for `t < types_from`. `type_own` (`:1349-1350`) short-circuits `t >= types_from` before the subtraction; `types_own == 0` ⇒ false; `SAME == NULL` only occurs after `load_shut` memsets `L` (`:893-898`), so `types_own == 0` and the guard returns before any `SAME` read. The only other `SAME[...]` write, `type_equal:1383`, is reached only when `A.tag >= SUM && type_own(a) && type_own(b)` (`:1377`); `tag < SUM` returns first. `type_new:1110-1111` guards `if (SAME)` and indexes a fresh `t >= types_from`. No sibling OOB pattern remains.
- Draft/commit numbers check out: `x = -2^63+1022` ⇒ old `1023-x = 2^63+1` overflow, wrapped `q = 2^53-1`, `mant = 3070`, `expo = 2^53+10`, `work = 2^127`; Bend `q = -2^53`, `mant = 2046`, `expo = -2^53+11`, `work = 1`. The 1,024-value overflow interval and the ~16 GiB OOB offset (`4294967273*4`) are correct.

### PR2 — `fix/net-recv-part-spoof-kind`
**P0: None. P1: None.**

**P2-1 — Imprecise file attribution for `net_whole` change.** `pr2/pr2_commits.txt:24-25` and `PR_DRAFTS_FOR_SUBMISSION.md` (PR2 "Changes" bullet) say "bend/LAWS.bend & bend/PROOF.bend: update net_whole for the added Part field". The `net_whole` *law statement* in `LAWS.bend:935-950` is unchanged (it never mentions `Part` fields); only the `laws.net_whole` *proof term* in `PROOF.bend` was updated, and `LAWS.bend` only gains `net_mismatch`. Minimal fix: attribute the `net_whole` proof update to `PROOF.bend` alone.

Evidence supporting PASS (C `net_recv` ↔ Bend `Net.recv*`/`Part.take*` parity):
- Validation parity: C `n<7 || count==0 || count>32 || index>=count || (index+1<count && n!=PACKET)` (`pr2/net.c:267-270`) ↔ Bend `whole && some && index<count && (last || has(PACKET))` after `take(PACKET)` (`net.bend:838-848`); UDP truncation makes "exactly 1024" ≡ "≥1024".
- Slot select/evict: first open name-match else first strict-min `seen` (`net.c:280-289` ↔ `Part.find.go`/`Part.old`, `net.bend:636-676`).
- Open/reset sets `kind`, `have=0`, `last=0` (`net.c:291-296` ↔ `Part.take` same=False, `net.bend:716-720`); mismatched `count`/`kind` returns before touching `seen/have/data/last` (`net.c:297-298` ↔ `recv.part.go` False branch `(net, None{})`, `net.bend:741-742`). `seen` incremented only on accept, both sides.
- Completion: C `(u32)(((u64)1<<count)-1)` is correct at `count==32`; Bend `full` line is unchanged upstream and `count≤32` (incl. 32) is covered by the `net_whole` proof (`Net.whole_more`, `le : 2n+p ≤ 32`). `Part.take.go`'s extra `is_eq(c,count)` is redundant-but-equivalent given the gate. Post-completion both retain `name/kind/have/last/data`, zero `count/seen`.
- Edge cases preserved: out-of-order fragments, `count==1` (no part, delivered regardless of peer), zero-length final chunk (`last=0`), duplicate retransmission (idempotent `have`, `last` refreshed), recycled slots (reset). `memcpy` bounded by `32*1017`. No new DoS/eviction/starvation vector (mismatched packets cannot refresh `seen`).
- `law net_mismatch` (`LAWS.bend:955-971`) is non-vacuous (e.g. open part `count=2,kind='b'` vs packet `count=3`) and faithful; proof `laws.net_mismatch` (PROOF excerpt L1417-1447) reduces `same=True → take = fits`, `bad → fits=False → (n,None{})`. Sound.
- The 3-packet spoof reproduces on the old code exactly as the draft describes (stale `last=500` ⇒ 1,517 bytes tagged `'t'`; fresh slot ⇒ truncated 1,017). `u8 kind` fits the 4-byte padding before `u64 last` (sizeof unchanged).

### PR3 — `feat/lean4-consensus-laws`
**P0: None.**

**P1-1 — Fork-choice "saturating u128" presented as protocol behavior; upstream wraps.** `TxCoinFork.lean:11` and `:391` label Part 2 "Saturating `u128` fork-choice work accumulation (`SPEC.md §9`, `§13 Gap 15`)"; `README.md` (TxCoinFork row) and the PR3 draft list `fork_choice_sat_u128_mono`/`_strict_inc` as consensus laws. But upstream does **not** saturate: `upstream_refs/chain.c:450` is `l.work += diff_work(diff);` (plain wrapping u128) and `upstream_refs/chain.bend:1225` is `word.U128.add(Link.work(parent), block.Diff.work(d))` (modular). `SPEC.md:913` (Gap 15) leaves this open ("a sum that wrapped would turn the choice over. It needs 2^127 hashes"); `LAWS.bend`'s fork-choice law `most_work:859` is about the *selection* being maximal, not saturating accumulation — there is no corresponding Bend law. The `satAdd128` theorems are mathematically true, but as framed they verify a proposed hardening, not the protocol. Minimal fix: state explicitly in the module header/README/PR body that `chain.c:450`/`chain.bend:1225` currently wrap and `satAdd128` models a *proposed* cure for Gap 15 (or formalize the actual wrapping accumulator). The included `wrapping_u128_can_invert_fork_choice` witness is honest but does not disclose that wrapping is the shipped behavior.

**P1-2 — Block-level stack corollary assumes a single file; multi-file runs exceed the hypothesis.** `StackBound.lean:156` requires `hfile : tr.fileBytes ≤ FILE_BYTES_MAX` with `FILE_BYTES_MAX = 2^16` (`:28`). SPEC §2 prices `reach` at `2^6`/byte against `2^28` block work, so a run may load up to ~`2^22` file bytes (≈64 full files), not one `<2^16` file. The doc comment at `:144` ("Even with up to 16 full-sized files (`2^20` bytes total)…") is an unproved aside and 16 is not the protocol maximum. `README.md` (StackBound row + Scope Boundaries) and the PR3 draft present "block-level `< 2^33` headroom" without the single-file caveat. The bound itself still holds at `2^22` (`16*2^28 + 72*2^22 = 4,596,957,184 < 2^33`), so this is a scope/coverage gap, not a false inequality. Minimal fix: prove the corollary for `fileBytes ≤ 2^22` (the reach budget) or add a multi-file theorem, correct the "16 files" comment, and note the restriction in README/PR body.

**P1-3 — "every public theorem" / "all 35 public theorems" is inaccurate.** `VerifyAxioms.lean:4` claims "Axiom audit for every public theorem in `KindeliaLaws`"; the PR3 draft and README say "all 35 public theorems". Only the 35 headline theorems are listed. There are ~60+ additional public theorems not audited: all of `Basic.lean`'s public helpers (e.g. `nat_div_mod_unique`, `int_subNatNat_add`, `int_subNatNat_le`, `opt_some_inj`, `ite_true_eq`, …), `SignGuard.Byte.ext`/`ByteVec.sum_le_of_under`/`hashChain_add`, `DiffAt.diffUx_lt_u64`/`mul_1024_q_shift`/`mul_1024_q_half`, `TxCoinFork.Ledger.totalCoin_put_some`/`_put_none`/`totalCoin_credit`/`totalCoin_debit`, and `StackBound.nat_le_max_right`/`CallTrace.depth_le_peak`/`nat_max_le_of_le`. Practical risk is low (the 35 depend on most helpers, so axioms would propagate), but the completeness claim is false. Minimal fix: reword to "all 35 headline theorems" or add the remaining public lemmas to `VerifyAxioms.lean`.

**P2-1 — `Defn`/`Hash` modeled as infallible `noop`.** `TxCoinFork.lean:269` comments "represents `Defn` and `Hash`, which leave account/contract coin unchanged". They are coin-neutral (correct), but in SPEC §8 they can fail (load failure / out of work), triggering rollback. Conservation is unaffected because `tx_coin_conservation` quantifies over the generic rollback branch, so this is a doc/abstraction nit, not a soundness gap. Optional: note that `Defn`/`Hash` may still fail and that failure is covered by the rollback case.

**P2-2 — README RewardSupply table incomplete.** `README.md` lists 7 reward theorems while `VerifyAxioms.lean` audits 10 (`reward_sum_mono`, `reward_sum_le_total`, `total_supply_lt_2p53` omitted from the table). Not false, just incomplete; optional to add them.

### Prose & Hygiene (all 3 PRs)
**None.** Grep across titles, bodies, commit messages, and `lean/` found zero internal tracking IDs, zero local host filesystem paths, zero secrets/tokens, and zero licensing/LICENSE/Copyright/SPDX mentions. (The only "internal" hit is legitimate prose in upstream `PAPER.md:390`, not a PR artifact.) `lean/.gitignore` is just `.lake/`. Prose is concise, mechanism-grounded, and free of marketing hype or invented team pronouns. Author identity in commits is a normal git identity, not a leak. The PR2 `net_whole` wording nit is recorded under PR2 (P2-1).

---

## 3. PR3 Compact Theorem Fidelity Table

| Module | Fidelity vs SPEC + C/Bend |
|---|---|
| `Basic.lean` | Faithful constructive `Nat`/`Int` helpers (div/mod uniqueness, `subNatNat` bridges); no protocol content; sound, zero-axiom (host-verified). |
| `SignGuard.lean` | Faithful to SPEC §4 / `sign.c` / `sign_guard`+`sign_opens`: sum 4080, `H^255` chains, pointwise antichain, explicit `Byte < 256`; `sign.c:46` citation exact. |
| `DiffAt.lean` | Faithful to `block.c` `diff_at`/`diff_work` + `block.bend` `Diff.at.q`/`Diff.work` + `diff_least`: all-u64 floor/parity, mant `[1024,2047]`, expo overflow-freedom (`level<2^32`), `1≤work≤2^127`, counterexample exact. |
| `RewardSupply.lean` | Faithful to SPEC §9 / `block.c:132-135` / `reward_sum`: exact supply `1,342,176,743,129,088`, era≥24 zero, `<2^53`/`<2^64`; citations exact. |
| `TxCoinFork.lean` Part 1 (coin) | Faithful at coin level to SPEC §7–§8 / `tx_coin` (fee+rotate, Send/Inst/self-send/underflow, rollback); finite-ledger abstraction disclosed in README. |
| `TxCoinFork.lean` Part 2 (fork) | **DRIFT (P1-1):** `satAdd128` models saturation; upstream `chain.c:450`/`chain.bend:1225` wrap; SPEC Gap 15 open; no matching `LAWS.bend` law; framing overstates protocol fidelity. |
| `StackBound.lean` | Invariant faithful to Gap 2 constants (16/work, 72/file-byte, `2^33` guard); **block corollary restricted to single file ≤2^16 vs multi-file reach budget ~2^22 (P1-2)**; "16 files/2^20" comment unproven/non-maximal. |
| `VerifyAxioms.lean` | 35 headline theorems all `[]`; **"every public theorem" claim inaccurate — ~60+ public lemmas unaudited (P1-3)**. |

**Bottom line:** PR1 and PR2 are technically sound and ready to submit (PR2 has one optional wording polish). PR3's proofs are mathematically correct and zero-axiom, but three fidelity/coverage claims must be corrected before submission: disclose that upstream fork choice *wraps* (saturation is proposed), extend/caveat the stack bound for multi-file runs, and fix the "every public theorem" overclaim.

---

## Auditor 2 Verbatim Output (`claude` / `claude-opus-5-5`)

Two of the three PRs need changes before you submit: PR1 is ready, PR2 needs a wording fix, and PR3 has one blocker. Everything below comes from reading the files only. I did not build or run anything, and I took your host results for PR3 (`lake build`, axioms, `leanchecker`) as given.

**Checks that came out clean:**
- **PR1 `diff_at`:** For every `u64`, `(ux>>10) − 2^54·[ux≥2^63]` equals Bend's `−((1023−ux) mod 2^64 >> 10)`, because 2^64/1024 = 2^54 exactly. `q` stays in [−2^53, 2^53−1], so the exponent can't overflow for any `u32` `LEVEL`.
- **PR1 `diff_work` / `diff_meets`:** Neither has any shift or overflow undefined behaviour (UB).
- **PR1 `type_root`:** The fix is complete. `type_equal` (`nanobend.c:1383`) writes `SAME[a − L.types_from]` only after `type_own(a) && type_own(b)` passed, and `nanobend.c:1111` is guarded by `if (SAME)`.
- **PR1 draft numbers:** `q`, `mant`, `expo`, `work`, 3070, 2^127, 4294967273 and "≈16 GiB" all recompute correctly.
- **PR2 code:** The C and Bend changes behave the same, and nothing regresses for out-of-order fragments, `count` 2..32 (`(u64)1<<32` is safe), zero-length final chunks, retransmits or recycled slots. Sender names come from a counter (`net.c:234`), so honest messages never collide on `kind`. Adding `kind` doesn't grow `sizeof(Part)`.

1. **Verdict Summary**
   - `PR1 VERDICT: PASS (P0=0 | P1=0 | P2=1)`
   - `PR2 VERDICT: HOLD (P0=0 | P1=1 | P2=3)`
   - `PR3 VERDICT: HOLD (P0=1 | P1=2 | P2=5)`

2. **Findings**

**PR1**
- P0: None. P1: None.
- **P2** `PR_DRAFTS_FOR_SUBMISSION.md:11`: "on `time - START` when `time` lies near 2^63" is imprecise.
  - The signed subtraction overflows whenever `(int64)time − (int64)START` falls outside the `int64` range, for example `time ≥ 2^63` with `START > 0`.
  - The outer `height − (...)` can overflow too.
  - The `(int64_t)` casts themselves are implementation-defined, not UB.
  - Fix: say "the signed subtractions on `height`, `time` and `START` can also overflow".

**PR2**
- P0: None.
- **P1: the security impact is overstated.** This is in `PR_DRAFTS_FOR_SUBMISSION.md:41-45` and `pr2/pr2_commits.txt:10-12`.
  - Parts are per peer (`peer->parts`, `net.c:286-295`) and only a `known` peer gets one.
  - A peer that can send the 3-packet sequence could just send a well-formed `'t'` message with any bytes.
  - The stale `last` and data come from that same peer's own earlier message.
  - So no other peer can spoof a `kind` or read anyone else's data. What the fix restores is reassembly consistency.
  - Fix: replace "spoofed-kind delivery" with something like "a peer's fragments could reassemble with an inconsistent count/kind and a stale length". Make the same change in the commit message.
- **P2** `LAWS.bend:955-971`: `net_mismatch` is not vacuous (`same ∧ bad` can hold), but it is essentially true by unfolding `Net.recv.part.go`. It doesn't cover the other half of the fix: matching fragments still being taken, and `last = 0` on a fresh slot. Suggest a companion law, or a sentence in the body.
- **P2** `pr2.diff:451-463` (`Net.feeds`): this hunk rewrites `next`/`rest`/`c` into explicit terms without explanation. It is presumably forced by `Net.recv_finds` now taking `+packet`/`+count`; say so in the body.
- **P2** `PR_DRAFTS_FOR_SUBMISSION.md:57`: the body says "all 7 tests pass" but lists 6. Fix the count or add the missing test.

**PR3**
- **P0: the fork-choice section describes behaviour upstream doesn't have.**
  - Where: `TxCoinFork.lean:11-14, 391-452`, `README.md:13`, `PR_DRAFTS_FOR_SUBMISSION.md:80`, `pr3_commits.txt:21-22`.
  - These present saturating `u128` work addition as the protocol rule, citing SPEC §9 and §13 Gap 15.
  - Upstream wraps: `chain.c:450` has `l.work += diff_work(diff)` and `chain.bend:1225` has `word.U128.add(...)`.
  - Gap 15 accepts the 128-bit sum on the grounds that wrapping "needs 2^127 hashes". It doesn't prescribe saturation.
  - So `fork_choice_sat_u128_mono` and `fork_choice_sat_u128_strict_inc` prove facts about a function that isn't in either client.
  - `wrapping_u128_can_invert_fork_choice` only shows `0 < 2^128−1`.
  - Fix (pick one):
    - Model the wrapping `(a+w) % 2^128` and prove that, while `a + w < 2^128`, it equals `a + w` and grows strictly.
    - Or label the saturating version a proposal that is not upstream behaviour, and drop the "Gap 15" protocol framing everywhere.
- **P1: the stack corollary uses the wrong file-size limit.** This is in `StackBound.lean:27-28, 143-156`, `README.md:14,20` and `PR_DRAFTS:81`.
  - `hfile : tr.fileBytes ≤ 2^16` uses the per-file limit.
  - SPEC Gap 2 bounds stack by "72 a byte of its files", meaning every file a run reaches.
  - Reach costs 2^6 work per byte, so 2^28 work allows up to 2^22 file bytes. Gap 26 gives an example: 226 × 15,164 = 3,427,064 bytes.
  - The docstring's "16 files (2^20)" is arbitrary.
  - Fix: use `2^22` for the bound. The result still holds: 16·2^28 + 72·2^22 = 4,596,957,184 < 2^33. Then reword the README and draft to match.
- **P1: coin conservation overclaims contract calls.** This is in `TxCoinFork.lean:186-187`.
  - The docstring claims conservation "including ... contract calls".
  - The model has no contract main execution, no Busy marking, and no contract `Send` nested inside a call.
  - Bend `tx_coin` (`LAWS.bend:498-502`) does cover "a contract's main".
  - Fix: drop "contract calls" and add the gap to the README Scope Boundaries.
- **P2** `TxCoinFork.lean:6,315`: the `clang/exec.c:375-448` citation can't be checked against the staged refs (the staged `tx.c` has no fee logic). Verify it against upstream or remove the line numbers.
- **P2** `DiffAt.lean:372-373`: the docstring says "at most 2^127", but `diff_work_ge_one` proves only `≥ 1`.
- **P2** `DiffAt.lean:16-17, 381-391`: `diff_at_counterexample_exact` is described as witnessing the C-vs-Bend split, but it only evaluates the correct formula and never models the old C. Either rename it "reference values" or add a model of the old C and prove the mismatch.
- **P2** `VerifyAxioms.lean:5` and the draft's "all 35 public theorems": some public lemmas are not listed. Examples: `Byte.ext`, `hashChain_add`, `Ledger.totalCoin_put_*`, `totalCoin_credit`/`totalCoin_debit`, `CallTrace.depth_le_peak`, `diffUx_lt_u64`, `mul_1024_*`. Fix: say "35 headline theorems", or list them all.
- **P2** `README.md:12`: the table leaves out `reward_sum_mono`, `reward_sum_le_total` and `total_supply_lt_2p53`, although all three are among the 35 audited theorems.

**Prose & Hygiene**
- P0: None. P1: none beyond the two wording items above (PR2 impact, PR3 saturation).
- **P2:** "literally zero axioms" appears in `pr3_commits.txt:8-9` and `DiffAt.lean:10`. Drop "literally".
- **Hygiene is clean:**
  - No local paths, tracking IDs, secrets, or mentions of licensing anywhere in the drafts, `lean/` or commit bodies.
  - Commit author lines carry a personal work email. That is normal git metadata; just confirm it's the identity you want on upstream.

3. **PR3 Compact Theorem Fidelity Table**

| Module | Fidelity vs SPEC + C/Bend |
|---|---|
| SignGuard | Matches SPEC §4, `sign.c:37-90` and LAWS `sign_guard`/`sign_opens` (SIGN_SUM 4080, `Bytes.under`, hash chain). Bytes carry `< 256`. The opening is proved per vector of chain tops; the final `H(tops)` follows by congruence. |
| DiffAt | Matches `block.bend:106-154` and the patched `block.c:89-103` for all `u64` inputs and all `level < 2^32`: q, mantissa, exponent, the >116 cap, and the negative shift-or-1 floor. Nits: the `ge_one` docstring and the "counterexample" label. |
| RewardSupply | Matches SPEC §2/§9 and `block.c:132-135` (`>>` era, 0 from era 24, total 1,342,176,743,129,088 < 2^53). `Reward.sum` matches `LAWS.bend:213`. |
| TxCoinFork (coin) | Fee step, Send (new account `key = addr`, busy fails, send to self), Inst (keeps the account's coin) and rollback match SPEC §7-§8. Contract-main calls are not modeled (P1). |
| TxCoinFork (fork) | **Drift (P0):** upstream `chain.c:450` and `chain.bend:1225` wrap `u128`; nothing saturates. |
| StackBound | The induction is sound and its premises are stated. The `hfile ≤ 2^16` premise is per-file but should cover all files a run reaches (≤ 2^22 at 2^6 work/byte); P1. |
| VerifyAxioms | Covers the 35 headline theorems; "every public theorem" is inaccurate (P2). |
