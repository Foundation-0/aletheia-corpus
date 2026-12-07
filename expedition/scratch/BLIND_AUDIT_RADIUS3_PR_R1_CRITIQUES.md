# Blinded 2-Architecture Tier-P1 Audit Critiques: `79jke/radius-three-parity` Fork PR R1 (`2026-12-05`)

- **Audit Scope:** Pre-submit blinded 2-architecture Tier-P1 audit (`SOP-11` / `SOP-23` / `SOP-24` / `profiles/council-router.md`, pure Lean 4 + math non-RL domain, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/radius3_pr_r1_audit/`, `MANIFEST.sha256: e5703ee3d395833f811f99ec5bd6a3cc99e007262fe28f6e4d68567680c863f5`, `8` files, `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, deleted post-verdict `SNAP_GONE=1`).
- **Pareto Model DB Selection (`select_pareto_model.py --task full_audit --domain lean_c --json`):**
  - Slot 1: `hermes` / `deepseek/deepseek-v4.1-flash-1017` (`P1_high_pareto_workhorse`, eastern, `zdr_private_ok=true`, off-peak UTC `12Z`)
  - Slot 2: `claude` / `claude-sonnet-5-5` (`P1_high_pareto_workhorse`, western, non-RL pure Lean, `zdr_private_ok=true`)
- **Audited Targets:**
  1. Fork branch `ahrazzle/radius-three-parity @ fix/kernel-alternating-and-fourth-rule` (`8c2661929b5494a979aa2356872c4c956c1ad80b`, diff vs `79jke/radius-three-parity @ 5cca0557a2e932dde80534dd6ba2b028c193719d`, `4` files `+905/-3`; `README.md`, `paper/*`, `lean-toolchain` untouched)
  2. PR draft `$HOME/Projects/expedition/scratch/PR_DRAFT_RADIUS3_PARITY.md` (`sha256:2fe8e84c522f9213408ff6e05ae2727095347d55376c039d915a1649fa3fae7b`)
  3. Build receipt `$HOME/Projects/expedition/scratch/RADIUS3_PR_BUILD_RECEIPT.md` (`sha256:3d7490f4dd0532445bfea3237b577a85d18b72fad75a6897682542f991e0d74d`)
- **Prompt Blindness Verification:**
  - `PROMPT.md` (`4839 B`, `sha256:e65d00f299d8ec0224f324218eff3064a539d767d71b91a3196bb6923bae3ecd`) passed zero-hit blindness scan (`BLINDNESS_SCAN=CLEAN`, `0` hits for model/vendor/tier/CLI/internal-ID/host-path tokens); `ext_worker_run.py --dry-run` confirmed `route=PASS h4=PASS` on both launchers.

---

## 1. Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, RO Snapshot)

- **Invocation:** `ext_worker_run.py --cli hermes --read-only --model deepseek/deepseek-v4.1-flash-1017 --scope pure-lean --cwd $HOME/.cache/aletheia-snaps/radius3_pr_r1_audit --timeout 600` (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, `route=PASS h4=PASS`; note an initial run without the `deepseek/` prefix returned HTTP 404 in `12.6s` before re-running with the canonical provider-prefixed `deepseek/deepseek-v4.1-flash-1017`)
- **Telemetry:** `rc=0`, `elapsed=352.8s`, `homing=UNCERTAIN p_fail=0.30 score=+0.39`, raw log `13,976 B` (`sha256:9e04bd1af65f74c65e483715469e6c0f6c306ad534f23fe341de2f52411b9fa8`), `session_id=local-fd01ab168f43f9f7fc0825b03e1aa8b33f254de2b576571385e610ddc2f58270`
- **Raw Verdict:** **`FAIL`** (`P0: 0 | P1: 2 | P2: 10`)

### Verbatim Final Report

```markdown
# ADVERSARIAL PRE-SUBMIT AUDIT — `79jke/radius-three-parity` (Lean v4.19.0)

Method: read-only static review of the staged snapshot (no build executed, no files written). Every arithmetic claim below was recomputed by hand from the hex literals and from the `readWord`/bit-index conventions used in the sources; none of it is taken on the PR's word.

---

## 1. Kernel soundness / upstream compatibility

Verified clean:

- `native_decide`, `sorry`, `admit`, `axiom`, `unsafe`, `@[implemented_by]`, `opaque`, `set_option`, `Lean.ofReduceBool`, `Lean.trustCompiler`: **zero occurrences** in `Alternating.lean` and `FourRuleSwitching.lean`. The only `Lean.ofReduceBool` strings in the tree are in the pre-existing `allowed` list (`Theorem.lean:40`) and in prose in the PR draft. `by decide` remains in `inequivalent` (kernel `of_decide_eq_true`, not native) — correct and unchanged in kind.
- `patch.diff` contains exactly 6 hunks and exactly 3 deletion lines: the two `cases r <;> native_decide` bodies (`patch.diff:48,161`) and the expanded `run_cmd` name list (`patch.diff:939`). Every theorem *statement* in `Alternating.lean` (`table_current` diff:46–47, `preimages` diff:158–160) and `Theorem.lean` (`scheduledRadiusThreeSolvesParity`, diff:916–918) appears as context, i.e. preserved verbatim. No public declaration was renamed, re-stated, or removed.
- `lean-toolchain` is still `leanprover/lean4:v4.19.0`.
- Diff ↔ working tree consistency: the new-file hunk `@@ -0,0 +1,703 @@` matches the 703-line file, and `patch.diff:900 == FourRuleSwitching.lean:699` confirms the `+201` line offset, so the patch is not stale relative to the snapshot.
- Bit-width / endianness of the bond decomposition: I recomputed the nibble diffs of all four tables against `0xd3ffd3902380c390d300ec90d08fc390`. `erase42` differs at exactly `{42,84,85,106}`, `eraseBoth` at `{21,43,84,106}`, `erase21` at `{21,42,43,85}`. Those are exactly the sets `{w | toggle(w/2) ⊻ toggle(w%64)}` for `toggle ∈ {{42},{21,42},{21}}`. So `tableCurrentCheck`'s split (top six bits = `w/2`, bottom six = `w%64`, centre bit shared at bit 3) is right — no off-by-one, no reversed endianness, in either namespace.
- `checkBits`/`checkBits_sound`/`checkBits_zero` (Alternating:51–73, FourRuleSwitching:73–95) are a genuine balanced `[start, start+2^bits)` cover; the `succ` split `i < 2^bits` / `i - 2^bits < 2^bits` covers the range with no gap and no overlap. `checkAltExt`/`checkExt` recurse on `rem` with the newly exposed bit index equal to `rem`, matching `altTarget firstBit rem` and the inherited `∀ d < rem` hypothesis — indices line up, and the postcondition is evaluated at `pref*2^rem + ext` (the full word), not at the prefix.
- `preimages` / `preimage_anchor_of_alt` / `preimage_anchor_back` decompose 4096/8192-bit spaces as `pref < 2^7` × `ext < 2^5` (resp. `2^6`), and the checked bit indices never exceed the declared width (`anchorBackCheck` uses `12-p` and `4-p` with `p ∈ {1,2}`, so no truncated `Nat` subtraction; `bitAt9` positions stay ≤ 8 because `seedPos + 6 ≤ 8`).
- Bound arithmetic in the 4-rule layer is internally consistent: `alternatingWords_vanish` assumes `L ≤ max 5 (2*t+3)`; it back-shifts one step (`t = t'+1`), gets `CombAnchor x a₀ t'`, and `combAnchor_not_odd` requires `L ≤ 2*k+5` with `k = t'` — i.e. `2*t+3`. Exact match, no off-by-one. The schedule `t := n/2` (FourRuleSwitching:670) satisfies `L ≤ max 5 (2t+3)` for every odd `L ≥ 1` since `2⌊n/2⌋+3 ≥ n+2 ≥ n+1`, so `L = 1,3,5,7,≥9` are all reached with no boundary gap.
- `combAnchor_back`'s sweep is correct at the three places the brief flags: `j0 = k-(m+1)`, the seed cell `c + 2*j0 + seedPos` (verified to equal `a' + 2*j0` given `a' = c + seedPos`), and the trailing bounds (`j = k` from `hseedCell`, `j ∈ [k, k+4]` from the new anchor's even bits, `j ≤ k-1` from the induction plus `comb_step_bits`). `comb_step_bits`' hypotheses (`p+2, p+4, p+6` true, not both `p+3, p+5`) are exactly `ih_one` at `j0+1..j0+3` and `ih_no` at `j0+1`.
- `combAnchor_not_odd` both branches are sound. Branch `m ≤ 2` needs `k+m+1 ≤ k+3`, which is exactly `m ≤ 2`. Branch `m > 2` needs `m ≤ k+2` (true from `2m+1 = n+1 ≤ 2k+5`) so `k+2-m` is untruncated, and the wrap `a+2(k+2-m)+(2m+1) = a+2k+5` is exact. Equality cases (`L = 7, t = 2`, `m = 3, k = 1`) are exercised, not skipped.
- `Theorem.lean` statements have the same shape as upstream `SolvesParity` (same `∃ t, evolve … t = uniform n (parity …)` form, no added hypotheses, no strengthening of `(n+1)%2 = 1`). `run_cmd` keeps the pre-existing permissive list and *adds* names — no check was weakened.

Residual (not a finding): the `rfl`-checked finite lemmas (`tableCurrentCheck_ok`, `preimagesCheck_ok`, `anchorOfAltCheck_ok`, `anchorBackCheck_ok`, `combStepCheck_ok`) and the build itself cannot be executed in this read-only snapshot. I re-derived one of them completely by hand — `outputWordR .erase21 0b1011101010111 7`: windows `93,58,117,106,85,43,87` → bits `1,0,1,0,1,0,1` = **85**; and `5975/2^4%64 = 53`, `5975/2^1%64 = 43`. All three numbers in `erase21_nonExpanding_witness` and in PR line 19 are correct.

**No P0 found in the Lean development.**

---

## 2. P1 findings

**P1-1 — PR verification claim about exhaustive `L = 25` is not supported by the staged artifact (and is likely false as written).**
`PR_DRAFT_RADIUS3_PARITY.md:50` claims "exhaustive simulation of `R3` confirms convergence for all states on odd rings `L <= 25` (including all `33,554,432` states at `L = 25`)".
The staged oracle does no such thing:
- `oracle_radius3.py:278` — exhaustive convergence loop is `for L in range(1, 18, 2)`, i.e. `L ≤ 17` only.
- `oracle_radius3.py:307` — the only coverage above 17 is *random sampling* at `L ∈ {21, 31, 51, 101}` with `200/150/100/50` trials.
So `L = 19, 23, 25` have **zero** coverage in the snapshot, and `L = 25` is covered by neither exhaustive nor sampled runs. The number `33,554,432 = 2^25` is arithmetically right, but nothing in the snapshot produces it; a pure-Python pass over `2^25` states of `step_ring_bits` (~25×7 bit ops per state plus dict/list traffic) is also a multi-hour job, so this is not plausibly the staged script.
Fix: restate as "exhaustive for odd `L ≤ 17`; randomized sampling at `L ∈ {21,31,51,101}`", or stage the actual `L = 25` run/log.

**P1-2 — The "zero `Lean.ofReduceBool` in every declaration of the switching reduction" claim is machine-checked for only 5 of the claimed declarations.**
`PR_DRAFT:10` claims the change "removes `Lean.ofReduceBool` from *every* declaration in the switching reduction", and `PR_DRAFT:12`/`:25` assert concrete axiom sets for `ParityRule.parity_update`, `ParityRule.alternatingWords_vanish`, `ParityRule.agrees_after` and their `ParityRule4` counterparts.
`Theorem.lean:51–62` guards only `ParityRule.inequivalent`, both `scheduledParity_of_solvesParity` lemmas, `ParityRule4.inequivalent`, and `ParityRule4.erase21_solvesParity_of_solvesParity`; `#print axioms` (`Theorem.lean:64–69`) prints only 6 declarations and **not** `parity_update`, `alternatingWords_vanish`, `agrees_after`, or `erase21_nonExpanding_witness`. My static read says these are almost certainly `[propext, Quot.sound]` (they only consume `alternate_along`, `seqPeriod_*`, `readWord_*`, `omega`, `decide`), but nothing in the PR would catch a leak if one of those upstream lemmas carried `Lean.ofReduceBool`.
Fix: add those names to `kernelAllowed` (it is a two-line change) — this is exactly the class of claim the new guard exists to protect.

---

## 3. P2 findings

- **P2-1** `PR_DRAFT:26` says the kernel-only check covers "both switching reductions", but the *exported* theorems `scheduledRadiusThreeSolvesParity`, `scheduledFourRuleSolvesParity`, `fourthRuleSolvesParity` are in the permissive list (`Theorem.lean:40–46`), i.e. they may depend on `Lean.ofReduceBool`. Line 31 does disclose this, but line 26 reads as if the exported switching theorems are kernel-only. Say "the switching *reduction lemmas* are kernel-only; the exported theorems inherit `Lean.ofReduceBool` from `radiusThreeSolvesParity`".
- **P2-2** `PR_DRAFT:21` and `FourRuleSwitching.lean:280–284` describe `seedPos` as "shift `-2`" / "`-1`". No quantity named `shift` exists in either module, and the underlying parameter is `seedPos = 1` (original/eraseBoth) or `2` (erase42/erase21); the sentence is only interpretable if the reader reconstructs "anchor lag = 3 − seedPos". Either define the term or state it as `seedPos`.
- **P2-3** `PR_DRAFT:19` "neither adjacent shifted six-bit window (`110101 = 53`, `101011 = 43`) alternates" is ambiguous: 53/43 are windows of the **input** at starts 3 and 6, whereas the two six-bit sub-windows of the **output** `1010101` are `010101 = 21` and `101010 = 42` and therefore *do* alternate. A reader checking the output will conclude the opposite. Say "the two flanking input windows at starts 3 and 6".
- **P2-4** `FourRuleSwitching.lean:157–160` (and the module docstring at 5–12, echoed by PR line 19) present a single witness as "does not strictly expand seven-bit alternating blocks in one step" — a universal negative. A witness refutes a universal positive; it does not establish a universal negative. The universal statement is only evidenced by `oracle_radius3.py:219–221` (`r3_forced_all == [4]`, a full 4096-state scan). Either weaken the wording to "expansion is not guaranteed; witness:" or promote the scan to a Lean lemma.
- **P2-5** `FourRuleSwitching.lean:576–594`: the `m ≤ 2` branch of `combAnchor_not_odd` is unreachable from its only call site (line 646), which fires only in the `¬(n+1 ≤ 5)` branch, hence `m = n/2 ≥ 3`; short rings are handled by `alt6_not_short_odd` (638–639). Harmless, but it implies the `L ≤ 5` case is covered twice and is never exercised in context.
- **P2-6** ~180 lines of kernel-check infrastructure are duplicated across namespaces: `checkBits`/`checkBits_sound`/`checkBits_zero` (Alternating:51–73 ≈ FourRuleSwitching:73–95, textually identical), plus `toggle`, `tableCurrentCheck{,_ok}`, `table_current`, `cell_update`, `cell_flux`, `parity_update`, `outputWordR` family, `checkExt{,_sound}`, `altTarget`, `agrees`. Two copies can silently drift (e.g. a later fix to `checkAltExt` not mirrored into `checkExt`). Consider one shared private module parameterized over the rule type.
- **P2-7** `PR_DRAFT:7` "does two additive things … keeping every existing declaration and type signature … unchanged" — true for declarations/signatures, but `Theorem.lean`'s existing `run_cmd` loop body *is* modified (`patch.diff:939`). "Additive" is one notch too strong; "additive except for extending the axiom-check block" is accurate.
- **P2-8** `oracle_radius3.py` is never referenced by the PR draft, while `PR_DRAFT:50` cites an "Independent exact check" without naming or shipping the script. Decide whether it is part of the PR; if yes, reference it in Scope/Verification; if no, don't present its results as PR-attached evidence.
- **P2-9** `oracle_radius3.py:131` comment says it will "Confirm target parity matches uniform bit for every state", but the loop at 132–134 only checks reachability of `{0, 1^L}`. Correct for odd `L` (the two homogeneous rows have parities 0 and 1), wrong for even `L` (both have parity 0) — the even-`L` case is only caught by the negative control at line 338. The comment overstates what the code checks.
- **P2-10** Build/timing statements (`PR_DRAFT:10` "~2.2 s", `:23` "~4.8 s", `:44` "`102/102` targets, `0` warnings, `0` errors", `:45`) cannot be reproduced from this snapshot (no build log, no toolchain execution permitted here). They are plausible — the kernel workloads are ~128 (table), ~64k (preimages), ~16k (anchor), ~33k (anchor_back), ~2k (comb_step) `Nat` evaluations — but a reviewer cannot check them, so they should be marked as local measurements with the command/CI job that produced them.

---

## 4. Summary

    severity   count   findings
    P0            0    none — no soundness, vacuity, hex/math, or compatibility defect found
    P1            2    (1) PR:50 exhaustive R3 convergence at L<=25 / 33,554,432 states at L=25
                       not supported by oracle (exhaustive stops at L<=17; L=25 unsampled)
                       (2) PR:10/12/25 "zero ofReduceBool in every declaration" guarded for only
                       5 of the claimed declarations (parity_update/alternatingWords_vanish/
                       agrees_after unguarded and unprinted in Theorem.lean)
    P2           10    ambiguity of "both switching reductions"; undefined "shift -2/-1";
                       ambiguous 53/43 "adjacent" windows; single witness stated as a universal
                       negative; dead m<=2 branch; ~180 duplicated lines; "additive" overstated;
                       oracle unmentioned in PR; oracle parity comment inaccurate; unverifiable
                       build/timing claims

    verdict: FAIL  (0 P0, but 2 P1)

Justification of the verdict: the formal development itself holds up under adversarial reading — the hex constants are exactly the bond toggles, the witness arithmetic is right, the bit windows/endianness and the `(L-3)/2` bound are correct at `L = 1,3,5,7,9+` with the equality cases actually exercised, the 4-rule reduction has no weakened hypotheses, and no forbidden kernel escape hatch was introduced. What blocks submission is the PR's verification narrative: one quantitative claim (`L = 25` exhaustive) is contradicted by the artifact staged alongside it, and the headline "kernel-only everywhere" claim is guarded for only part of the surface it names. Both are cheap to fix — correct the sentence and extend `kernelAllowed` by four names — after which this reads as PASS.

session_id: local-fd01ab168f43f9f7fc0825b03e1aa8b33f254de2b576571385e610ddc2f58270
```

---

## 2. Panel B — `claude` CLI (`claude-sonnet-5-5`, RO `--tools Read,Grep,Glob`)

- **Invocation:** `ext_worker_run.py --cli claude --read-only --thinking low --model claude-sonnet-5-5 --scope pure-lean --cwd $HOME/.cache/aletheia-snaps/radius3_pr_r1_audit --timeout 600` (`--effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`, `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=235.9s`, `homing=CONVERGING p_fail=0.09 score=+0.81`, stream-json log `343,422 B` (`sha256:1e52c1b944c68ab1734ed9e72a62783001dad03c4ce2bf97d7f9ce6aa17ffd3f`), extracted result `9,495 chars` (`sha256:6eece8b20e4b2c1f1b8dbf2ca051a019d620730ef152c09109b5bc86c9f8e856`)
- **Raw Verdict:** **`FAIL`** (`P0: 0 | P1: 1 | P2: 10`)

### Verbatim Final Report

```markdown
# Audit: `radius3_pr_r1_audit` (read-only, single agent)

I only read files. I ran no builds, no `lake`, no Python and no `#print axioms`. Every build, timing and axiom output in the PR draft is therefore unverified by me. Where I say "checked", I mean checked by reading and hand arithmetic.

## 1. Kernel soundness and upstream compatibility

- **Forbidden constructs.** `native_decide`, `sorry`, `ofReduceBool` and `trustCompiler` are absent from `Alternating.lean` and `FourRuleSwitching.lean`. A grep over the snapshot finds `native_decide` only on removed (`-`) lines of `patch.diff:48,161`. `ofReduceBool` appears only in the `Theorem.lean` allow-list.
- **Preserved declarations.** The `Alternating.lean` hunks only add `private` helpers and replace the proofs of the private `table_current` and `preimages`. Their statements are unchanged. `Theorem.lean` only adds imports, two theorems and axiom checks. `lean-toolchain` is `leanprover/lean4:v4.19.0`. `lakefile.toml` only adds the new root, in alphabetical position. The snapshot files match the diff.
- **`checkBits` / `checkBits_sound`.** Level `b+1` covers `[s, s+2^b)` and `[s+2^b, s+2^(b+1))`. The split and the `i - 2^b` offset are correct, with no off-by-one.
- **`tableCurrentCheck`.** `w/2` is the left six-bit bond window and `w%64` is the right one, for `w < 128`. This matches `flux` and `cell_flux`.
- **`checkAltExt` / `checkExt` and their soundness lemmas.**
  - The bit consumed at `rem+1` is output index `d = rem`. The seven-bit window is `(2·pref+b) % 128`, which equals `W / 2^rem % 128`.
  - Pruning only skips branches whose output bit contradicts the target, and the soundness proof shows the taken branch is always the one visited. No cases are skipped.
  - `altTarget` is correct: leading bit at `d = 5`, odd `d` gives `firstBit`, even `d` gives `!firstBit`.
- **`preimagesCheck` and the offset tables.** The `(offset, extension)` values and the shifts `6 - (offset + j)` are consistent with Lean's `bound : offset + extension ≤ 6`. The oracle's `alt_params` matches them.
- **`anchorOfAltCheck`.**
  - The window shift is `5 - offset`, which equals `12 - (offset + 7)`.
  - `altAnchorOffset` is at most 4, so the `Nat` subtraction is safe.
  - The table matches the oracle's `alt_offsets` entry by entry.
- **`anchorBackCheck`.**
  - The prefix is `w/64` (7 bits) and the extension is 6 bits.
  - The target `d % 2 == 0` is correct for `85 = 1010101`.
  - The seed bit is at 13-bit position `p`. The anchor window starts at `p+2`, so its shift is `4 - p`, which is safe for `p ≤ 2`.
- **`combStepCheck`.**
  - `bitAt9` uses `8 - pos`, and `pos ≤ p+6 ≤ 8`.
  - The window slices (`w/4 % 128` and `w % 128`) match the oracle's `out0` and `out2`.
  - Lean and oracle agree on all quantities. Whether the 512-case claim is true was not recomputed.

## 2. Fourth rule and proof soundness

- **`erase21` hex.** Against `original`, the nibble differences are:

  | Word | Original → `erase21` | Bits toggled |
  |---|---|---|
  | `2380c390` → `23a0c390` | `8` → `a` | 85 |
  | `d300ec90` → `d300e090` | `ec` → `e0` | 42, 43 |
  | `d08fc390` → `d0afc390` | `8f` → `af` | 21 |

  The toggled set is `{21, 42, 43, 85}`. That is exactly `{w : w/2 = 21 or w%64 = 21}`. The same hand check passes for `erase42` (toggled set `{42, 84, 85, 106}`) and `eraseBoth` (toggled set `{21, 43, 84, 106}`). This is a correct hex.
- **`erase21_nonExpanding_witness`.**
  - `0b1011101010111 = 5975`.
  - The window at shift 4 (start 3) is `110101 = 53`. The window at shift 1 (start 6) is `101011 = 43`. Neither is alternating.
  - Output `85` is supported by the oracle check.
- **`combAnchor_back` index alignment.**
  - `c = a+3n`, and the period shift by 3 gives `c+3`.
  - `b = c+2k` and `a' = c+p`, so `a' + 2(k+1) = b+p+2`.
  - Tail ones cover `j ∈ [k, k+4]` and tail `no1111` covers `[k, k+2]`. These match the new `CombAnchor (k+1)` bounds `k+4` and `k+2`.
- **`sweep`.**
  - `j0 = k-(m+1)` is exact, because `m+1 ≤ k`.
  - `hb2`, `hb4`, `hb6` use `ih_one` at `j0+1`, `j0+2`, `j0+3`. All are at most `k+4` and at least `k-m`.
  - `hno_in` uses `ih_no (j0+1)`, which is at most `k+2`.
  - `ho0` uses `ones j0` and `ho2` uses `ones (j0+1)`. Both are within `k+3`.
  - The `c + 2·j0 + pos` alignments check out.
  - Only the new comb's `no1111` is consumed; the old comb's `no1111` field is never used. That is harmless.
- **`combAnchor_not_odd`.**
  - With `m = n/2` and `L = 2m+1`:
  - For `m ≤ 2`, `k+m+1 ≤ k+3`, so the one is available. The position `a+2k+1+L` wraps to anchor offset 1, which is `0`. This is correct.
  - For `m > 2`, `short` gives `m ≤ k+2`, so `k+2-m` is exact with no truncation. The position wraps to anchor offset 5, which is `0`. This is correct.
- **`alt6_not_short_odd`.** Flips are needed for `k ≤ 4` only, which is safe.
- **`alternatingWords_vanish`.**
  - The branch `n+1 ≤ 5` is handled directly.
  - Otherwise `t = t'+1` with `t ≥ 1`, and the ancestry gives `k = t'`. The needed `n+1 ≤ 2t'+5 = 2t+3` follows from the hypothesis.
- **`agrees_after` and `scheduledParity_of_solvesParity`.** `t = n/2` gives `2t+3 = n+3 ≥ n+1`, so the `max` bound holds at every `t+k`.
- **`erase21_solvesParity_of_solvesParity`.** The constant-schedule trajectory identification is fine.

I found no soundness flaw, wrong hex or broken upstream signature.

## 3. Specification fidelity (`Theorem.lean`)

- `scheduledFourRuleSolvesParity` has the same shape as the upstream three-rule theorem. The hypothesis is only `(n+1) % 2 = 1`, which covers `L = 1, 3, 5, 7, ≥9`. `∃ t, ∀ k, … = uniform n (parity x)` is the full "permanently" semantics.
- `fourthRuleSolvesParity` is correctly stated and is not weakened.
- The only assumption is `radiusThreeSolvesParity`, the upstream theorem. That is documented in the PR scope notes.
- The `run_cmd` checks are subset checks. Two lists are checked: `{propext, Classical.choice, Quot.sound, ofReduceBool}` for the four composed theorems, and `{propext, Quot.sound}` for five theorems. The kernel-only list is separated cleanly from the upstream-inherited list.
- The `#print axioms` outputs are not in the snapshot, so I could not check that they match.

## Findings

### P0
None.

### P1
- **P1-1: Verification claim not supported by the staged oracle.**
  - `PR_DRAFT_RADIUS3_PARITY.md:50` says exhaustive `R3` simulation covers every odd `L ≤ 25`, including all 33,554,432 states at `L = 25`.
  - `oracle_radius3.py:278` exhausts only odd `L ≤ 17` for `R0` and `R3` (`range(1, 18, 2)`). `L = 19..25` are not covered.
  - The `L ≤ 13` four-rule claim does match the oracle.
  - Either extend the oracle and its recorded output to `L = 25`, or cut the PR claim to `L ≤ 17` and mention the sampled checks.

### P2
- **P2-1: Unverified build and axiom statements.** `102/102` targets, `0` warnings, `~2.2 s`, `~4.8 s` and the exact axiom lists are not reproducible from the snapshot. Attach the build log.
- **P2-2: Axiom lists without a `#print`.** The PR states exact axiom lists for `ParityRule.inequivalent` (`[propext]`), `ParityRule4.inequivalent` (`[propext]`), `parity_update`, `alternatingWords_vanish`, `agrees_after` and `erase21_solvesParity_of_solvesParity`. `Theorem.lean` only checks that these are a subset of `{propext, Quot.sound}`. It has no `#print` for them, so the exact lists are not tied to anything in the repo.
- **P2-3: Misleading attribution.** The PR says `native_decide` removal covers "every declaration" and lists `ParityRule.inequivalent`. That theorem used `decide` and is unchanged in the diff, so it never had `ofReduceBool`.
- **P2-4: Bound formula off at `L = 5`.** The PR's `max(0, ⌊(L−3)/2⌋)` gives 1 at `L = 5`. The Lean and oracle bound is `0` for `L ≤ 5` and `(L−3)/2` for `L ≥ 7`. The PR sentence says "for `L ≥ 7`", where the `max(0, …)` is redundant. Line 50 reuses the formula for `L ≤ 13`, which includes `L = 5`. State the piecewise bound.
- **P2-5: "Tightening `L − 5`" is under-explained.** It compares the four-rule vanishing time with the three-rule `L − 5` (`n+1 ≤ t+5`). The comparison is correct: equal at `L = 7`, strictly better from `L = 9`. Say explicitly that the three-rule theorem is unchanged.
- **P2-6: Short rings described loosely.** "The comb wraps once `L ≤ max(5, 2t+3)`" glosses over the fact that `L ≤ 5` goes through `alt6_not_short_odd`, not the comb.
- **P2-7: Undefined notation.** `U_3`, `R0`–`R3` (in the PR and the `Theorem.lean` docstrings) and `e_3 = 0` (in the oracle) are not defined. Map them to `original`, `erase42`, `eraseBoth` and `erase21`.
- **P2-8: Duplicated code.** `checkBits`, `checkExt` and `checkAltExt`, `altTarget`, `cell_update`, `flux`, `agrees` and `trajectory` are copied between the two files. That is acceptable for an additive PR, but a maintainer may ask for a shared helper.
- **P2-9: Oracle packaging.** The oracle contains internal artifacts: a `DURHAM_HEX` comparison unrelated to the PR, and a date-derived seed. It is not in `patch.diff`. If it is cited in the PR, include or reference it, and remove those artifacts.
- **P2-10: Leaks and jargon.** No host paths, emails or license commentary appear in the files I read. No leak found.

## Summary

| Severity | Count | IDs |
|---|---|---|
| P0 | 0 | — |
| P1 | 1 | P1-1 |
| P2 | 10 | P2-1 to P2-10 |

**Verdict: FAIL** (0 P0, 1 P1). Fix the `L ≤ 25` exhaustive-check claim and the PR is otherwise sound. Please also run the build and `#print axioms` yourself to confirm the unverified items in P2-1 and P2-2.
```
