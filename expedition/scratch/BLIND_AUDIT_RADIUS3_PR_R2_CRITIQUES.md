# Blinded 2-Architecture Tier-P1 Audit Critiques: `79jke/radius-three-parity` Fork PR R2 (`2026-12-05`)

- **R2 Draft Audited:** `$HOME/Projects/expedition/scratch/PR_DRAFT_RADIUS3_PARITY.md` (`sha256:039c8bfaffb8c69d101c11a9d2af940b68946d18b9ef6c706c722b45da7a5a9c`)
- **Snapshot Manifest:** `sha256:62575f523944ce6007cbc8fb01a4ba7d2c827bbafe1111f1b3cf79ba89ad8c2e` (`7/7 OK`)
- **Prompt (`sha256:486049ec7cc18ff159416d5fb22f7a8d2a7ae5f2a87e15c81e4b4a8e84724d84`):** `BLINDNESS_SCAN=CLEAN` (`0` model/vendor/tier/CLI/RL hits), `ext_worker_run.py --dry-run` `route=PASS h4=PASS`

---

## 1. Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO Snapshot)

- **Log SHA-256:** `a27505320cd405d705e24875fd347bae5bb61ed8379ad3fa8775a63ab73196b3` (`rc=0`, `213.3s`)
- **Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 2`)

```markdown
## Snapshot integrity

7/7 sha256 OK against MANIFEST.sha256 (PR draft, R1 audit, patch.diff, axiom receipt, three Lean files). All checks below were read-only; nothing built or written.

## 1. R1 P1-1 closure

(a) Unattached simulation claims — CLOSED. Zero occurrences in the draft of "25", "33", "554", "33,554,432", "exhaustive", "oracle", "simulat", "python", "attached", "independent" (the only "script" hit is "manuscript" at line 28). The old line-50 claim and the L=5 formula bug are both gone.

(b) Every verification claim traces to source/receipt — PASS. All 19 axiom sets, both run_cmd guard lists, the 3 build commands, the 0-native_decide/0-sorry claim, and the R3 constant check out (details below). No scope extension: the draft never claims kernel-only hygiene for the four exported theorems (explicitly carved out at line 29) and never claims the guards cover all 15 switching theorems (line 24 lists exactly the 5 in Theorem.lean:52–57).

(c) Four-rule odd-length bound — PASS, and precise. alt6_not_short_odd (FourRuleSwitching.lean:613–630) gives `L <= 5` ⇒ no alternating 6-word at any t, including t = 0. combAnchor_not_odd (:576–594) gives `L <= 2k+5` ⇒ False, and alternatingWords_vanish (:641–646) instantiates k = t-1, i.e. `L <= 2t+3`. Minimal t is ceil((L-3)/2), which equals (L-3)/2 for odd L, so "at most (L-3)/2 steps for odd L >= 7" is exact; 3-rule bound max 0 (L-5) is 4/6/… vs 3/4/… at L = 9/11, equal at L = 7 — so "tightening … for every odd L >= 9" is exactly right, no overstatement.

## 2. Line-by-line, PR_DRAFT_RADIUS3_PARITY.md

```
L1,2,4,5,6   structural headings/blank — OK
L3   PASS    Title matches the diff: Alternating kernel-checked (patch.diff:48,161 remove the
             only two native_decide lines) + new FourRuleSwitching.lean with erase21 and
             arbitrary four-rule schedules.
L7   P2-1    "two additions" OK; the parenthetical "only edit to an existing block outside proof
             bodies is extending the run_cmd check" is literally false — see P2-1 below.
L9   PASS    Exactly two native_decide obligations existed: table_current (Fin 128) and
             preimages (Fin 4096) — patch.diff:46-50 and 158-162; both now kernel-checked.
L10  PASS    checkBits is the balanced 2^bits splitter (Alternating.lean:51-54), checkAltExt the
             prefix-pruning search (:161); no set_option/maxHeartbeats anywhere in the three
             files or in patch.diff. "inequivalent already uses decide" is true
             (Alternating.lean:29-33, no native_decide) and axioms are [propext] (receipt:47).
             The six listed theorems match receipt:47-52 exactly; enforcement on exactly those
             two names matches Theorem.lean:53-54.
L12  PASS    Matches new file + Theorem.lean:25-34.
L13  PASS    R0/R1/R2/R3 ←→ ∅/{42}/{21,42}/{21} matches ParityRule4.number
             (FourRuleSwitching.lean:19-23) and the toggle semantics; R0^R3 =
             {21,42,43,85} is precisely the single-bond-21 toggle pattern.
L14-16 PASS  R3 hex byte-identical to FourRuleSwitching.lean:23 and Theorem.lean:23,30
             (0xd3ffd39023a0c390d300e090d0afc390); R1^R2^R3 = 0xd3ffd3902380c390d300ec90d08fc390
             = the original rule quoted at Theorem.lean:11.
L17  P2-2    Values verified: 0b1011101010111 = 5975 (13 bits); windows are 53 = 110101 and
             43 = 101011; output 85 = 1010101 is kernel-checked at FourRuleSwitching.lean:161-165.
             Existential framing only — no universal-negative overstatement. Offset basis nits
             at P2-2.
L19  PASS    Every clause maps: preimage_anchor_of_alt = 12-bit preimage, ∃ l<=5 with 85
             (:244-246); preimage_anchor_back = seed bit + anchor at 4-seedPos (:298-300);
             seedPos = 1 for original/eraseBoth, 2 for erase42/erase21 (:282-284) with the
             shifted anchor at seedPos+2 inside the 9-bit window (:333, :528-548); comb_step_bits
             = checkBits over 9 bits = 512 cases (:342-346); combAnchor_not_odd at k=t-1;
             combined hypothesis exactly `L <= max 5 (2*t+3)` (:635). 1111-free gloss matches
             CombAnchor.no1111 (:396).
L21  PASS    0 native_decide / 0 sorry confirmed by grep in both files.
L22  PASS    Witnesses 58, 21, 42, 43 at FourRuleSwitching.lean:49-52 = {21,42,43,58}; axiom
             [propext] (receipt:54).
L23  PASS    All six sets match receipt:53, 56-61 line for line.
L24  PASS    Five enforced targets = Theorem.lean:52-57 exactly; two new theorems derived from
             radiusThreeSolvesParity at Theorem.lean:28,34.
L28  PASS    patch.diff touches no lean-toolchain, README.md or paper/* (grep: no hits).
L29  PASS    All four exported theorems = [propext, Classical.choice, Lean.ofReduceBool,
             Quot.sound] (receipt:62-74); no claim that the kernel-only subset covers them.
L33-40 PASS  Commands are exactly what the receipt captures; receipt:2 confirms Lean 4.19.0.
L42  PASS*   "0 warnings / 0 errors" backed by receipt:26-29,43-45 (RC=0 under
             -DwarningAsError=true). Timings are labelled "local wall times" under the v4.19.0
             header — correctly scoped; see note N1.
L43  PASS    Verified by grep.
L44-47 PASS  6 #print axioms total (Theorem.lean:64-69) = the 2 listed at :45-46 plus the 4 at :47;
             values match receipt:24-25 and :62-74.
L48  PASS    4 x [propext] (receipt:47,53,54,55) + 11 x [propext, Quot.sound] (receipt:48-52,
             56-61) = all 15 public switching theorems; no public theorem omitted (everything
             else in both files is private).
```

## 3. Remaining items

P2-1 — PR_DRAFT_RADIUS3_PARITY.md:7.
"It is the only edit to an existing block outside proof bodies" is not true. The diff also (i) inserts `import RadiusThreeParity.FourRuleSwitching` into Theorem.lean's existing import block (patch.diff:912 → Theorem.lean:3) and (ii) inserts `"RadiusThreeParity.FourRuleSwitching",` into lakefile.toml's existing `roots` list (patch.diff:973-977) — a fourth changed file the body never discloses, even though line 28 enumerates the untouched files.
Fix: …"the only change to an existing declaration or proof block is the run_cmd axiom check in Theorem.lean, plus the new import and the lakefile root registration."

P2-2 — PR_DRAFT_RADIUS3_PARITY.md:17.
"`110101 = 53` at start 3, `101011 = 43` at start 6" counts from the left of the written 13-bit string; the Lean hypothesis reads the same two windows as low-order bit offsets 4 and 1 (`0b…/2^4%64`, `/2^1%64`, FourRuleSwitching.lean:163-164). The decimal values are right, so nothing is false, but the offset basis is unstated and "flanking" is loose (both windows overlap the 7-bit anchor and each other).
Fix: "the two adjacent six-bit windows at bit offsets 4 and 1 from the low end (`110101` = 53, `101011` = 43; string positions 3 and 6)".

Notes (not counted):

- N1 (L42): AXIOM_AND_BUILD_CHECK.txt carries no wall-clock data, so 2.3/5.1/2.9 s rest entirely on the author's local run and differ from the R1 host's 2.56/6.09/2.91 s. Acceptable as labelled "local", but nothing in the snapshot corroborates the numbers.
- N2 (L29): "through the upstream Height* certificate modules" is consistent by elimination (all 15 switching theorems are ofReduceBool-free, so the axiom can only enter via the untouched Height*/Convergence imports), but those sources are not in the snapshot and the claim cannot be confirmed here.
- N3 (L19): "CombAnchor of length t - 1" — k is a stride parameter (comb spans a … a+2k+6), not a cell length; "with parameter k = t - 1" would be exact.
- N4 (L19): preimage_anchor_of_alt, preimage_anchor_back, comb_step_bits, alt6_not_short_odd, combAnchor_not_odd are all `private`; naming them in prose is fine, but they are not callable from outside the module.

Hygiene: no internal workspace paths, no P*/SOP-*/AUDIT-*/track/document IDs, no dates, no license commentary, no mischaracterization of 79jke/radius-three-parity; prose is concise and respectful; file ends with a newline.

## Counts

P0: 0 | P1: 0 | P2: 2

## Final Verdict

PASS

The R1 blocking item P1-1 is fully closed: the L≤25 / 33,554,432-state / external-script claims are gone, and the replacement bound is stated with exact piecewise precision. Both remaining P2s are wording-level (an over-broad "only edit" clause that omits the import and lakefile line, and an unstated left-to-right offset convention for the witness windows); neither affects any verification claim, and both are one-line fixes if you want a clean R3.

session_id: local-b867d79582d5cc136ce06d644b4b76916df25b1e4fd1e94793c9535461395e64
```

---

## 2. Panel B — `claude` (`claude-sonnet-5-5`, RO Snapshot)

- **Log SHA-256:** `96ae97f449a392adc9506dc1db5ca32c7b978130d99238bc04648cbb01b77868` (`rc=0`, `84.1s`)
- **Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 4`)

```markdown
# R2 Delta Audit: `PR_DRAFT_RADIUS3_PARITY.md`

**P0: 0 | P1: 0 | P2: 4**

**Final Verdict: PASS**

I did not build anything; every check below is against the snapshot files. I read `Theorem.lean` in full and `AXIOM_AND_BUILD_CHECK.txt` in full. I read the targeted slices of the two Lean files, plus the relevant `patch.diff` hunks. My checks of `FourRuleSwitching.lean` are targeted rather than a full line-by-line proof review. The proof statements I did check are consistent with the PR text.

## 1. R1 `P1-1` closure

- **Simulation claims removed.** The draft has no `L <= 25`, `33,554,432`-state, `oracle_radius3.py` or "exhaustive simulation" text. Every remaining verification claim points at Lean output, `-DwarningAsError` runs or `#print axioms`.
- **Piecewise bound is accurate.**
  - `FourRuleSwitching.lean:634-646` has `alternatingWords_vanish` with `n + 1 ≤ max 5 (2 * t + 3)`. Its short branch uses `alt6_not_short_odd` (`:613`), giving 0 steps for `L ≤ 5`.
  - The long branch uses `combAnchor_of_alt`, then `combAnchor_ancestry` (`:600`), which gives a `CombAnchor` with `k = t - 1`.
  - `combAnchor_not_odd` (`:576`) requires `n + 1 ≤ 2k + 5`, which equals `2t + 3`. For odd `L ≥ 7` this gives `t ≥ (L - 3)/2`, so draft line 19 is correct.
  - The comparison with `max 0 (L - 5)` (`Alternating.lean:362-365`) holds. `(L - 3)/2 < L - 5` exactly when `L > 7`, so it is tighter for odd `L ≥ 9` and equal at `L = 7`.
- **No unsupported scope extensions.** Beyond the build and axiom claims, lines 7-29 are all Lean-statement claims. The only exceptions are the timings and the `Height*` attribution, listed under P2 below.

## 2. R1 prose and technical fidelity

**Axiom scoping (draft lines 10, 24, 29, 44-48)**

| Claim | Source | Result |
|---|---|---|
| (a) `run_cmd` enforces `⊆ {propext, Quot.sound}` on 5 targets | `Theorem.lean:51-62` | ✓ matches the list on draft line 24 |
| (a) `Theorem.lean` prints 6 declarations | `Theorem.lean:64-69` | ✓ matches draft lines 45-47 |
| (b) `[propext]` vs `[propext, Quot.sound]` per theorem | `AXIOM_AND_BUILD_CHECK.txt:47-61` | ✓ all 15 theorems match draft line 48 and lines 22-23 |
| (c) four exported theorems show `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]` | `AXIOM_AND_BUILD_CHECK.txt:62-74` | ✓ |
| `ParityRule.inequivalent` never used `native_decide` | `patch.diff:48,161` | ✓ only `table_current` and `preimages` were replaced; `Alternating.lean:31` uses `decide`; the draft says `inequivalent` "already uses `decide`" |

The grep for `native_decide`, `sorry`, `maxHeartbeats` and `set_option` finds none in the Lean files or `patch.diff` additions. That backs draft lines 10 and 43.

**Mathematical precision**

- **Table mapping and `R3` constant.** The `R0`–`R3` mapping (∅, `{42}`, `{21, 42}`, `{21}`) matches `FourRuleSwitching.lean:19-23`. The `R3` constant matches `:23`.
- **Witness.** `erase21_nonExpanding_witness` (`:161-165`) is stated as I read it. I checked the arithmetic: `5975 / 2^4 % 64 = 53` (starts at index 3) and `5975 / 2 % 64 = 43` (starts at index 6). The draft frames it as "no longer guaranteed", with no universal negative.
- **`seedPos`.** The draft says `seedPos = 1` for `original`/`eraseBoth` and `2` for `erase42`/`erase21` (`:282-284`). The shifted anchor sits at `seedPos + 2`, which I confirmed from the check at `:290`. This closes R1 `P2-3` in the draft.
- **Counts.** `comb_step_bits` uses `w < 512` (`:346`), `preimage_anchor_of_alt` uses `< 4096` (`:244`), and `preimage_anchor_back` uses `< 8192` (`:298`). All match the draft.
- **`run_cmd` edit qualification.** The draft states it, partly. See P2-1.

## 3. Public hygiene and tone

The draft has no internal paths, no internal audit/track/document IDs, no license commentary, and no misrepresentation of the repository. The `U_3` notation lines up with the untouched manuscript. The prose is concise and respectful.

## Remaining items (all P2, non-blocking)

1. **`lakefile.toml` change is not disclosed** (`PR_DRAFT_RADIUS3_PARITY.md:7, 28`; `patch.diff:969-977`). The patch adds a `roots` entry for `RadiusThreeParity.FourRuleSwitching`. Line 7 says the only edit to an existing block is the `run_cmd` extension, and the Scope notes list only untouched files. `Theorem.lean` also gains an import (`patch.diff:912`). Fix: add a line such as "`lakefile.toml` gains one `roots` entry for the new module, and `Theorem.lean` gains one import."
2. **Build timings are not in the snapshot** (`PR_DRAFT_RADIUS3_PARITY.md:42`). `AXIOM_AND_BUILD_CHECK.txt` has no timings, so I could not verify `~2.3 s / ~5.1 s / ~2.9 s`. They are labelled local, but "local wall times" sits under a bare "On `leanprover/lean4:v4.19.0`". Fix: either drop them, or write "local wall times measured on `leanprover/lean4:v4.19.0`" and keep the log.
3. **Two unverified attributions** (`PR_DRAFT_RADIUS3_PARITY.md:29, 48`). Line 29 says the `ofReduceBool` and `Classical.choice` dependency comes "through the upstream `Height*` certificate modules". The snapshot shows the axiom sets but not their source. Line 48 cites `lake env lean --stdin`, but the captured log shows no such invocation. Both are plausible, and the 19-declaration output supports the numbers. Fix: soften line 29 to "depend on", and drop the `--stdin` method note or cite the check file.
4. **Loose wording and a leftover Lean comment.**
   - Draft line 19 calls the `CombAnchor` parameter `k = t - 1` its "length", but it is a parameter. The comb spans `a` to `a + 2k + 6` (`FourRuleSwitching.lean:390`).
   - `FourRuleSwitching.lean:280` still says "shift `-2` / `-1`" without defining it, although the PR now uses `seedPos` wording.
   - Fix: say "parameter `k = t - 1`" in the draft, and replace the comment with the `seedPos` definition.

All R1 non-blocking items except `P2-5` (not a Lean-comment-level fix: the witness is correctly scoped, with no universal-negative overclaim), `P2-6` and `P2-7` (code-level, not in the PR text) are now resolved in the draft text.
```

---

## 3. Final Byte-Exact Confirmation (`R2b` on Polished `PR_DRAFT` `1cc9cf3c` & `PR_BODY_RADIUS3_FINAL.md` `4abbd14c`)

- **Snapshot Manifest:** `sha256:fba591156e07084e574219070779ab47e6900e4e2bab59e9ea56aca69c8cbe66` (`8/8 OK`)
- **Prompt (`PROMPT_R2B.md`, `sha256:595e201953d5cd4789c1778a8555722e4963e89b78cc034175fc5ccc901739ab`):** `BLINDNESS_SCAN=CLEAN` (`0` hits)

### Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `92.0s`, `PASS`, `P0: 0 | P1: 0 | P2: 0`)
- **Log SHA-256:** `b0d2e37b64c698b1962d83657764d3cb78d90bf0f804947f66baed3ab7ec29c5`

```markdown
Read-only audit complete. Both drafts are identical where required, and every checkable claim resolves.

IDENTITY
  PR_DRAFT_RADIUS3_PARITY.md after the literal marker `# PR Body\n\n` (i.e. lines 7–49) is byte-identical to PR_BODY_RADIUS3_FINAL.md (42 lines, 6685 bytes): `tail -n +7 | diff` → IDENTICAL_BODY. Size delta 6816−6685 = 131 bytes = title header + title line + blank line, exactly as expected. Nothing else differs.

1. LINE 7 DISCLOSURE — accurate, no "only edit" claim
   Patch (4 files, matches AXIOM diffstat) confirms all three disclosures: `lakefile.toml` +1 root `RadiusThreeParity.FourRuleSwitching`; `Theorem.lean` +`import RadiusThreeParity.FourRuleSwitching`; `run_cmd` extended to 4 tolerated names + a new `kernelAllowed := [propext, Quot.sound]` loop over 5 targets. Alternating.lean's diff removes exactly two lines (`cases r <;> native_decide` ×2) and adds private helpers, so "every existing declaration name and type signature unchanged" is true. No exclusivity/“only” language anywhere.

2. LINE 17 OFFSETS — exact
   Lemma at 161-165: `outputWordR .erase21 0b1011101010111 7 = 85`, `¬alternating (5975 / 2^4 % 64)`, `¬alternating (5975 / 2^1 % 64)`. Arithmetic: 5975 = 0b1011101010111 (13 bits); 5975/16 % 64 = 53 = 0b110101; 5975/2 % 64 = 43 = 0b101011; 13−3−6 = 4 and 13−6−6 = 1, so offset 4 ↔ 0-based MSB position 3 and offset 1 ↔ position 6 — matching the source's own "start 3 / start 6". Values 53/43, 85, 13-bit input all confirmed.

3. LINE 19 `CombAnchor`, k = t − 1 — exact
   Structure at 393 is `CombAnchor (x) (a k)` with anchor `word x (a+2k) 7 = 85`, `ones` up to `k+3`, `no1111` over `k+1`. Proof at 634-646: `ht_pos : 1 ≤ t`, `obtain ⟨t', rfl⟩ : t = t' + 1`; `combAnchor_of_alt` (434) yields `CombAnchor x a 0`, `combAnchor_ancestry` (601) yields `CombAnchor x a₀ (0 + t')`, rewritten to `t' = t − 1`, then `combAnchor_not_odd` with `n+1 ≤ 2*k+5` ≡ `L ≤ 2t+3`. `seedPos` (282-284): 1 for original/eraseBoth, 2 for erase42/erase21; shifted anchor at `seedPos + 2` (467-470). `comb_step_bits` is `w < 512`, `checkBits … 9 0` → 512 cases. All match, including the 12-bit preimage of `preimage_anchor_of_alt` (`w < 4096`).

4. LINE 23/29 + VERIFICATION — substantiated, no timing, no unlogged commands
   AXIOM_AND_BUILD_CHECK.txt records `lake build` → "Build completed successfully", RC=0 for all three `-DwarningAsError=true` runs (Alternating, FourRuleSwitching, Theorem), and axiom sets matching the body verbatim: the four `radiusThreeSolvesParity`-derived theorems `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`; both `scheduledParity_of_solvesParity` `[propext, Quot.sound]`; `[propext]` for the four decide-based results; `[propext, Quot.sound]` for the remaining eight. `run_cmd` guards in Theorem.lean:39-62 match the described 5-target enforcement. Zero wall-clock/timing words in the body; `native_decide=0 sorry=0` verified in both files, `maxHeartbeats` absent from the patch, so the "no bump needed" clause holds.

5. LEAKS / PROSE — clean
   No paths, usernames, snapshot IDs, dates, TODOs, or internal references; only the required `R0`–`R3` labels matched a keyword sweep. Prose is neutral and non-editorializing; the one hedging statement (line 23, kernel-only axioms apply to the switching layer) is stated as scope, not apology.

Notes (not defects, outside the four permitted sources): "0 warnings" is inferred rather than tallied — RC=0 under `-DwarningAsError=true` plus no `warning:` lines in the log; and the "max 0 (L − 5)" three-rule bound is a claim about untouched `ParityRule.agrees_after`, corroborated read-only (Alternating.lean:362-365) and confirmed untouched by the patch.

P0: 0 | P1: 0 | P2: 0

Final Verdict: PASS

session_id: local-763f15b083bdd7ffe975ae05c02d64e27bdc463840cc9d7f13963dbb9ba9b1bb
```

### Panel B — `claude` (`claude-sonnet-5-5`, `53.7s`, `PASS`, `P0: 0 | P1: 0 | P2: 2`)
- **Log SHA-256:** `297fa6a00011d74a52982935afdfa0c51a68b29847294aebeb6a3d0c378fc7e2`

```markdown
**P0: 0 | P1: 0 | P2: 2 | Final Verdict: PASS**

I only read files, using the Read and Grep tools, so nothing was modified.

**Draft vs. body:** `PR_DRAFT_RADIUS3_PARITY.md` lines 7–48 (after `# PR Body` and a blank line) match `PR_BODY_RADIUS3_FINAL.md` lines 1–42 line for line. I compared them by eye, not with a byte-level diff, because there was no read-only diff tool available.

**1. Line 7: pass.**
- `patch.diff` shows `lakefile.toml` gaining `"RadiusThreeParity.FourRuleSwitching"` (diff line 977).
- It shows `Theorem.lean` gaining `import RadiusThreeParity.FourRuleSwitching` (diff line 912).
- It shows the `run_cmd` axiom check being extended (diff lines 939–961).
- The only removed lines in `Alternating.lean` are the two `native_decide` calls, so the "names and signatures unchanged" claim holds.
- There is no "only edit" wording.

**2. Line 17: pass.**
- `1011101010111` is 5975 and the seven-bit output is `1010101` = 85.
- The bit offset 4 window is bits 9..4, which read `110101` = 53. The bit offset 1 window is bits 6..1, which read `101011` = 43.
- In a 13-bit string, the left-side 0-based MSB positions are 12−9 = 3 and 12−6 = 6. These match `FourRuleSwitching.lean:157-165`.

**3. Line 19: pass.**
- `CombAnchor` is defined at line 393 with parameter `k`.
- `alternatingWords_vanish` (lines 634–646) writes `t = t' + 1` and builds the anchor at `k = t'`, which is `t − 1`.
- `combAnchor_not_odd` requires `n + 1 ≤ 2k + 5`, which is `L ≤ 2t + 3`. The `0` wrap sits inside the anchor, from `cell_of_word85 … 1`.
- `seedPos` is 1 for `original`/`eraseBoth` and 2 for `erase42`/`erase21` (lines 282–284), with the anchor at `seedPos + 2`.
- The claim that `(L−3)/2` is tighter than `L−5` holds for odd `L ≥ 9`.

**4. Line 29 and Verification: pass.**
- `AXIOM_AND_BUILD_CHECK.txt` logs `lake build` ("Build completed successfully"), `RC=0` for all three `-DwarningAsError=true` runs, and the 19-declaration `#print axioms` output.
- Every axiom list in the draft matches that log.
- There is no wall-clock timing anywhere in the draft.
- `native_decide` appears in `patch.diff` only on the two removed lines, and `sorry` and `maxHeartbeats` never appear on added lines.

**5. Leaks and tone: pass.** I found no personal details, paths or emails in the draft, and the prose is neutral and respectful.

**P2 items (non-blocking):**
1. "`lake build` … `0` warnings" is inferred. The log has no warning count for the build itself. It does show `RC=0` under `-DwarningAsError=true` for the three files, which supports "0 warnings" for those.
2. Line 29 says four theorems depend on `Lean.ofReduceBool` "through the upstream `radiusThreeSolvesParity` theorem". That list includes `radiusThreeSolvesParity` itself, so the wording is slightly self-referential. You could say "`radiusThreeSolvesParity` and the theorems built on it".
```
