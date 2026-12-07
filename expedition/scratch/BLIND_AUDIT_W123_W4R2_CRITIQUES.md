# Blinded External Panel Verbatim Critiques — `astra-ws-sprint` (`W1/W2/W3`) & `W4` R2 Re-Audit

- **Audit Round:** `AUDIT-ASTRA-W123-W4R2-DEC05` (`2026-12-06T04:37Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/w123_w4r2_audit/PROMPT_BLIND_W123_W4R2.md` (`63` lines, `9,624 B`, `sha256:5512731125f9db3c649c2959b8684df4ce6aa41d5d97971d1b1514e7d62af6aa`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/w123_w4r2_audit/snap/` (`28` read-only `0444` files / `0555` dirs across `ws_sprint/` [`16` files: `15` in `$HOME/Projects/expedition/studies/astra_weight_space_dec05/` + `$HOME/Projects/expedition/scratch/ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md`] and `w4_r2/` [`12` files: `9` in `$HOME/Projects/expedition/studies/astra-ws-wave2/w4_cwc_siliquant/` + `STAGE1_REPORT.md` + `STAGE1_VERDICT.json` + `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE2_RECEIPT.md`], `diff -rq = 0`, `aletheia audit-check PASS`, deleted post-verdict -> `SNAP_GONE=1`, `PYCACHE=0`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`, `rc=0`, `69.7s`, `3` assistant turns / `7` reasoning entries, `38` completed `file_system.read_file` calls / `0` denied calls, `551,823 B` / `2,409 ` lines JSON log `sha256:4090d071ec15dea7871d6295436466c448fbbf96c2491a47db98b1facd9843ec`, extracted `5,487 B` / `50` lines critique `sha256:27c0c8ad48926d26093f686a614bee2783a8140416d8cc402a28fc3c26d7a5d7`, `homing=ORBITING p_fail=0.21 score=+0.58` -> Sprint **`PASS`** `0|0|0`, W4 R2 **`PASS`** `0|0|1`)
  2. **Panel B (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `route=PASS`, `h4=PASS`, `rc=0`, `367.8s`, `25,704 B` / `151` lines log `sha256:653fa1855ba614d8d794fc07133a968b97735d2762c073f41dd30875e87f15f3`, `homing=ORBITING p_fail=0.19 score=+0.62` -> Sprint **`REVISE`** `0|1|4`, W4 R2 **`REVISE`** `0|2|4`)

---

## Panel A — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 28 files read completely. Here is the audit report.

# Independent Read-Only Adversarial Audit — Sprint W1/W2/W3 + W4 R2 Re-Audit

## 1. Files and Exact Line Ranges Read (static-only)

**Methodology disclosure:** Strictly static inspection via parallel `read_file` calls only. No bash/shell execution, no build, no Lean kernel replay (`lake`/`leanchecker` never invoked), no Python execution, no writes. All findings below are from source text only.

**Batch A — `ws_sprint/` (16 files):**
- `ws_sprint/SPRINT_RECEIPT.md` 1–124
- `ws_sprint/HALO_WS_SURGERY_MEMO.md` 1–77
- `ws_sprint/lakefile.toml` 1–8; `ws_sprint/lake-manifest.json` 1–4; `ws_sprint/lean-toolchain` 1
- `ws_sprint/VerifyAxioms.lean` 1–108 (106 `#print axioms`)
- `ws_sprint/WSCompilerCert.lean` 1–450, 451–900, 901–1332
- `ws_sprint/w1_ws_compiler.py` 1–350, 351–605; `ws_sprint/test_w1_ws_compiler.py` 1–131; `ws_sprint/w1_results.json` 1
- `ws_sprint/w2_lora_surgery.py` 1–380, 381–721; `ws_sprint/test_w2_lora_surgery.py` 1–272
- `ws_sprint/w2_results.json` 1–800, 801–1600, 1601–2412
- `ws_sprint/w3_micro_braid.py` 1–350, 351–624; `ws_sprint/test_w3_micro_braid.py` 1–127; `ws_sprint/w3_results.json` 1–555

**Batch B — `w4_r2/` (12 files):**
- `w4_r2/STAGE1_REPORT.md` 1–92; `w4_r2/STAGE1_VERDICT.json` 1–302; `w4_r2/WAVE2_RECEIPT.md` 1–100
- Track receipt (filename obtained from WAVE2_RECEIPT.md §4 manifest): `w4_r2/w4_cwc_siliquant/W4_DEVIN_RECEIPT.md` 1–81
- `w4_r2/w4_cwc_siliquant/lakefile.toml` 1–8; `lake-manifest.json` 1–6; `lean-toolchain` 1
- `w4_r2/w4_cwc_siliquant/VerifyAxioms.lean` 1–165 (162 `#print axioms`)
- `w4_r2/w4_cwc_siliquant/CWCSiliQuantCert.lean` 1–520, 521–1040, 1041–1560, 1561–2075
- `w4_r2/w4_cwc_siliquant/w4_cwc_siliquant.py` 1–356; `test_w4_cwc_siliquant.py` 1–123; `w4_results.json` 1–436

## 2. Part A Findings (`ws_sprint/`) — P0: None, P1: None, P2: None

Spot-verified during the read: `WSCompilerCert.lean` has zero imports (pure `Init`), no `sorry`/`axiom`/`native_decide`/`unsafe`/`partial`/`set_option`; `VerifyAxioms.lean` imports only `WSCompilerCert` with exactly 106 `#print axioms` lines matching the receipt's 106-theorem claim. W1 container/oracle/null-separation numbers in `w1_results.json` match `SPRINT_RECEIPT.md` (1,281/1,281; 1,830,400; 1/0/0; 143; 0/63 vs 42/63; 8 codes; 4,424 B packets). W2 pooled metrics in `w2_results.json` (40,320 probes, drift 0.0 / 4.12e-15-class maxima, oracle `0`, `16/25`, `9/25`, `32/5`, `12/5`, `144/25`, 11 controls) reconcile with the receipt table and memo. W3 `w3_results.json` matches the receipt exactly (`133722607/694575`, `(2,1)` on `(19/5,-38/5)`, `1.00030` vs `1.00151`, `17.51%/34.08%` conditional vs `68.85%/95.55%` total-field, 12 controls / 7 codes, `matches_or_beats_all: false`). No bare `assert`s; seeded RNGs throughout; honest `PROMOTED`-container / `PARTIAL` scoping.

## 3. Part B Findings (`w4_r2/`) — P0: None, P1: None, P2: 1

- **P2** — `w4_r2/w4_cwc_siliquant/CWCSiliQuantCert.lean:8`: `set_option maxRecDepth 20000`. Benign (elaboration recursion-depth bump only; kernel checking unaffected, no axiom smuggling), but it is a `set_option` in a cert file that the audit checklist treats as a banned-construct category; recommend removing or justifying.
- **R1 P1 closure status: CLOSED.** `STAGE1_REPORT.md:38-39` and `STAGE1_VERDICT.json` (`tracks.W4.honest_boundaries[0]`) and `WAVE2_RECEIPT.md` §2 all unambiguously state: unconditional `A(24,8,6) <= 92` (`johnson92_of_degree23`, colDegree ≤ 23) and `M <= 88` (`johnson88_of_degree22`, max_deg ≤ 22); `<= 88` at deg=23 is **conditional** on the unproven `ext <= 65 / cliques.length <= 65` premise (`CWCSiliQuantCert.lean:1027-1034` `cliqueCover_extension88`, `:1982-2005` `johnson88_conditional_extension` — both confirmed in source to take the ≤65 premise as hypothesis `hlen`/`hbranch`), with the deg=23 clique-cover reduction and `hammingDist >= 8` end-to-end composition explicitly declared unformalized. Zero remaining "full dichotomy" or unconditional `<= 88` overclaims; no RSS/SHA/table mismatches found (`W4_DEVIN_RECEIPT.md` consistent with `WAVE2_RECEIPT.md` manifest: `w4_results.json` SHA `7af0dbc3…`).

## 4. Verified Invariants & Cross-Artifact Reconciliation

- **W1:** toolchain `v4.36.0`, `"packages": []`, pure-`Init`; 106 `VerifyAxioms` lines ↔ 106 receipt-claimed theorems; all result-JSON metrics match receipt text.
- **W2:** 40,320 = 42×5×12×16 paired probes; exact-`Fraction` oracle values match tests and receipt; `PARTIAL` scope honest (layer-local, live 31B untested).
- **W3:** 8-arm matrix, 1,676 params/arm, 16,384 MC draws, 3/4-axis `PARTIAL` with explicit non-dominance on `spread` — all consistent between `w3_results.json` and `SPRINT_RECEIPT.md`.
- **W4 R2:** 162 `VerifyAxioms` lines ↔ 162-theorem claim; constructive code M=76, degree 19, 2,850 pairs, 2,432/4,864 lifts, 1,024 blocks/regime, −0.2398 dB rotation loss, `1/4` Parseval ceiling, 6/6 R5 codes, `PARTIAL` verdict — all reconcile across `w4_results.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `WAVE2_RECEIPT.md`, `W4_DEVIN_RECEIPT.md`.
- **Python hygiene:** zero bare `assert`s, seeded RNGs, canonical JSON byte-compare receipts, host-path hygiene claims consistent across all receipts.

```
SPRINT_VERDICT: PASS  (or REVISE)
SPRINT_COUNTS: P0=0 | P1=0 | P2=0
W4_R2_VERDICT: PASS  (or REVISE)
W4_R2_COUNTS: P0=0 | P1=0 | P2=1
```
~~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
# INDEPENDENT READ-ONLY ADVERSARIAL AUDIT — W1/W2/W3 + W4 R2

## 1. Files and exact line ranges read (28 files), methodology disclosure

Method: `read_file` only, bounded slices, no execution of any kind.

Batch A — `ws_sprint/` (16 files, all read to EOF):
```
ws_sprint/SPRINT_RECEIPT.md                    1-124   (124/124)
ws_sprint/HALO_WS_SURGERY_MEMO.md               1-77    (77/77)
ws_sprint/lakefile.toml                         1-8     (8/8)
ws_sprint/lake-manifest.json                    1-4     (4/4)
ws_sprint/lean-toolchain                        1       (1/1)
ws_sprint/VerifyAxioms.lean                     1-108   (108/108)
ws_sprint/WSCompilerCert.lean                   1-450, 451-900, 901-1332   (1332/1332)
ws_sprint/w1_ws_compiler.py                     1-350, 351-605             (605/605)
ws_sprint/test_w1_ws_compiler.py                1-131   (131/131)
ws_sprint/w1_results.json                       line 1  (1/1 line; see caveat)
ws_sprint/w2_lora_surgery.py                    1-380, 381-721             (721/721)
ws_sprint/test_w2_lora_surgery.py               1-272   (272/272)
ws_sprint/w2_results.json                       1-800, 801-1600, 1601-2412 (2412/2412)
ws_sprint/w3_micro_braid.py                     1-350, 351-624             (624/624)
ws_sprint/test_w3_micro_braid.py                1-127   (127/127)
ws_sprint/w3_results.json                       1-555   (555/555)
```

Batch B — `w4_r2/` (12 files, all read to EOF):
```
w4_r2/STAGE1_REPORT.md                          1-92    (92/92)
w4_r2/STAGE1_VERDICT.json                       1-302   (302/302)
w4_r2/WAVE2_RECEIPT.md                          1-100   (100/100)
w4_r2/w4_cwc_siliquant/W4_DEVIN_RECEIPT.md      1-81    (81/81)  [9th file, from WAVE2_RECEIPT.md:76 manifest row]
w4_r2/w4_cwc_siliquant/lakefile.toml            1-8     (8/8)
w4_r2/w4_cwc_siliquant/lake-manifest.json       1-6     (6/6)
w4_r2/w4_cwc_siliquant/lean-toolchain           1       (1/1)
w4_r2/w4_cwc_siliquant/VerifyAxioms.lean        1-165   (165/165)
w4_r2/w4_cwc_siliquant/CWCSiliQuantCert.lean    1-520, 521-1040, 1041-1560, 1561-2075 (2075/2075)
w4_r2/w4_cwc_siliquant/w4_cwc_siliquant.py      1-356   (356/356)
w4_r2/w4_cwc_siliquant/test_w4_cwc_siliquant.py 1-123   (123/123)
w4_r2/w4_cwc_siliquant/w4_results.json          1-436   (436/436)
```

Static-only disclosure: I ran no build, no `lake`, no `leanchecker`/kernel replay, no Python, no `pytest`/`unittest`, no hashing, no shell, and no writes. Every claim below is established by reading source text and by hand-arithmetic on the stated constants. Consequently: (a) `lake build RC=0`, `#print axioms` output, `leanchecker --fresh`, `3x -I` runs, RSS figures, wall times, and every SHA-256 are treated as *assertions under audit*, not as verified facts; SHA-256 values are only checked for internal consistency across artifacts (no recomputation was permitted, and no tool in this mode can hash). (b) `ws_sprint/w1_results.json` is a single 2,710-byte line; the reader's per-line cap returned lines 1 with roughly the first 1.24 KB and elided the tail (the `packets` sub-object carrying per-archive byte lengths/SHA-256 and the `profile` string). All semantic fields I cite from that file (`cases`, `correct`, `mla_entries`, `route_errors`, null hit counts, CSR/dense collateral, R5 map) were fully visible; the `4,424 B` archive-size claim could therefore not be confirmed from the JSON itself and is reported as unconfirmed-but-consistent.

---

## 2. Part A findings — `ws_sprint/` (W1/W2/W3)

### P0 — blocking
None.

### P1 — major rigor / coverage / parity

**A-P1-1 `ws_sprint/WSCompilerCert.lean:1048-1050,1167-1170,1219-1222,1224-1228` — the CSR certificate is single-step and conditional on an invariant that is never established, yet is reported as "constructive … zero-spillover".**
`CSR.WellFormed` is introduced only as a `Prop` predicate (`:1048`). Every general splice lemma consumes it as a hypothesis (`hc : c.WellFormed` at `:1168` and `:1220`) and none produces it:
- no theorem proves `(csrFromRules rs).WellFormed`;
- no theorem proves `WellFormed (csrUpdate c e v)` — i.e. no preservation lemma — so the splice lemma cannot be iterated;
- the only "concrete" instances, `csrUpdate_fromRules_insert_hit` (`:1224`) and `..._remove_hit` (`:1227`), are `rfl` evaluations on two-element tables and never touch `WellFormed` at all (the pointed row is read through `csrLookup`, whose definition needs no invariant).

The Python side does exactly what the Lean cannot: `w1_ws_compiler.py:273-284` performs edits and then audits all other entities, and `test_w1_ws_compiler.py:94-101` chains five sequential edits and asserts full non-interference; the production `edit_experiment` (`:498-522`) reports `0/63` vs `42/63`. `SPRINT_RECEIPT.md:32` nevertheless advertises "constructive `CSR.WellFormed` row-pointer splice zero-spillover (`csrRow_update_ne`, `csrLookup_update_ne`, `csrUpdate_fromRules_*`)". The algebra proven is sound; the coverage/parity claim is overstated by one invariant and one induction step. Fix: prove `csrFromRules_wellFormed` and `csrUpdate_wellFormed`, then derive the N-step corollary, or downgrade the receipt wording to "conditional single-splice".

### P2 — non-blocking polish / defense-in-depth

**A-P2-1 `ws_sprint/w1_ws_compiler.py:568` — the separation gate is 10x looser than the reported separation.**
`need(4 * max(*rand_hits, ptq_hits) < total, "KG-W1-2")` accepts any null up to `total/4` = 320/1281 (25.0 %) joint agreement, while the receipt (`SPRINT_RECEIPT.md:26-27`) presents `1 / 0 / 0` and `143/1,281` (11.2 %) as the separation evidence. The recorded numbers are honest; the guard simply does not encode the margin it is cited for, so a future regression to 300/1,281 would pass silently. Prefer an explicit `<= total//10` or a per-null absolute cap.

**A-P2-2 `ws_sprint/w2_lora_surgery.py:491-492` vs `ws_sprint/HALO_WS_SURGERY_MEMO.md:35` — DARE baseline is not the operator described.**
The memo specifies "DARE drops entries independently at `p=0.5`, **rescales survivors by two** and averages". The code applies the mask and sums (`(weights * (rng.random(...) >= .5)).sum(axis=0)`) with no `/(1-p)=2` rescale before `dense_baseline`. Since DARE is a comparator arm, the effect is confined to the baseline's strength, but the memo's description and the implementation disagree; the published `NaiveDARE` row (`w2_results.json:2191-2219`: 3.2721 dB mean drift, 91.35 % suppression) is the unrescaled variant.

**A-P2-3 `ws_sprint/w2_lora_surgery.py:138-144` (and `test_w2_lora_surgery.py:216`) — the "anchored drift = 0" postcondition is a 3e-10 absolute tolerance, not an exactness result.**
`limit = 3e-10 * max(1.0/scale, target_norm)` imposes an absolute floor of `3e-10` independent of target magnitude, so the test itself asserts `verify_allow([[2e-10]], [[0.]])` is `True` — a 2e-10 drift against an exact-zero target is accepted. For the `C = 0` / near-null `C` cases (exercised at `test:84-101`) the anchored postcondition cannot distinguish exact protection from a small leak. This is disclosed qualitatively in the memo ("A tolerance is not an exact-real theorem", `:19`), but the tolerance should be state-dependent (e.g. relative to `max(‖C‖,‖M‖)`), not floored at an absolute constant.

**A-P2-4 `ws_sprint/SPRINT_RECEIPT.md:73` — "covers 17.51 % / 34.08 % of total OOD forecast error" mislabels a coverage probability as an error share.**
`w3_results.json:122-123` shows these are `field_coverage_1sigma = 0.1751048…` and `field_coverage_2sigma = 0.3408434…`, i.e. the fraction of mass inside the ±1σ/±2σ interval, not the fraction of error magnitude explained. The mechanism (`w3_micro_braid.py:504-513`) is a z-score coverage count, and the JSON field names are correct; only the receipt sentence conflates the two. Reword to "1σ/2σ coverage of 17.51 %/34.08 %".

---

## 3. Part B findings — `w4_r2/` (W4 R2 closure + regression)

### R1 P1 closure status: **CLOSED**

Independently confirmed against the Lean source rather than against the prose:
- `CWCSiliQuantCert.lean:1027-1034` is `cliqueCover_extension88` with `(hlen : cliques.length ≤ 65)` and conclusion `23 + code.length ≤ 88`; `:1982-2005` is `johnson88_conditional_extension` whose `hbranch` is `colDegree rows j ≤ 22 ∨ (colDegree rows j = 23 ∧ (filterB (fun r => !(r j)) rows).length ≤ 65)`. The premise is an explicit hypothesis, exactly as R1 described.
- All three stage artifacts now state the split consistently and cite those exact lines: `STAGE1_REPORT.md:20,26,40`; `STAGE1_VERDICT.json:34,37,93`; `WAVE2_RECEIPT.md:14,23,25-26`.
- Zero residual "full dichotomy" claims: every occurrence is negated — `STAGE1_REPORT.md:26` ("does **not** establish … an unconditional dichotomy"), `STAGE1_VERDICT.json:93` ("no unconditional proof … or unconditional dichotomy is claimed"), `WAVE2_RECEIPT.md:25` ("this is **not** an unconditional proof"). The W4 track receipt (`W4_DEVIN_RECEIPT.md`) makes no bound claim at all.
- No SHA/table mismatch: every byte count in the `WAVE2_RECEIPT.md:72-82` manifest matches the on-disk `file_size` for the 11 W4 rows (13,676 / 9,952 / 77,961 / 6,099 / 3,937 / 148 / 156 / 25 / 5,818 / 15,476 / 13,872), and `7af0dbc3721d…` is identical at `STAGE1_VERDICT.json:55` and `WAVE2_RECEIPT.md:65,82` (digest not recomputable in this mode).

### P0 — blocking
None.

### P1 — major rigor / verification-integrity

**B-P1-1 `w4_r2/w4_cwc_siliquant/w4_cwc_siliquant.py:343-352` — `--check` does not check; it overwrites the canonical artifact.**
`main()` parses `--check` as a required no-op flag (`:345`), calls `run_check()` (`:347`), then unconditionally opens `w4_results.json` with mode `"w"` and dumps the freshly computed object (`:348-351`). There is no read of the existing file and no comparison, so the mode can never fail on drift. Contrast the other three tracks, which all compare: `w1_ws_compiler.py:600` (`need(receipt.read_bytes() == result, "W1_STALE_RECEIPT")`), `w2_lora_surgery.py:714` (`require(data == dest.read_bytes(), "ERR_STALE_RESULTS")`), `w3_micro_braid.py:617` (`require(dest.read_bytes() == data, "E_CANONICAL_MISMATCH")`). `WAVE2_RECEIPT.md:65` nonetheless reports "`w4_cwc_siliquant.py --check`: `3/3 RC=0`, `0 B` stderr, bit-exact `7af0dbc3721d`", which the tool does not enforce. The exposure is concrete, not hypothetical: `w4_cwc_siliquant.py:204` selects `math.sumprod` with a silent pure-Python fallback, so on an interpreter without `sumprod` the numerics change, the JSON changes, and `--check` would rewrite it and exit 0. Fix: compare bytes and raise, as in W1/W2/W3 (optionally keep the write behind a separate flag).

**B-P1-2 `w4_r2/STAGE1_REPORT.md:25` and `w4_r2/WAVE2_RECEIPT.md:24` — "uniform `d_E^2 = 8` across all pairs" is false for the constructed lift.**
The object certified is a *minimum*. `w4_cwc_siliquant.py:82-91` (`lift_minimum`) returns `min(same, cross)` with `same = min(4 * (s ^ t).bit_count())`; `w4_results.json:326-329` records `even_min_sq: 8`, `full_min_sq: 4`; the track receipt states it correctly as "Exact **minimum** squared distance" (`W4_DEVIN_RECEIPT.md:13-17`) and "Within a support each disagreement costs four" (`:20-21`). By that same formula, two even sign masks differing in 4 of 6 positions give `4·4 = 16`, and in 6 positions give `24`; both are even-parity words. Hence the 2,432-word even lift contains pairs at `d_E^2 ∈ {8,16,24}`, and the stage report's own preceding sentence ("`euclidSq = 4 * signDiffCount`", `:25`) contradicts the "uniform … across all pairs" claim in the same line. A 2,432-word code with all pairwise distances equal is impossible in `R^24` (equidistant bound `≤ 25`), so the claim is not a rounding issue. Correct wording: "minimum `d_E^2 = 8`, attained; no pair below 8".

### P2 — non-blocking polish

**B-P2-1 `w4_r2/STAGE1_REPORT.md:40` — "proves unconditional `A(24,8,6) <= 92` (`colDegree <= 23`)" overstates by one composition step.**
`johnson92_of_degree23` (`CWCSiliQuantCert.lean:1757-1765`) takes `hcols : ∀ c, c ∈ cols → colDegree rows c ≤ 23` as a hypothesis; nothing in the file derives `∀ c, colDegree ≤ 23` from `hammingDist ≥ 8` (the Johnson chain `5 → 23 → 92` exists only as three separate conditional arithmetic lemmas: `disjointWeight4_bound5` `:1830`, `johnson23_of_degree5` `:1820`, `johnson92_of_degree23` `:1757`). The same document elsewhere states that "end-to-end composition from `hammingDist >= 8` [is] not formalized" (`:26`), and `STAGE1_VERDICT.json:93` and `WAVE2_RECEIPT.md:25` word it correctly ("`<= 92` **at** `colDegree <= 23`"). The word "unconditional" is the only residual imprecision; the ≤88 closure itself is intact.

**B-P2-2 `w4_r2/STAGE1_REPORT.md:5`, `STAGE1_VERDICT.json:16`, `WAVE2_RECEIPT.md:5,14` vs `W4_DEVIN_RECEIPT.md:58` — peak RSS mismatch (22.1 MiB vs 21.9 MiB).**
The track receipt reports the measured W4 figure as "22,420 KiB (**21.9 MiB**)". Stage-level artifacts report `peak_python_rss_mib: 22.1` and "`22.1 MiB`", and the per-track table attributes the study maximum to W4 (`W5 20.0`, `W6 17.2`), so the maximum cannot be 22.1 if W4 is 21.9. 22.1 MiB corresponds to ≈22,630 KiB. Either a different run/mode supplied 22.1, or one of the two figures is wrong; the discrepancy is undisclosed. (Cap compliance is unaffected.)

**B-P2-3 `w4_r2/STAGE1_REPORT.md:25` — `evenParityPacking32` is described more strongly than it is stated.**
The prose says "any 6-bit sign code with `d_H >= 2` has size `<= 32`". The theorem (`CWCSiliQuantCert.lean:560-563`) carries `(heven : ∀ x, x ∈ xs → parity6Even x)` in addition to `Sign6Separated xs`; with `heven` the bound is essentially the size of the even half (`evenSign6Enum_length : … = 32 := rfl`, `:504`). The general (parity-free) statement is true but is not what is proven here. Attribute the even-restricted form: "any even-parity 6-bit sign code with `d_H ≥ 2` has size ≤ 32".

**B-P2-4 `w4_r2/w4_cwc_siliquant/CWCSiliQuantCert.lean:9` — `set_option maxRecDepth 20000` is present and undisclosed.**
It is a resource bound, not a soundness knob, and the `[]` axiom discipline is unaffected; but the W4 track receipt (`W4_DEVIN_RECEIPT.md:78-81`) and `WAVE2_RECEIPT.md:14` advertise "Pure-`Init` … `0w`" without noting the raised recursion depth that makes the `rfl` enumerations (`:502,:504,:827-836,:931-938`) checkable. Disclose it as a build-resource setting (defense-in-depth: an auditor diffing against W1's zero-`set_option` package should not have to discover it).

---

## 4. Verified invariants & cross-artifact reconciliation

**W1 — Lean declaration parity: 106/106, exact 1:1 by name.**
`WSCompilerCert.lean` contains exactly 106 top-level `theorem` declarations (hand-enumerated, `:4` → `:1329`) and `VerifyAxioms.lean` contains exactly 106 `#print axioms` lines (`:3` → `:108`, 108-3+1 = 106) whose names and order match declaration by declaration; `missing = 0`, `extra = 0` confirmed by set comparison. Banned-construct scan over all 1332 lines: no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `noncomputable`, `implemented_by`, `macro`, `syntax`, `elab`, `set_option`, `lemma`, `example`, `private`; zero `import` statements in the cert (default `Init` only); the single non-default import in the tree is `VerifyAxioms.lean:1` importing `WSCompilerCert`, which is the permitted project import.

**W1 — non-vacuity spot-checks that hold.** `round4` (`:810-861`) is a genuine 15-case warrant (`dec 4 (enc 4 w) = w` for `-7 ≤ w ≤ 7`); `round2` likewise. `ptq_ties_even_k2` (`:1297-1301`) is arithmetically correct under Lean's Euclidean `Int` division (`-12 / 8 = -2`, `-12 % 8 = 4`, `2·4 = 8` → tie → even → `-2`; `-3·4/8` similarly `-1.5 → -2`), and `by decide`/`rfl` proofs confirm the intended semantics rather than merely closing goals. `int4_low_bit_depth_witness` (`:1268-1271`) evaluates correctly (`clean 0 = 1 → clean 1 = 2`; `faulty 0 = 1 → faulty 1 = 1`). `mla` (`:759-762`) is the exact absorption identity against `contraction_rearrange`/`s_perm3`; `hbri` (`:784-792`) is the exact conditional kernel invariance; `zEvalPoly_zNorm` (`:597-622`) makes `zpoly_eq_of_znorm_eq` sound without requiring canonical normal forms (determinism of `zNorm` supplies the missing completeness direction).

**W1 — Python/container arithmetic reconciles.** `1 + 64·20 = 1,281` cases; `20·Σ_{n=1..64} n = 41,600` routed tokens; `20·Σ n(n+1) = 1,830,400` MLA entries — all three match `w1_results.json` and the `E_KG-W1-1` invariants at `w1_ws_compiler.py:563-566`. The CSR separation is reproducible from first principles: `RULES[i] = (i%3==1)`, so 21 of the 63 unedited entities already read 1 and exactly 42 read 0; the rank-1 dense update adds `4/5` to every score, flipping precisely those 42 → `42/63`, while the copy-on-write edit flips only the target → `0/63` (`:498-522`). 2-bit lanes admit `{-1,0,1}` and 4-bit `{-7..7}` with the reserved `-2^k-1` code rejected (`:126,:150`), matching `round2`/`round4` exactly; `family_id=10` and `attn_mask=0x25=37` reconcile across `EXT` (`:161-162`), `archive` (`:193`), and `test_w1_ws_compiler.py:47`. R5 map has 8 distinct codes (`w1_results.json`, `kg_w1_3`) and `need(len(set(codes.values())) == len(codes) >= 6)` (`:494`). No bare `assert`; RNGs are `random.Random`/`default_rng` with fixed seeds; no `/home/` literals (paths are `Path(__file__)`-relative, `:595-597`).

**W2 — linear algebra verified symbolically, not just asserted.**
`anchored` reconstructs `Y = C U^T + J N + [(I−J)N]_{r−t}` term-by-term: `a0 = (H^T C)U^T + (H^T L)A_sQ` gives `CU^T + JN` because `HH^T = J` and `col(C) ⊆ col(H)` (`:223`), `residual_l = (I−J)L`, `compact(·,·,r−t)` is Eckart–Young on `(I−J)N`, and `r1 = right_null(r1, um)` re-scrubs so the postcondition `Y U = C` is verified **on the scaled factors** (`:232-235`). `surgery` with `V` builds `target_t = D_u^T V + (D_s Q)^T V`, which equals `T^T V` for the memo's `T = D_u + D_s − VV^T D_s P` since `(I−P)=Q`; the transpose solve then yields `V^T(Y−D_u)U = V^T D_s Q U = 0`, matching the observed `4.99e-15` readout drift at `cos=1` (`w2_results.json:2313`). Law-5 is checked as an identity in `benchmark` (`:571-584`): `‖Q U_r‖_F² = K(1−c²)` and `V_r^T D_s Q U_r = diag(gain·(1−c²))`, with tolerances `2e-11/2e-12`. The exact oracle is independent of NumPy: `16/25 + 9/25 = 1 = ‖v‖²`, `qr_core_singular_values = 32/5, 12/5` is *certified* by orthogonality + core reconstruction + lift equality (`:373-377`), and `rank1_tail_squared = (12/5)² = 144/25` (`:381`). The supplied rational SVD is a candidate certificate, exactly as the memo states.

**W2 — counts, controls, and table reconciliation.** `42` module paths = `21 × 2` (`module_shapes` produces 21 keys per architecture, `:260-277`; Gemma and Muse paths both present, `w2_results.json:2076-2123`). `40,320 = 210 modules × 16 probes × 12 seeds`, and `pool` computes `probes = n·PROBES·len(OOD_SEEDS)` (`:537`), reconciling to `210·192 = 40,320`. Every pooled row matches `SPRINT_RECEIPT.md:44-50` to the printed precision (e.g. OrthNull `0.0000`, `4.12e-15/4.08e-15`, `100.00 %`, `56.52 %` = `(12,032+10,757)/40,320`, margin `0.2934`; TwoSided `1.2766`, `6.5485/4.99e-15`, `76.52 %` = `(16,064+14,789)/40,320`, `0.9261`; UnanchoredSum `16,021/40,320` retained). Rate/scale parity holds: `merged` uses `strength = alpha/r` for `UnanchoredSum-SVD` and `OrthNull`/`TwoSided` operate at the same `alpha/r` before `peft` re-normalisation, so the comparison does not confound anchoring with halving. `11/11` controls are present in code (`:403-416`, includes the `1e200` overflow and the two architecture key mismatches) and in `w2_results.json:2393-2405`; 16 unit tests; zero bare asserts; seeded RNGs; no `/home/` literals (`cpu_torch` uses `Path.home()`, disclosed at `HALO_WS_SURGERY_MEMO.md:75`).

**W3 — parameter count and exact-oracle arithmetic reproduce by hand.**
`1,676 = 36 (stem) + 1,536 (harmonics) + 24 (qmap) + 24 (kmap) + 32 (vmap) + 24 (head)` matches `w3_results.json:280` and `SPRINT_RECEIPT.md:60`. The published exact rational `133722607/694575 ≈ 192.524` is independently reproduced from the fixture: with `a = (1/7,3/14,9/14)`, `u_q = 7/18`, `u_k = (2,3/5,1/9)`, `c = 71/3`, the uncentred Eq.(33) propagation is `c² · Σ_d (Σ_j D_jd²) u_{s,d} ≈ 560.11 × 0.3439 ≈ 192.6` — i.e. the oracle really was computed, not transcribed. `null (2,1)·(19/5,−38/5) = 38/5 − 38/5 = 0`; `bands = (3/4, 3/2, 3/4)`, mean `= 1`; `half∘half` on a length-10 rotation is the identity; `16/25`/`9/25` and the `1/4` Parseval extreme (`10·log10(4/3) = 1.2494`) are consistent with W4's `flat24_hadamard_ceiling`. `12/12` mutant rejections across `7` codes match exactly (1+1+1+2+1+3+3 = 12; `w3_results.json:418-426`). `1,676` params, `16,384` draws, offsets `{6,10,14}`, `100×` nuisance, 8 arms, `3/4` axes with `spread` `false` — all reconcile (`:492-553`). The spread explanation is arithmetically right: FULL gaps `0.000314/0.000431` (0.03/0.04 pp) vs P23 `0.000281/0.0000897` (0.03/0.01 pp), and P23 is flagged on all four spread metrics. 11 unit tests; the autograd differential is `places=13` as claimed (`test:31`); zero bare asserts.

**W4 R2 — Lean parity: 162/162, exact 1:1 by name.**
`CWCSiliQuantCert.lean` contains exactly 162 top-level `theorem` declarations (hand-enumerated `:60` → `:2069`); `VerifyAxioms.lean` contains exactly 162 `#print axioms` lines (`:4` → `:165`). Banned-construct scan over all 2075 lines: no `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`opaque`/`noncomputable`/`implemented_by`/`macro`/`syntax`/`elab`/`lemma`/`example`; zero `import` in the cert; one permitted project import (`VerifyAxioms.lean:1`); the single tool-directive is `set_option maxRecDepth 20000` at `:9` (see B-P2-4). Both `lean-toolchain` files pin `leanprover/lean4:v4.36.0`; both `lake-manifest.json` files declare `"packages": []`.

**W4 R2 — non-vacuity of the named theorems.**
Binary–Euclidean bridge: `binaryIdentity` (`:115-165`) is proved by full case analysis over head bits and gives `hammingDist + 2·dotBin = weight u + weight v`; `weightSix` (`:167-173`) then yields `d_H ≥ 8 ↔ dot ≤ 2` through `weightEqArithmetic` (`:97-113`), and `weightEqArithmetic` is a genuine two-direction cancellation argument, not a `decide` on a fixed instance. `liftSameDist` (`:179-219`) proves `euclidSq = 4·signDiffCount` with the correct `+4` cases; `liftCrossGeHamming` (`:243-274`) proves `euclidSq ≥ hammingDist` by `Nat.add_le_add ihh (by decide)` over 16 concrete head cases; `liftCrossEight` (`:784-792`) composes them to the `≥ 8` lower bound. `evenParityPacking32` (`:560-570`) chains `sign6SeparatedNodup` → `nodup_incl_length_le` → `evenSign6Enum_length = 32 (rfl)`, i.e. a real cardinality argument. `optEvenSign6_optimal` (`:1425-1445`) is universal over `Int⁶`: `repScore_le` + `score6_rep` reduce score comparison to the represented cost, `sum6_flip` gives `2|x_i|`, and `minIndex6_le` supplies the minimum, including the odd-parity branch via `signAt_mismatch`. `flat24_hadamard_ceiling` (`:1639-1648`) proves `|⟨x,v⟩| ≤ 6c` by `dotInt_ternary_bound`, then `4·dot² ≤ 24c²·6 = 144c²`, i.e. `cos² ≤ 36c²/144c² = 1/4` — the exact ceiling the receipts quote. Johnson lemmas are genuine double counting: `incidenceDoubleCount` (`:1483-1504`) proves `rowWeightSum = colDegreeSum`; `johnson92_of_degree23` gives `6M ≤ 24·23 = 552 → M ≤ 92`; `johnson88_of_degree22` gives `6M ≤ 528 → M ≤ 88`; `johnson23_of_degree5` and `disjointWeight4_bound5` supply the `5 → 23` link; `colDegree5_saturated23` (`:1807-1818`) proves the saturated leave (`253 − 230 = 23`, `22 − 20 = 2`). Each hypothesis set is satisfiable, so no theorem is vacuously true.

**W4 R2 — Python/JSON reconciliation.** `76` supports, all 24 degrees `19` (`19·24 = 456 = 6·76`), `2,850 = C(76,2)`, `2,432 = 32·76`, `4,864 = 64·76`, `1,024 = 8·128` blocks/regime — all match `w4_results.json` and every stage narrative. Rate arithmetic is exact: `2,432` and `2,208` both need 12 bits, `4,864` needs 13, dense RTN 24; `76/77/88` bits per block as stated. `-0.239756 dB` and `mean_cos2 0.4213964` match "−0.2398 dB, 0.4214"; dense RTN `0.6375393` matches `0.6375`; `flat_ceiling_db = 10·log10(4/3) = 1.2493874` matches `1.2494`. `6/6` controls, `PARTIAL` verdict, zero bare `assert`s (production uses `require`), seeded `random.Random`/`default_rng`, output path derived from `__file__` (no host literals). All eleven manifest byte counts match the on-disk sizes exactly; the W4 results digest is internally consistent across the three stage artifacts.

**Known-strength notes (not defects, but required context for the verdicts):** W2's `100 % ALLOW retained` for both anchored arms and W3's `0/0` read-null drift are structural consequences of the protected span (`Y U = C`) and the `diag(I₄,0)` read projection respectively — both memos disclose this ("measured trade-off, not evidence of off-span generalization", `HALO_WS_SURGERY_MEMO.md:47`; `Omega_read = diag(I4,0)`, `w3_micro_braid.py:266-267`), and the corresponding negative controls are real (rotated PTQ `143/1,281`, dense `42/63`, `69.26×` inflation for the non-HBRI twin).

---

```
SPRINT_VERDICT: REVISE
SPRINT_COUNTS: P0=0 | P1=1 | P2=4
W4_R2_VERDICT: REVISE
W4_R2_COUNTS: P0=0 | P1=2 | P2=4
```

session_id: local-4fad16c098dbf638ed17ec73ac883c52de5e65e14f483675aa85080a4190817a
~~~~
