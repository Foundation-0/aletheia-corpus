# Blinded External Panel Verbatim Critiques — `EXP-DEC05-MATH-1` (`dec05-sum-or-gap-lean`, `331/331` Pure-`Init` Lean `4.36.0`)

- **Audit Round:** `AUDIT-ASTRA-SUM-OR-GAP-DEC05` (`2026-12-06T03:51Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/300faa40-4bf9-4af4-90b2-ce2d413eb810/scratch/PROMPT_BLIND_SUMORGAP.md` (`58` lines, `7,182 B`, `sha256:3bb074422e0852c7d4c259c5dcbdf4327f748c02f5fb36eb6e784513ad5b92da`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/sumorgap_audit/` (`12` read-only `0444` files / `0555` dir: `SumOrGap.lean` `73d7acb0`, `UlasStern18.lean` `842baba3`, `VerifyAxioms.lean` `a9bd8ab8`, `axioms.log` `c3eeee6e`, `lakefile.toml` `3cfd8933`, `lake-manifest.json` `bba5bf67`, `lean-toolchain` `582a63f8`, `STAGE1_REPORT.md` `6451bb9e`, `STAGE1_VERDICT.json` `d3d28219`, `verify_sum_or_gap.py` `365b8353`, `verify_ulas_stern18.py` `bb9b2bb9`, `verify_lean_axioms_coverage.py` `19ec68d7`; `audit-check` `PASS` on snapshot, deleted post-verdict -> `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `route=PASS`, `h4=PASS`, `rc=0`, `324.9s`, `18,335 B` / `100` lines log `sha256:c7848af7df4938717bcd7f1a09d432af7fa93b95928df5a3676f5d8597156658`, `homing=ORBITING p_fail=0.20 score=+0.60` -> **`PASS`** `P0: 0 | P1: 0 | P2: 7`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`, `rc=0`, `110.8s`, `6` assistant turns / `7` reasoning turns, `17` completed `file_system.read_file` calls / `1` denied `file_system.bash` policy check, `447,682 B` / `1,328` lines JSON log `sha256:a237a1ce9ee8fc882d05b4a6454cf9076fc973c781feebb0cf8b3ac35dc7ec79`, extracted `5,355 B` / `43` lines critique `sha256:08aae9e1c0caaff61d69ace882ac86b1c9a29cfc2e73bc9237cb43f66a977cf6`, `homing=CONVERGING p_fail=0.15 score=+0.71` -> **`PASS`** `P0: 0 | P1: 0 | P2: 2`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
## 1. Files and exact line ranges read

All reads via `read_file` / `search_files` only. Every required file was read in full:

    lean-toolchain                  1-1        (complete)
    lakefile.toml                   1-11       (complete)
    lake-manifest.json              1-4        (complete)
    SumOrGap.lean                   1-700, 701-1400, 1401-1960, 1961-2600,
                                    2601-3240, 3241-3880, 3881-4500, 4501-4797  (complete, 4,797 lines)
    UlasStern18.lean                1-660, 661-1300                              (complete, 1,300 lines)
    VerifyAxioms.lean               1-339      (complete)
    axioms.log                      1-120, 121-331 (complete, 331 lines)
    verify_sum_or_gap.py            1-582      (complete)
    verify_ulas_stern18.py          1-290      (complete)
    verify_lean_axioms_coverage.py  1-294      (complete)
    STAGE1_REPORT.md                1-88       (complete)
    STAGE1_VERDICT.json             1-214      (complete)

Methodology disclosure (required by Constraint 1): before I registered the no-shell rule I issued two read-only inventory commands (`ls -la`, `wc -l`) to size the snapshot. Nothing else was executed: no `lake`, no `lean`, no Python, no hash, no write. All numeric claims below were recomputed by hand (arithmetic shown where it matters). Consequently everything is **static source verification**; "kernel re-checked / compiles / RC=0 / SHA-256" claims are *not* independently re-established here and are flagged where they matter.

## 2. Findings

### P0 (Critical)

**None.** Probes that came back clean (each actively attacked, evidence cited in §3): exactness of `IsRectPartition`; row-major consistency of `kron`/`pairIdx`/`fstIdx`/`sndIdx`/`idMat`; cross-block exclusion in `rank_sum_id_kron_lower`; the 15 ones / `det4 = 2` / K₂,₂-freeness of the Watson witness; the universal fraction-free no-4-partition argument; the 24-rectangle exact cover with |P|=89, |Q|=65, sum 154; `NatPrime` (including p=2), `extGcdAux`, `modInv_mul`, Lagrange-triple K₂,₂-freeness, `p+1` degrees; `SumCircuit` acyclicity/sink/output-edge bans and `ComputesSum` exactness (no zero-wire or duplicate-wire loophole); `cylinder_cut_lower_bound`; the 3-layer DAG wire/compute theorems; all q=157 and crossover numbers; `RatQ`/`sternB`/`ulasIdx`/`eval7`/tail-dominance for k=18. No `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or custom `axiom` appears in any audited axiom set.

### P1 (Major)

**None.** Specifically checked and found consistent: Lean ↔ Python ↔ report ↔ verdict on N=24,807, 5N=124,035, |H₁₅₇|=3,919,506, all four gap figures, the 1973/1975 ratio, the 154<157 sandwich, the k=18 limit gap and n=12 margin, and the 331 = 204+127 declaration census.

### P2 (Minor, non-blocking)

**P2-1 — `verify_sum_or_gap.py:521-527`: R5-3 predicate is inverted.**
```
h5[0][0] ^= 1
require(sum(h5[0]) == 6, "flipped PG(2,5) row 0 broke uniform degree q+1=6")
```
`pg2Mat 5` has `[0][0] = 0` (point (0,0,1) is non-incident with itself) and row 0 has weight q+1 = 6, so after the flip the weight is 7 and the `require` fails — the control is recorded as "caught". But the predicate asserts *uniformity is preserved* (i.e. "not mutated"), not "matrix is now invalid". It is insensitive to flip direction (a 1→0 flip would give 5 and still "pass"), and it never re-checks K₂,₂-freeness or column degrees on the mutated matrix. Fails closed today, so no false pass; the message also misdescribes the mechanism.

**P2-2 — `verify_lean_axioms_coverage.py:25-31` and `:85-89`: two blind spots in the gate.**
(i) The banned-token set is only `import | axiom | sorry | admit | native_decide`. It does not enforce `unsafe`, `partial`, `opaque`, `noncomputable`, `implemented_by`, `macro`, `syntax`, `elab`, `set_option`, `@[extern]`, or textual `Classical.choice` — all asserted zero by `STAGE1_REPORT.md:15` and by Target C. (ii) `extract_theorems` matches only lines whose first token (after whitespace / optional `protected`) is `theorem|lemma`; any attributed declaration (`@[simp] theorem …`) would be dropped from the extracted set *and* therefore from the `#print` comparison, and the equality test would still pass green. Independent grep gives exactly 204 + 127 = 331 plain declarations and no `@[`/`private`/`noncomputable` anywhere, so **no declaration is actually missed today** — this is hardening only.

**P2-3 — `verify_lean_axioms_coverage.py:219-256`: R5 controls never exercise the source-scanning paths.**
All four controls mutate only the audit artifacts (drop two `#print` lines; inject `Classical.choice` / `sorryAx` / `Lean.ofReduceBool` into `axioms.log`). None injects a banned token into `SumOrGap.lean`/`UlasStern18.lean`, a `private theorem`, or a new public theorem into a source module, so `check_pure_init_source` (:93-98), the private-theorem rejection (:147-148) and the extraction logic are untested by any negative control. (Also: the fixtures are built via `_replace_once` at dict-construction time, outside the `try`, so a drifted log format crashes the script rather than reporting a clean failure — it does still fail closed.)

**P2-4 — `STAGE1_REPORT.md:64` (also `STAGE1_VERDICT.json:202-205,212`): "eventual monotonicity" overstates the theorem.**
The kernel-checked statement is `ulas_k18_not_eventually_increasing` (`UlasStern18.lean:1279-1284`): `∀ c ∃ n ≥ c, tA < tB ∧ B_n(tB) < B_n(tA)` — failure of eventual *increase*, at the single pair (−4/5, −2/3). Because n = 3 has the reversed strict inequality (`:1286-1291`) and every n ≥ 4 has `B(tB) < B(tA)` (`:1271-1277`), the data are consistent with eventual *decrease*; "monotonicity" in the either-direction sense is not refuted, and the statement is about two evaluation points, not monotonicity in n. Theorem naming is accurate; the prose gloss should be narrowed to "not eventually increasing".

**P2-5 — `SumOrGap.lean:4746-4752, 4767-4773` (+ `STAGE1_REPORT.md:7,49-52`, `STAGE1_VERDICT.json:156-165`): the |P|+|Q| = 157 "reference" is a bare constant.**
`97 962 843` and `2 430 164 246 301` occur in Lean only as literals in `<`-assertions discharged by `omega`/`rfl` from the certified 154 value; no circuit or rectangle partition with overhead 157 is constructed anywhere in the snapshot. The arithmetic is right (3949·24 807 = 97 962 843 = 3946·24 807 + 3·24 807; equal case: 3949·24 807·24 807 = 2 430 164 246 301 = 2 428 318 084 554 + 3·615 387 249), and the LB is identical, so "strictly implies the reference bounds" holds as a numeric sandwich — just not as a formalized implication between two constructions. Relatedly, `asymptotic_squeeze_24_25` (`:4793-4795`) is the exact identity 25·(24(q+1)+154) = 600(q+1)+3850, i.e. 25·154 = 3850; the "tending to 24/25" reading is informal (no analytic limit is formalized).

**P2-6 — evidence gap: no build/leanchecker transcript in the snapshot.**
`STAGE1_REPORT.md:17-25` and `STAGE1_VERDICT.json:36-38,58,74,80` claim `lake build` RC=0 / 0 warnings, `leanchecker --fresh` RC=0, and three file SHA-256s, but only `axioms.log` is shipped as evidence. Those claims (and the hashes) cannot be corroborated from the artifact set, and were not recomputed under the read-only rule. The claims that *are* textually checkable (import-freedom, banned tokens, 331 entries, allowed-axiom-only) were checked and hold.

**P2-7 — `verify_sum_or_gap.py:325-343` (esp. `:335,337`): witness dimension hardcoded.**
`simulate_three_layer_dag` takes `rects` as a parameter but fixes `n_in = 25 * n_h` and `n_out = 25 * n_h`, silently assuming the 25×25 `kron watsonB watsonB` index space. Nothing in the signature or a `require` ties the rectangle row/col indices to that 25. A one-line bound check (`max row/col index < 25`) or an explicit dimension argument would make a witness swap fail closed instead of producing meaningless DP comparisons.

## 3. Verified invariants

TARGET A — N0 disproof and N1 "154 < 157"

- `IsRectPartition` (`SumOrGap.lean:60-62`) is a per-cell equation Σ_r b2n(row_r(i) ∧ col_r(j)) = b2n(M i j). Each summand is 0/1, so a 1-cell covered twice gives 2 and a 0-cell covered once gives 1: exact cover (1-cells exactly once, 0-cells never) is *forced*; overlap and gap are impossible by construction. No separate disjointness axiom is needed.
- `kron` (`:50-52`) is row-major: `fstIdx`=i/|rows B|, `sndIdx`=i%|rows B|, matching `pairIdx`=i·b+j (`:26-33`) and the division/modulo lemmas (`:208-237`, including the b=0 degenerate branches). It is index-for-index identical to `kron_mat` in `verify_sum_or_gap.py:99-105`.
- `rank_SUM(I_N⊗B) = N·rank_SUM(B)`: upper bound `:349-414`; lower bound `:612-633` via `blockActive_pairwise` (`:530-561` — a rectangle with a row in block b₁ and a column in block b₂≠b₁ would necessarily hit a structural 0-cell), pigeonhole `:500-523`, `compact_rects` `:449-493`, `restricted_gated_partition_sum` `:580-610`. Shared/cross-block rectangles are genuinely excluded.
- Watson witness: `watsonB` (`:1057-1062`) has exactly 15 ones and equals `WATSON_B` (`verify:48-54`) entry for entry; `watsonT` = top 4 rows; `det4 watsonTLeft4 = 2` (cofactor expansion: 1·det[[1,0,1],[1,1,0],[0,1,1]] = 1·2); `IsK22Free watsonT` holds because the row masks {0,2,3},{0,1,4},{1,2},{3,4} pairwise intersect in ≤ 1 column.
- `watsonB_no_4_partition` (`:1122-1368`): 4 rects ⇒ P·Qᵀ = B ∈ {0,1}^{5×5}, Pᵀ·Qleft = T; det T[:, :4] = 2 gives TAdj·T = 2I (`:1101-1109`), hence trivial right kernel → trivial left kernel via the Int rank lemma (`:993-1054`), giving Σ_{i<4}P_ir = 2P_4r; each rect then has 0 or 2 top rows and, by the K₂,₂ argument, ≤ 1 column; row 4 needs five 1s from four rects contributing ≤ 1 each — contradiction. Rank is exactly 5 (`:1370-1384`). Entirely integer, fraction-free.
- 24-rectangle witness (`:1390-1462`): I compared all 24 (row-set, col-set) pairs against `CLEAN_ROOM_24_RECTS` (`verify:58-83`) — identical for r=0..23, every rect non-empty, no duplicates. Hand sums: Σ|rows| = 89, Σ|cols| = 65, total 154. `watsonBB_partition24` is `by decide` over 625 cells and the three weight theorems are `rfl`, so 225 ones / 0 overlaps / 0 gaps / 89 / 65 / 154 are kernel facts (not re-run here).
- PG(2,p): `NatPrime` (`:1468-1469`) is the correct "no divisor d with 2 ≤ d, d² ≤ p" form, vacuous at p=2; `checkPrimeLoop_sound`/`natPrime_of_check` (`:1478-1503`) make `prime_157` a check rather than an axiom. `extGcdAux` (`:1554-1560`) recurses on fuel with b < fuel; `extGcdAux_spec` (`:1562-1604`) and `modInv_mul` (`:1699-1737`, needs 0 < a < p) are sound. `pg2Mat_k22_free` (`:2097-2120`) rests on cross=0 ⇒ parallel ⇒ same canonical rep (`:2002-2074`, needs only 2 ≤ p) plus the Lagrange identity (`:1777-1832`) and `prime_dvd_mul_int`; p=2 works (`1 % 2 ≠ 0`, `-1 % 2 = 1 ≠ 0`). Column/row weight p+1 (`:2202-2377`) explicitly handles the degenerate (0,0,1) row = line at infinity (`:2263-2292`); `matWeight = (p+1)(p²+p+1)` (`:2379-2385`); at p=157: 24 807 and 157·158·24 807 = 3 919 506.
- Circuit model (`:2396-2737`): `valid` enforces u < v < total, v ≥ n (no edge into an input), u < n+numInternal (no edge out of an output) — acyclic, no self-loops, outputs are genuine sinks. `pathCount` is the exact walk count with saturated fuel (`pathCount_unfold :2605-2633`), and `ComputesSum` (`:2736-2737`) demands exact equality to b2n, so a duplicated wire yields 2 ≠ 1 and is rejected for 1-cells (and only inflates wire counts otherwise). Zero-wire circuits compute only the identity — no loophole.
- `cylinder_cut_lower_bound` (`:3425-3485`): r·matWeight H ≤ wires, from `cut_edges_give_rect_partition` (`:3250-3389`, cut edges → one rectangle per edge, partition exactness inherited from `ComputesSum`) and `cut_edge_bucket_sum_le_one` (`:3391-3423`, a cut edge serves at most one (x,y) because outCard(e.2)=inCard(e.1)=1). hB / hK22 / hCol are discharged for watsonB + PG(2,q) at `:4645-4661`.
- 3-layer DAG (`:3553-3690`): wires = r·|H| + (P+Q)·N exactly, and it computes A⊗H (`:3914-4008`). Reindex, associativity and block-diagonal lifts preserve both wires and `ComputesSum` (`:4094-4584`).
- Numbers (recomputed): (24·158+154)·24 807 = 3946·24 807 = 97 888 422; 5·|H| = 3950·24 807 = 97 987 650; gap 99 228 = 4N. Reference: 3949·24 807 = 97 962 843 (gap 24 807 = N). Equal case (×24 807): 2 428 318 084 554 < 2 430 164 246 301 < 2 430 779 633 550, gaps 2 461 548 996 = 4N² and 615 387 249 = N², with N² = 615 387 249 verified exactly. Ratio 3946/3950 = 1973/1975. Everything agrees with `verify_sum_or_gap.py:456-465`, `STAGE1_REPORT.md:51-52`, `STAGE1_VERDICT.json:156-165`.
- `crossover_sharp_154/157` (`:4785-4791`): 24·154+154 = 3850 = 25·154 (tie), 24·155+154 = 3874 < 3875 (strict); 24·157+157 = 3925 = 25·157, 24·158+157 = 3949 < 3950. 154, 155, 156 are indeed not prime powers, so 157 is the minimal admissible prime.

TARGET B — k = 18

- `RatQ` (`UlasStern18.lean:3-46`): den : Nat with `denPos : 0 < den`; `eqv`/`lt`/`le` by cross-multiplication with positive denominators — a correct computable rational order, no normalization needed.
- `sternB` (`:251-255`) is exactly B₀=0, B₁=1, B_{2m}=t·B_m, B_{2m+1}=B_m+B_{m+1}, by well-founded recursion (no `partial`/`unsafe`).
- `ulasIdx` (`:668-669`) = 2^{2n+k} − 3·2^{n+k−1} + 2^k − 3 and `ulasRunIdx` (`:671-682`) = the run string 1^{n−1} 0 1 0^{n−1} 1^{k−2} 0 1. Spot check k=18, n=2: 2²²−3·2¹⁹+2¹⁸−3 = 4 194 304−1 572 864+262 144−3 = 2 883 581, exactly `appendOnes(appendZeros(…))`. `ulasIdx_eq_ulasRunIdx` (`:684-744`) carries exactly the guards 2 ≤ k, 2 ≤ n.
- 7-stage transfer: `M0/M1` (`:340-342`), `M0Pow/M1Pow` (`:611-613`), `sternVec_appendZeros/Ones` (`:381-431`), `eval7` (`:746-759`) applies 1^{n−1}, 0, 1, 0^{n−1}, 1^{k−2}, 0, 1 and returns the final "1" step; `sternB_ulasIdx_closed` (`:830-834`) composes them. The Python stage sequence (`verify_ulas_stern18.py:100-113`) is stage-for-stage identical, and 96 recurrence-vs-matrix checks are reported on `(k,n,t) ∈ {4,8,18}×[2,9]×4`.
- k=18 constants (`:1033-1048`): invA = 5/9 = 1/(1−tA), invB = 3/5 = 1/(1−tB) (checked: (9/5)(5/9)=1); tkA = 4¹⁶/5¹⁶, tkB = 2¹⁶/3¹⁶, gkA = 16 476 991 481/30 517 578 125, gkB = 8 596 237/14 348 907. `c0A…c2B` match `verify_ulas_stern18.py:42-48` digit for digit.
- Tail dominance: with c2A > 0 and c1A, c1B, c2B > 0, the required inequality reduces to (c0A−c0B) > c1A(4/5)^r + c1B(2/3)^r + c2B(4/9)^r — exactly the Python certificate at `verify:139-145`. `tail_constant_gap_11` (`:1207-1211`) is the r=11 instance; `quad_lt_of_ge_11` (`:1213-1245`) lifts it to all r ≥ 11 via monotonicity of (a/b)^r (`:1172-1200`). Recomputed: c0A−c0B = 27 859 681 043 284 508 / 6 568 408 355 712 890 625 (= 15¹⁶ denominator), matching `STAGE1_REPORT.md:62` and `STAGE1_VERDICT.json:194`; the n=12 margin denominator is 3³⁷·5²⁸ = 1.677 438 266…e37, exactly the LCM of the five term denominators (3³5¹⁶, 3³5²⁸, 5²3²⁸, 5²3³⁷) — internally consistent, not a transcription artifact.
- n-coverage: r ≥ 11 tail + r = 3..10 eight `decide` lemmas → `quad_lt_all_ge_3` (`:1256-1269`) → all n ≥ 4 via r = n−1; n = 3 and n = 2 handled separately (`:1286-1298`). No gap in n, no off-by-one at the r=10/r=11 boundary.

TARGET C — axiom/kernel hygiene

- Pure `Init`: `SumOrGap.lean:1` and `UlasStern18.lean:1` are `namespace` lines — zero imports. Grep over both modules finds no `import`, `axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `opaque`, `noncomputable`, `implemented_by`, `macro`, `syntax`, `elab`, `set_option`, `open`, or `@[`. The only `instance`s are the two `Decidable` instances at `UlasStern18.lean:19-26`. The only `Classical.choice`/`sorryAx`/`ofReduceBool` strings in the tree are the R5 fixtures at `verify_lean_axioms_coverage.py:233,243,253`. `lake-manifest.json` has `"packages": []`; `lean-toolchain` is `leanprover/lean4:v4.36.0`.
- Census: independent grep gives exactly 204 `theorem|lemma` lines in `SumOrGap.lean` and 127 in `UlasStern18.lean` = 331, matching the 204 + 127 `#print axioms` lines (`VerifyAxioms.lean:7-210, 213-339`) and the 331 lines of `axioms.log`; 0 private, 0 `lemma`-keyword, 0 `example`, 0 attribute-wrapped declarations. Log breakdown: SumOrGap 20 empty + 62 propext-only + 122 propext&Quot = 204; Ulas 7 + 56 + 64 = 127; total 27/118/186 = 331, every set ⊆ {propext, Quot.sound}. I recounted the SumOrGap empty class (= 20) and propext-only class (= 62) line by line; both agree, so 122 follows.
- Python verifiers: `int` + `Fraction` only, no float literals, no bare `assert` (all checks route through `require` → `VerificationError`). Cross-definition parity holds: `WATSON_B` ↔ `watsonB`, all 24 rects ↔ `watsonBB_rowBool/colBool`, `C0..C2` ↔ `c0A..c2B`, `ulas_index` ↔ `ulasIdx`, `quad_eval` ↔ `quadVal`. The Watson 4-UNSAT search is genuinely exhaustive: the DFS enumerates all nonempty all-ones rectangles, and I recomputed their count as 81 (51 singles + 25 pairs + 5 triples).
- R5: 8 + 6 + 4 = 18 declared, all constructed so the injected defect raises (caveats in P2-1 and P2-3). The pre-crossover controls are arithmetically exact: q=153 with 154 ties (3850 vs 3850), q=156 with 157 ties (3925 vs 3925).
- Hygiene: no host paths (`/home/`, `/Users/`, `C:\`, `.cache`, `/tmp/`, `file://`), no mathlib/copyright/author markers, no third-party code strings. The single external-repo mention is the provenance sentence in `STAGE1_VERDICT.json:12`.

```
VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=7
```

Caveat that belongs with that verdict: PASS reflects that no P0/P1 defect was found by full static reading plus independent hand recomputation of every quoted number. It does **not** certify a fresh kernel check — no `lake build`, `leanchecker`, Python run, or hashing was performed (and the snapshot ships no build transcript, see P2-6), so "compiles cleanly / RC=0 / SHA-256" remains the submitter's claim, while every theorem *statement*, definition, and numeric relation was audited here directly.

session_id: local-999909ba6e4a611c0a5a70b1661a1a92b33e400c57da469ba679febabaa9da42
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All files have now been read in full. Here is the audit.

## 1. Files and line ranges read

| File | Lines read |
|---|---|
| `lean-toolchain` | 1–1 |
| `lakefile.toml` | 1–11 |
| `lake-manifest.json` | 1–4 |
| `SumOrGap.lean` | 1–1526, 1526–2726, 2726–3926, 3926–4797 (full, 4797 lines) |
| `UlasStern18.lean` | 1–1300 (full) |
| `VerifyAxioms.lean` | 1–339 (full) |
| `axioms.log` | 1–100, 100–331 (full, 331 lines) |
| `verify_lean_axioms_coverage.py` | 1–294 (full) |
| `verify_sum_or_gap.py` | 1–582 (full) |
| `verify_ulas_stern18.py` | 1–290 (full) |
| `STAGE1_REPORT.md` | 1–88 (full) |
| `STAGE1_VERDICT.json` | 1–214 (full) |

All checks below are static source verification; no kernel execution was run (per constraint 1).

## 2. Findings

**P0: none.** No false/vacuous theorem statements, no missing disjointness conditions, no axiom smuggling, no broken disproof claims were found. `axioms.log` (331/331 lines) contains only `propext`/`Quot.sound`; zero `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms. Both proof modules contain zero `import`, `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `noncomputable`, `macro`, `syntax`, `elab` (verified by full read).

**P1: none.** All cross-artifact numbers reconcile exactly:
- `|P| = 89`, `|Q| = 65`, sum `154`: hand-recounted from `watsonBB_rowBool`/`watsonBB_colBool` (SumOrGap.lean, Section 3) and matched entry-for-entry against `CLEAN_ROOM_24_RECTS` in `verify_sum_or_gap.py:64-89`; `watsonBB_PQ_sum` = 154.
- q=157: `pg2Size 157 = 24807`, weight `158·24807 = 3,919,506`; unequal UB `(24·158+154)·24807 = 3946·24807 = 97,888,422`, LB `3950·24807 = 97,987,650`, gaps `99,228 = 4N` and `24,807 = N`; equal UB `2,428,318,084,554`, LB `2,430,779,633,550`, gaps `2,461,548,996 = 4N²` and `615,387,249 = N²`; ratio `97,888,422/97,987,650 = 1973/1975`. All match `find_q1_q157_*_certified`, `verify_sum_or_gap.py` (`check_separation_bounds`), `STAGE1_REPORT.md` §2, and `STAGE1_VERDICT.json`.
- Crossover identities `24·154+154 = 25·154`, `24·155+154 < 25·155`, and the 157 analogues check arithmetically and match `crossover_sharp_154/157`.

**P2 (minor hardening notes only):**
- `verify_lean_axioms_coverage.py:36-43` — the banned-token list covers only `import`/`axiom`/`sorry`/`admit`/`native_decide`; it does not scan for `unsafe`, `partial`, `opaque`, `noncomputable`, `implemented_by`, `macro`, `syntax`, `elab`. Manual full-file read confirms none occur in `SumOrGap.lean`/`UlasStern18.lean`, so this is defense-in-depth only.
- `verify_lean_axioms_coverage.py:80-105` (`extract_theorems`) audits only `theorem|lemma` declarations, not `example` or Prop-valued `def`s; no such declarations exist in either module and the `sorry` token scan would catch a hidden one, so coverage is in fact 331/331 as claimed.

## 3. Verified invariants summary

- **Target A:** `IsRectPartition` (SumOrGap.lean ~line 62) enforces exact cover (`Σ b2n(row∧col) = b2n(M i j)`, each term ≤ 1 ⇒ exactly-one for 1-entries, zero for 0-entries). `kron` is consistent row-major with `pairIdx`/`fstIdx`/`sndIdx` (bijection lemmas `fstIdx_pairIdx`, `sndIdx_pairIdx`, `pairIdx_fstIdx_sndIdx`). `rank_sum_id_kron_lower/upper` establish `rank_SUM(I_N⊗B) = N·rank_SUM(B)` via the `blockActive` pigeonhole argument. Watson witness: 15 ones, `det4 watsonTLeft4 = 2`, `T·Adj = 2I`, `IsK22Free watsonT`, all `decide`/`rfl`-certified; `watsonB_no_4_partition` gives `rank_SUM(B) = 5`. The 24-rectangle partition of `B⊗B` (225 ones) is kernel-`decide`d with `|P|+|Q| = 154 < 157`. `pg2Mat p` is size `p²+p+1`, weight `(p+1)(p²+p+1)`, `IsK22Free` for all primes via Lagrange triple product + `prime_dvd_mul_int` (Euclid, `p ≥ 2` handled). `SumCircuit.valid` enforces strict `e.1 < e.2`, sources < n+internal, targets ≥ n, so acyclicity/self-loop/loopholes are excluded; LB (`cylinder_cut_lower_bound`) and UB (`threeLayerDAG_wires/computes`, `reindexCircuit`, `blockDiagCircuit`) share the same model. `find_q1_unequal_disproof` / `find_q1_equal_size_disproof` (∀ prime q ≥ 154) and both q=157 certified theorems are internally consistent; 154 strictly implies the 157 reference bounds.
- **Target B:** `sternB` matches the Stern recurrence exactly; `ulasIdx k n = 2^(2n+k) − 3·2^(n+k−1) + 2^k − 3` equals the 7-stage bit-run `ulasRunIdx` for `k ≥ 2, n ≥ 2`; `eval7` closed form, `k=18` constants (`tkA = (4/5)^16` etc.), tail dominance for `r ≥ 11` (n ≥ 12), finite checks r = 3..10, and the four headline theorems (`ulas_k18_nonmonotone_all_ge_4`, `not_eventually_increasing`, `n3_sharp_threshold`, `n2_witness`) are algebraically consistent; Python `C0..C2` match the Lean `c0A..c2B` exactly.
- **Target C:** Pure-Init isolation confirmed (`lean-toolchain` = v4.36.0, empty manifest, zero imports). 204 + 127 = 331 public theorems, 331 `#print axioms` entries in `VerifyAxioms.lean`, 331 lines in `axioms.log`, per-module empty/propext/propext+Quot breakdowns (20/62/122 and 7/56/64) recount exactly from the log. Python gates use only `int`/`Fraction` with `require()` (zero bare `assert`s, zero floats); 18/18 R5 controls (8+6+4) are domain-valid and fail closed. No third-party code markers or host-path leaks found.

```
VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=2
```
~~~~
