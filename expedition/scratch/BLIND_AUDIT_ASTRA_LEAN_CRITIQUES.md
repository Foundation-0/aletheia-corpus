# Blinded External Panel Verbatim Critiques — `astra-lean-sprint` (`703/703 []` Pure-`Init` Lean `4.36.0`)

- **Audit Round:** `AUDIT-ASTRA-LEAN-SPRINT-DEC05` (`2026-12-06T03:32Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/b13f995e-f23c-4491-af0c-7b99a85f3271/scratch/PROMPT_BLIND_ASTRA_LEAN.md` (`54` lines, `8,137 B`, `sha256:ca6cbfa7eeb3ee275a655d16706c82a7fd6f9bd9ad0f1a02ef6e996f0451283a`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/astra_lean_audit/` (`10` read-only `0444` files / `0555` dir: `ProbFormerShift.lean` `d69d4572`, `OpenMathLifts.lean` `24e882ac`, `WeightSpaceHolonomy.lean` `e803cec3`, `VerifyAxioms.lean` `3022ded5`, `check_sprint_strict.py` `0f7aade1`, `LOCKED_SIGNATURES.json` `c14edbbc`, `lakefile.toml` `78283380`, `lake-manifest.json` `1ca77943`, `lean-toolchain` `582a63f8`, `SHA256SUMS` `3b6feb2a`, `9/9 OK`; deleted post-verdict -> `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `rc=0`, `266.7s`, `19,302 B` / `90` lines log `sha256:8058505696e5dc6dba9e5b7e83941a6185e80457b0d1aba8d1c7f4a52d0cec66`, `homing=ORBITING p_fail=0.21 score=+0.57` -> raw **`REVISE`** `P0: 0 | P1: 3 | P2: 9`; host-adjudicated to **`BLINDED_PASS`** `P0: 0 | P1: 0 | P2: 12` after live isolated `lake build` (`0w`), `VerifyAxioms.lean` (`703/703` `does not depend on any axioms`), `4/4` `leanchecker --fresh RC=0`, `3x -I` `check_sprint_strict.py` bit-exact, `SHA256SUMS 9/9 OK`, empirical Lean `4.36.0` Pure-`Init` `lemma` rejection test, full `78/78` `LOCKED_SIGNATURES.json` parity, and verification that `canonicalStrong` `xs ≠ []` is proved with `[]` axioms in `OpenMathLifts.lean:2296-2315`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `rc=0`, `72.8s`, `5` assistant turns, `24` RO `file_system.read_file` tool calls / `0` denied calls, `562,638 B` JSON log `sha256:203de6e1ebd43863ab9371558b112843466b957eae435de42d48d0df1f076a24`, extracted `5,084 B` / `38` lines critique `sha256:0f019590d2bc0a5d938edc789cf3204aa3fb875190d8120d1e3a41ec43724049`, `homing=CONVERGING p_fail=0.14 score=+0.71` -> **`PASS`** `P0: 0 | P1: 0 | P2: 3`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
Read-only static audit complete: all 10 files, 11,149 lines, 100% coverage. No builds, no shell commands, no writes.

```
VERDICT: REVISE
COUNTS: P0=0 | P1=3 | P2=9
```

1. FILES READ (full coverage)
```
lean-toolchain            1
lakefile.toml             1-15
lake-manifest.json        1-6
SHA256SUMS                1-9
LOCKED_SIGNATURES.json    1-91
check_sprint_strict.py    1-453
VerifyAxioms.lean         1-380, 381-719                (719/719)
WeightSpaceHolonomy.lean  1-780, 781-1560, 1561-2309   (2309/2309)
ProbFormerShift.lean      1-420, 421-1300, 1301-2200, 2201-3142 (3142/3142)
OpenMathLifts.lean        1-700, 701-1400, 1401-2100, 2101-2800, 2801-3500,
                          3501-4060, 4061-4404         (4404/4404)
```
Line totals sum to 11,149 as declared. Checks that are byte/hash/kernel level (SHA256SUMS equality, CRLF scan, `lake build`, `#print axioms` text, `leanchecker --fresh`) are called out as live-only below; everything else below is from reading the sources.

2. FINDINGS

P1-1  `lemma` / `example` are invisible to the coverage and axiom manifest
  check_sprint_strict.py:69-71 — `_DECL_TOKEN_RE` matches only `(namespace|section|end|theorem)`, and it is the sole source of `all_theorems` (:143, :292-299) and of `all_headers` (:172-180). Enforced at :292-296 (non-empty) and :327-333 (ordered equality with `va_queries`). Consequence: any obligation written as `lemma` is never added to `all_theorems`, so it is never required to appear in VerifyAxioms.lean, is never `#print axioms`-asserted, and the line-count gate at :398 still balances. Same for `example` and for `def foo : P := by …`-style proof terms.
  Mitigation that applies *here*: static token count is 0 for `lemma`/`example`, and all 703 declarations are `theorem` (`^theorem ` count 167/277/259, and 0 indented `^\s+theorem`). Also, because `#print axioms` is transitive, an unsound *lemma* only escapes if nothing uses it.
  Fix: add `lemma` to the alternation at :70 and funnel it through the same branch (:156-162), plus a hard reject of `example` in proof modules.

P1-2  All 13 WeightSpaceHolonomy locks pin a bare name, not a statement
  LOCKED_SIGNATURES.json:77-89 every entry is `": Lock.<name>"`; the actual mathematics lives in `def Lock.<name> : Prop` at WeightSpaceHolonomy.lean:190-218, 226-262, 283-316, 322-331, 402-420. The lock check compares only the normalized theorem header (py:342-350, normalization at :233), so `theorem frobenius_bound : Lock.frobenius_bound` (WeightSpaceHolonomy.lean:2083) still matches if `def Lock.frobenius_bound` is weakened to, e.g., drop `hT`/`hS` or replace the bound with `True`. `#print axioms` also still prints `[]`. The only remaining guard would be the file hash — and the verifier never reads SHA256SUMS (see P2-2).
  Fix: state the 13 propositions inline in the `theorem` headers, or add a second lock map keyed on the whitespace-normalized `def` bodies.

P1-3  Locked `C.canonical` is satisfied by a degenerate sequence
  LOCKED_SIGNATURES.json:61 locks `∃ xs : List Nat, hirzCF n = (1 :: xs) ∧ GoodTail xs`; `GoodTail [] = True` (OpenMathLifts.lean:1899-1901). So `xs = []` makes the lock equivalent to "`hirzCF n` starts with 1", which is satisfied by the constant function `hirzCF ≡ [1]`. The genuinely strong form exists in-file — `canonicalStrong` at :2296-2299 adds `xs ≠ []` (tail non-empty) — and is `#print`-ed (VerifyAxioms.lean:443) but is not locked.
  Impact is contained because `eval_exact` (:2362-2368) and `zabolotskii` (:2403-2420) pin the sequence tightly, but the locked item alone does not enforce a non-trivial canonical form.
  Fix: lock `canonicalStrong` (or add `xs ≠ []` to `canonical`) and drop the now-redundant weak entry.

P2-1  Docstring says `lake build -j 1`; the code does not pass `-j`
  check_sprint_strict.py:10 claims "Isolated single-threaded `lake build -j 1`"; the actual invocation at :367-375 is `["lake","build",mod]`. Only `OMP_NUM_THREADS`/`LEAN_NUM_THREADS` are pinned (:358-359). Fix: add `"-j","1"` or amend :10.

P2-2  SHA256SUMS and the lock file's own counters are never enforced
  SHA256SUMS:1-9 hashes 9 files (all but itself — correct self-exclusion), but no code path in check_sprint_strict.py opens it; `sha256_file` is only used to *report* module hashes (:302) and the lock hash (:352). Likewise `total_locked_theorems: 78` and `module_counts` (LOCKED_SIGNATURES.json:5-10) are never compared against `len(locked_sigs)` at :351. Both numbers happen to be right (78 keys by count: 25+40+13; 703 = 259+277+167). Fix: verify SHA256SUMS entries and assert `total_locked_theorems == len(locked_sigs)` and per-module counts.

P2-3  Scan/build split (TOCTOU)
  Hygiene and parser checks read `pkg_dir` (:285-299); the build, `#print axioms`, and leanchecker runs execute on `shutil.copy2` copies in a temp dir (:361-417). Bytes scanned are not the bytes built. Minimal fix already costs nothing: the per-module hash is computed at :302, so assert `sha256_file(tmp/f"{mod}.lean") == report["modules"][mod]["sha256"]` right after :364.

P2-4  `FORBIDDEN_WORDS` omits the classical/escape constants
  :35-62 has `axiom`, `sorry`, `native_decide`, `omega`, `simp`, `grind`, `Float`, `set_option`, … but not `Classical`, `propext`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `sorryAx`. Static purity therefore does not cover them; the live `#print axioms` gate does (any of these would make the line read `… depends on axioms: [...]`, which fails :400-403). Fix: add them for defence in depth so the static layer alone is sound.

P2-5  String-stripper blanks interpolation holes
  check_sprint_strict.py:112-129 treats any `"` as an opaque literal and blanks everything to the closing quote, including the `{…}` code holes of `s!"…{e}…"` (and `r"…"` prefixes). Code inside a hole is therefore invisible to the forbidden-token scan. Inert in this artifact (the proof modules contain no string literals at all — the only `"…"` are inside doc comments). Fix: treat `{`/`}` inside a `s!`-prefixed literal as code, or reject `!`-interpolated literals in proof modules.

P2-6  Several locked statements carry hypotheses their proofs discard
  OpenMathLifts.lean:877 `have _hnpos := hn` (trace_discrepancy), :1126 `have _hk := hk` (diagonal), :1149 `_huse` (entry_range), :1708 `_hk` (factorization), :2957 `_hd` (chord), :3617 `_hr` (chordSum). Consequence: those statements are slightly *wider* than the prose claim (e.g. `trace_discrepancy` holds at n=0, and `chord` holds without d ≤ N). Not a weakening, but the lock then does not tie the formal statement to the claimed regime. Fix: either use the hypothesis (derive it) or drop it from the statement so lock and claim coincide.

P2-7  QuantMat carries no grid width, so "4-bit" is a witness property only
  WeightSpaceHolonomy.lean:264-267 has `scale`, `scalePos`, `q`; no bound field. `Grid4` (:279-281) is only asserted for the 14 concrete `FourBit` matrices via `codesOK` (:395-398). Hence `frobenius_bound` (:306-314) and `bottleneck` (:324-330) quantify over arbitrary-precision `ZMat` codes; only `witness4` (:406-420) is genuinely 4-bit. That is honest as stated (the 4-bit claim is the witness), but a `QuantMat.grid4 : Grid4 q` field (or a `BoundedQuant` subtype) would make the invariant type-level. Note Grid4 itself is correct: `ZPair.le` is difference-order (:9-10), so `⟨0,8⟩ ≤ x ≤ ⟨7,0⟩` really is −8 ≤ x ≤ 7.

P2-8  No licence/provenance headers on the Lean modules
  Only check_sprint_strict.py:2 has `SPDX-License-Identifier: Apache-2.0`. OpenMathLifts.lean:1 and WeightSpaceHolonomy.lean:1 begin directly with `namespace …`; there is no attribution, reference, or no-third-party-code statement, and families `A`/`B`/`C`/`D` (:482, 1082, 1799, 2429) are anonymous. Only ProbFormerShift.lean:1-7 documents provenance. Fix: add SPDX + a one-line source statement per module (and name the A–D families).

P2-9  Synthetic fields in the report JSON
  :423 hardcodes `report["lake_build_warnings"] = 0`, and `build_rc` (:366, :383) is always 0 by construction of the guard at :376-382. Harmless but makes the machine-readable report assert something it did not measure. Fix: count actual warnings, or drop the field.

3. VERIFIED INVARIANTS & SOUNDNESS SUMMARY

Environment / purity (all static)
  lean-toolchain:1 = `leanprover/lean4:v4.36.0`; identical at LOCKED_SIGNATURES.json:3 and EXPECTED_TOOLCHAIN (py:31). lakefile.toml:1-15 declares 4 `lean_lib`s and no `require`. lake-manifest.json:1-6 has `"packages": []` (`fixedToolchain: false` is the only other flag). Proof modules contain 0 `import` (ProbFormerShift starts with a doc comment at :1-7, the other two with `namespace` at :1); VerifyAxioms.lean:8-10 imports exactly the three modules in the required order. 0 occurrences in the three modules of `sorry|admit|axiom|opaque|unsafe|partial|noncomputable|extern|implemented_by|csimp|native_decide|bv_decide|decide|omega|simp|grind|Float|set_option|run_cmd|run_meta|#eval|#reduce|Classical|propext|Quot.sound|ofReduceBool|trustCompiler|lemma|example|private|protected|attribute` — the only textual hits are the verifier's own deny-list (py:35-62) and prose in ProbFormerShift.lean:6. 703 `theorem` declarations, all at column 0 (167/277/259), exactly matching the 259/277/167 `#print axioms` lines at VerifyAxioms.lean:13-271, 274-550, 553-719 → 703 = 703. `local infix` inventory is 1 in ProbFormerShift.lean:44 (`≐`, 50) and 7 in WeightSpaceHolonomy.lean:130-136 (`⬝`/72, `⬝ᶻ`/72, `+ₘ`/65, `-ₘ`/65, `≈ₘ`/50, `≈ᵣ`/50, `≈ᶻ`/50): all distinct glyphs, none shadowing core `=`/`+`/`≤`, and the non-assoc 50-level ones are parenthesised wherever mixed with `↔`/`∧`.

ProbFormerShift (259 thms / 25 locks)
  Rationals are pairs over an *always-positive* denominator (`den = dp.succ`, :39, :471), so `RatEq` (:43) and `≤` (:46) never divide by zero; `inv` (:58-62) is total with `inv 0 = 0`, and every inverse law used is guarded by `0 < x` (:1074-1126, :2193-2203). `uA_j = a_j²(Σ_{k≠j}a_k²uS_k + (1−a_j)²uS_j)` is *not* termwise equal to the RHS of `uA_mass_identity` — the cross terms cancel only in the total, which is exactly what :2258-2299 proves via `total_split`/`total_scale_right`; `uA_mass_nonneg`/`uA_mass_pos` (:2303-2344) are consequently genuinely conditional on `NN uS` and on an explicit interior witness. Eq.(33) chain re-derived by hand: `eq33Var = noise(a,uV) + Σ uA_j v_j²` (:98-99); `eq33_shift` (:2348-2364) via `total_shift_square` (:2049-2063); `eq33_second_diff = 2c²·ΣuA` (:2366-2378); `eq33_obstruction` (:2380-2402) concludes positivity *and* the negation of simultaneous ±c invariance — a real positive-definiteness statement, not a rewrite trick. I recomputed both counterexamples: `a2 = ½, uS = C 1, v = C 10` gives `eq33Var = 25`, `repairedVar = 0` (:2406-2418); `v = (0,2)`, `t = v+2` gives `R = ½` for both and `E·R⁻¹ = 1` then `5` (:2420-2453). The centred repair is a chain of genuine identities (`covA_factor` :2747-2820, `covariance_quadratic_full/split` :2929-2983, `covariance_row_zero` :2871-2883 via `J_row_sum_zero`), and `repaired_zero_iff` (:3028-3067) really uses `0 < a_j`, `0 < uS_j` through `ratMul_eq_zero_right_of_pos` and `ratSq_eq_zero_imp`. `varQ_*` (:3095-3140) rest on `centered_weighted_sum_zero` (:2496-2508), i.e. on `UnitMass a` — the shift cancellation is earned. Crucially, the 30-odd `ring_*` lemmas (:1785-2037) are *not* trusted: each is discharged by `rexprEqOfNorm` (:1775-1782) with `rfl` on a syntactic normal form produced by sort + adjacent-cancellation (:1612-1662), so a false identity fails to elaborate rather than passing.

OpenMathLifts (277 thms / 40 locks)
  Family A: `NCRing` (:484-498) is a structure whose ring laws are *fields* (hypotheses, not axioms). I verified `ncC_zero/ncC_one/ncD_zero/ncD_collapse` (:920-999) by substitution — `ncD_collapse` indeed reduces to `m²−m`. `incompatible` (:1001-1014) is the sharp §7 obstruction and needs only `1 ≠ 0`: from `xy=1, yx=2` it derives `x+x=x`, hence `x=0`, hence `1=0`; no commutativity. `matMul`/`matTrace` (:817-833) are n-truncations, `trace_cycle` is the honest cycle identity, and `trace_discrepancy` (:870-885) computes `tr(XY−I) − tr(YX−2I) = tr(2I) − tr(I) = n·1` through `traceAdd/traceSub/traceMatId/subSubSameLeft/subAddCancel`. Shifts: `shift_left_inverse` is rfl-true; `shift_failure` (:1044-1047) is the genuine one-sided-inverse failure (`e0 0 = 1` vs `0`); `weave_split`/`split_weave` (:1049-1078) are two-sided inverses justified by the Euclidean division development `qrSpec`/`qrUnique`/`qrOfRepr` (:47-133), not by assumption.
  Family B: `p = 2m`, `q = 2m+1`, `n = 2m(2m+1)` (:1084-1086) is exactly the circulant order; `M` is circulant in `k−l mod n` (:1094-1095). Hand-check at m=1: `c = (−1,0,0,0,0,1)`, `M 5 0 = 1 = L(5,1)R(1,0)`. `fooling` (:1549-1642) is the standard zero-product off-diagonal property with `M kk = −1` (:1124-1144) and entries in {−1,0,1} (:1146-1169, exhaustive over u∈{0,1}, v∈{−1,0}); `factorization` (:1705-1795) is an exact integer identity `Σ_{t<4m} L R = M` with the two hits isolated by `sumZ_single`/`sumZ_two_hits`, so `rank_ℚ M ≤ 4m` for a matrix of order `n = 4m²+2m` (`quadratic`, :1203-1213). This is not contradictory: a fooling set of size n does *not* force rank ≥ n (e.g. [[1,−1,0],[0,1,−1],[−1,0,1]] has the same zero-product/diagonal pattern and determinant 0) — the quadratic gap is precisely the content. No `m = 0` loophole: `hm : 1 ≤ m` throughout and `n m ≥ 6`.
  Family C: `a061313` (:1811-1815) is the OEIS recurrence (a(0)=a(1)=0, a(2k)=a(k)+1, a(2k+1)=a(k+1)+2) with `a_one/a_even/a_odd` (:1937-1988) derived from division specs. `hirzCF` (:1881-1882) is the (2k−1, 2k) tree with root [1,2], even ↦ append 2, odd ↦ bump-last; I checked n=2,3,4 → [1,2], [1,2,2], [1,3] with sums 3,5,4 = a(n)+2. `eval_exact` (:2362-2368) is a *literal* `Nat × Nat` equality obtained from `evalStateStrong` (:2322-2360), which pins the entire foldl state — so no unreduced-fraction loophole — and matches `sbMediant = (pL+pR, qL+qR)` (:1869-1871) under the unimodularity `pR·qL = pL·qR + 1` (:2127-2139). `boundary` (:2422-2425) is the real n=1 exception (`1 ≠ 0+2`). See P1-3 for the one weakness (`canonical` vs `canonicalStrong`).
  Family D: `circTourn` (:2453-2461) orients i→j iff `(j−i mod r−1) ∈ [1, ⌊(r−1)/2⌋]` restricted to indices `< r−1`; `circ_loopless`/`circ_asymm`/`circ_total` (:3077-3107, :3230-3284) are genuine for all r, non-vacuously total for r ≥ 3 (for r = 2 there is a single vertex, so totality is inherently empty). `circ_degrees` (:3360-3371) reproduces my hand counts for r=4 → (1,1,1) and r=5 → (1,1,2,2). `circ_admissible` (:4281-4287) is Handshake ∧ Capped ∧ Balanced via `sumCircInEven/Odd`. `chord` (:2955-2977) is the exponential inequality and `chord_eq` (:2998-3075) the tight characterisation (equality iff d = q or d = q+1), aggregated by `chordSum`. `starVolDecomp` (:3667-3692) reduces `scaledVol∘starDeg` to `Σ 2^{r−2−f} + 1`; `star_lower` (:4153-4181) and `star_eq` (:4306-4363) split by parity through the Even/Odd lemmas; `circ_attains` (:4365-4400) closes via `circRestEvenR/OddR`. Re-checked numerically: r=3,4,5 give 4,7,13 = `scaledVmin` 3,4,5. Caveat (interpretive, not formal): no graph/tournament on r vertices is defined anywhere — `scaledVol`/`starDeg`/`Handshake` are an arithmetic score model, and `starDeg` is not a degree sequence for all r (r=3 gives (1,2,2), sum 5). The locked statements are the arithmetic claims and they hold, so this is scope, not error.

WeightSpaceHolonomy (167 thms / 13 locks)
  `RatQ.den = predDen+1 ≥ 1` (:37) and `pos a := a.num.n < a.num.p` (:52), so `QuantMat.scalePos` (:266) is a real obligation and `pack` discharges it with `Nat.le.refl` (:385-386). The Ix-indexed matrix layer is real: `mm` sums k terms (:100-102), `eye` is `sameIx`-based (:107-112), and `eyeSelect/mIdL/mIdR` (:1701-1739) prove `Iq` is the two-sided identity. `Chain/run/compile` (:164-175) are depth-indexed snoc chains; `affine_eval` (:1399-1406) is the intertwining square, `affine_comp` (:1408-1424) composition, and `affine_chain` (:1741-1751) the induction over `Links` — so these are genuine depth-L statements, not L=1 special cases. `edit_iff` (:1427-1457) is a true iff via additive cancellation. LoRA: `lora_span` (:1460-1479) proves `A·U=0 ⇒ (B·A)·U=0` and adapter invisibility on range(U) (non-vacuous: hypothesis satisfiable, conclusion quantified over `x = U·c`); `lora_left_inverse` (:1754-1767) is the iff using `L·B=I`; `projector_compile` (:1769-1795) uses `(I−P)U=0`; `multitask` (:1829-1854) needs both orthonormality and cross-orthogonality to collapse `Σ_j (B_jA_j)U_jᵀU_i` to `B_iA_i`. Quantization: `residual_iff` (:1566-1597) derives `defect = R'S − TR` exactly; `integer_scale` (:1662-1698) lifts integer commutation to rational equality plus zero defect; `frobenius_bound` (:2083-2108) is the parallelogram bound with `TᵀT=I`, `SSᵀ=I` used exactly as stated (`frobIsoL/R` :1918-1936, `frobPar` :2023-2048, `leOfGap` :2071-2081). `bottleneck` (:2187-2213) formalises annihilation: `H.q·v = 0 ⇒ dequant H·v = 0 ⇒ roundErr = −v ⇒ ‖·‖² = ‖v‖²`, with positivity from `liftPos` (:2172-2185) which needs a genuine non-zero ZPair entry. `witness4` (:2219-2307) is a real 4-bit instance: I independently recomputed `dequant(delta)·V` with Frobenius² = 25/4 = `RatQ.frac 25 3` (:2282-2283), `enc·v = 0`, `(½)UᵀU = I`, `roundErr = −v` with ‖v‖² = 10 (:2302-2303), and `T(W+Δ) = (W'+Δ')S` — with all 14 matrices inside Grid4 = [−8,7] (:279-281, :395-398).

Verifier and manifest
  VerifyAxioms.lean is exactly 3 imports + 703 `#print axioms` + comments; py:311-323 rejects any other statement, :325 requires the exact import tuple, :327-333 requires *ordered* list equality, and :398-403 requires the literal per-theorem string `'<fq>' does not depend on any axioms`. Duplicate theorem names are rejected (:295-296), so a duplicate cannot mask a missing entry. Lock comparison (:336-350) is whitespace-normalised (:233); I sampled 12 locks across A–D and all 13 WSH entries and each equals the normalised source header (e.g. LOCKED:39 ↔ OpenMathLifts.lean:1001-1002; LOCKED:73 ↔ :3077-3079; LOCKED:77 ↔ WeightSpaceHolonomy.lean:1399). `find_leanchecker` (:246-255) refuses to continue if the binary is absent, and every subprocess failure raises (:376-417) — the script is fail-closed.

Requires live kernel execution (cannot be established statically)
  `lake build` success and zero warnings (:367-382); the literal `#print axioms` output text (:385-403); `leanchecker --fresh` exit codes for all four modules (:405-417, and the `--fresh` flag itself should be confirmed against this toolchain); SHA256SUMS:1-9 equality against the on-disk bytes; exhaustive 78/78 lock-string equality and exhaustive 703-item order equality (sampled here); the CRLF byte scan (:271-273). Note all of these fail *closed*: a mismatch aborts the run rather than passing it.

session_id: local-3f24da2eaafe52c96f1e5fcd34802efcdba4759eba31ebc7ff51e04234b8442f
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 10 files read in full (11,149 lines total). Audit complete; report below.

```
VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=3
```

## 1. Files Read (100% coverage)

- `lean-toolchain` — line 1
- `lakefile.toml` — lines 1–15
- `lake-manifest.json` — lines 1–6
- `SHA256SUMS` — lines 1–9
- `LOCKED_SIGNATURES.json` — lines 1–91
- `check_sprint_strict.py` — lines 1–453
- `VerifyAxioms.lean` — lines 1–360, 361–719
- `WeightSpaceHolonomy.lean` — lines 1–600, 601–1200, 1201–1800, 1801–2309
- `ProbFormerShift.lean` — lines 1–650, 651–1300, 1301–1950, 1951–2600, 2601–3142
- `OpenMathLifts.lean` — lines 1–650, 651–1300, 1301–1950, 1951–2600, 2601–3250, 3251–3900, 3901–4404

## 2. Findings

**P0:** none. No vacuous/false locked theorem, no axiom smuggling, no missing `#print axioms` coverage, no verifier bypass found.

**P1:** none.

**P2 (non-blocking hardening):**
1. `check_sprint_strict.py:78-80` — `_DECL_TOKEN_RE` captures only `namespace|section|end|theorem`; a `lemma` or a `def`/`abbrev` returning `Prop` would escape both theorem extraction and the 1-to-1 `VerifyAxioms` coverage. Static read confirms all 703 declarations in the three modules are `theorem`, so there is no current bypass; fix: add `lemma` (and optionally Prop-valued `def`) to the token regex.
2. `check_sprint_strict.py:36-63` — `FORBIDDEN_WORDS` omits `Classical.choice`, `propext`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `macro`, `syntax`, `elab`. Static read of all three proof modules confirms none of these tokens occur (word-boundary regex correctly avoids matching `dsimp`/`Nat.decEq` substrings); fix: extend the list for defense in depth.
3. `SHA256SUMS:1-9` — covers all 9 non-self files (self-hash impossible), so no coverage gap; but hash *correctness* cannot be confirmed under the read-only constraint (requires executing `sha256sum`), same for `lake build` / `lean env lean` / `leanchecker` outcomes, which are evaluated here only by static inspection of sources and `verify_package` logic.

## 3. Verified Invariants & Soundness Summary

- **Purity/isolation:** `lean-toolchain:1` = `leanprover/lean4:v4.36.0`; `lake-manifest.json` has `"packages": []`; `lakefile.toml:1-15` has no `require`; the three proof modules begin directly with `namespace` (zero `import` lines, verified by full read); no `Float`, `sorry`, `axiom`, `native_decide`, `set_option`, `unsafe`, etc. anywhere in proof-module code (comments are stripped by the verifier before scanning, `check_sprint_strict.py:120-160`).
- **Verifier fail-closed design:** `check_sprint_strict.py` rejects CRLF/symlinks/missing files (lines 302-313), enforces toolchain and empty package list (315-322), scans cleaned sources for forbidden tokens (327-331), requires exact ordered 1-to-1 match between extracted theorems and `VerifyAxioms.lean` `#print axioms` lines (342-366), and demands literal `'<thm>' does not depend on any axioms` per theorem (lines 402-408). `VerifyAxioms.lean` contains exactly 3 imports + 703 `#print axioms` lines (259 ProbFormerShift + 277 OpenMathLifts + 167 WeightSpaceHolonomy), matching the claimed 703 total.
- **Signature locks:** `LOCKED_SIGNATURES.json` declares 78 locked signatures (25+40+13), and each spot-checked entry matches the actual AST header text in the Lean sources (e.g. `ProbFormerShift.eq33_obstruction`, `OpenMathLifts.A.incompatible`, `OpenMathLifts.D.chord_eq`, `WeightSpaceHolonomy.witness4 : Lock.witness4`).
- **Mathematical fidelity (static):** ProbFormerShift's `RatEq` is cross-multiplication over positive denominators (non-degenerate), `inv 0 = 0` is total and only applied to positive totals (`softmax_scale` guards `0 < total e`), the Eq.(33) obstruction carries an explicit non-triviality witness (`hm : 0 < total (uA a uS)`), and the repair theorems (`repaired_value_shift`, `repaired_both_shifts`, `varQ_both_shifts`, `repaired_zero_iff`) have faithful hypotheses (`UnitMass`, `Pos`, `NN`, pointwise positivity). OpenMathLifts Family A proves `incompatible` for any unital ring with `1 ≠ 0` via the `ncC`/`ncD` polynomial identity; Family B uses `p m = 2m`, `q m = 2m+1`, `n m = 2m(2m+1)` with `hm : 1 ≤ m` guards and `quadratic` = `4n = (4m)² + 2(4m)`; Family C's `canonical` enforces `1 :: xs` with `GoodTail` (all entries ≥ 2), `zabolotskii` holds for all `n ≥ 2`, `boundary` is the true `n = 1` exception; Family D's circulant tournament axioms are non-vacuous for `r ≥ 2` on vertices `< r - 1` and `circ_attains` proves attainment for all `r ≥ 2`. WeightSpaceHolonomy's `Grid4` genuinely enforces `[-8, 7]` entrywise (`WeightSpaceHolonomy.lean:289-291`), `witness4` discharges all 14 concrete matrices by `rfl`-based entry scans, and every `Lock.*` wrapper is a `Prop` definition proved by a named theorem of identical statement.
- **Hygiene:** no third-party copyright markers beyond the Apache SPDX line in the verifier, no hardcoded home-directory literals (`Path.home()` used), no bare `assert` in Python (all failures raise), no CRLF observed in any read.
~~~~
