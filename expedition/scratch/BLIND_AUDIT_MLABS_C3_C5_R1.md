I have now read every line of all 26 files (study: 14 files incl. `oracle.py` 1423 L, `test_oracle.py` 313 L, three Lean modules 713/694/931 L, `VerifyAxioms.lean` 203 L; `holoemit_lean`: 11 files incl. `Proofs.lean` 1298 L). Audit complete.

---

# Independent Blinded External Audit — Round 1
## `mlabs_c3_c5_exact_bridge` + `holoemit` PTX-bridge dossier

**VERDICT: REVISE**
**P0: 0 | P1: 2 | P2: 16**

**Scope & method note (honesty constraint).** Strictly read-only; no shell, no Lean, no Python execution was performed. Every line of the 26-file bundle was inspected via `<=500`-line parallel slices. Consequently: theorem *statements/proof terms*, definition faithfulness, oracle *logic*, and cross-document parity were verified directly; **execution claims** (`lake build RC=0`, the literal `190/190 []` axiom transcript, `leanchecker --fresh RC=0`, `100/100` mutation kill, `3x` bit-identical replay hashes, and SHA-256 *recomputation*) are **not re-executed here** — they were checked only for internal consistency and plausibility. No `#print axioms` output transcript is stored anywhere in the snapshot.

**What is solid (verified, not rubber-stamped).**
- `lean-toolchain:1` = `leanprover/lean4:v4.36.0`; `lake-manifest.json:3` `"packages": []`; `lakefile.toml` has no deps. Same for `holoemit_lean`.
- **Theorem census is exact**: 206 declarations = **190 public + 16 private** (11 in C5, 5 in C3). `VerifyAxioms.lean` contains **exactly 190** `#print axioms` lines (9–126, 129–165, 168–202), set-equal to the public declarations. No public theorem omitted, no private theorem used to hide a gap (all 16 are consumed helpers).
- **0-axiom claim is credible on proof-term grounds**: `study/lean` contains **zero** `sorry/admit/axiom/unsafe/opaque/native_decide/set_option/simp/omega/decide/grind/funext/Classical/Float`. Only `rw` (with *equalities*, never `Iff`), `rcases`, `cases`, `match`, `induction`, `unfold`, `change`, `refine`, `exact`. All `↔` lemmas are consumed via `.mp/.mpr`, so no `propext` is introduced. This supports `0 propext / 0 Quot.sound`, not merely `0 Classical.choice`.
- **`oracle.py` is genuinely float-free**: no float literal, no `round(`, no `isinstance`, no bare `assert`, no numeric `/`. Only `math.gcd`/`math.isqrt`; division is `Fraction(b.denominator, b.numerator)`, `//` on exact multiples, or `>>1`. `require_strict_int` uses `type(val) is int` (correctly rejects `bool`).
- **Schur sweep counts independently recomputed by hand**: 80 triples → **31 PSD / 34 indefinite / 15 range-inclusion failures** — matches payload exactly.
- **Krein `BRIDGE_12` constants independently re-derived**: with `U` = cyclic shift, `L` = `diag(3/5,6/5,3/5)`, `G` = `diag(3,1,1)`, `25·(G − AᵀGA)` = `diag(66,−83,16)` for `UL` and `diag(66,−2,−11)` for `LU`; scalar `G=I₃` gives `diag(16,−11,16)` / `diag(16,16,−11)`. These **exactly match** the hardcoded Lean `Diag3Z` constants (`C3ObstructionGame.lean:625-628`). The `1 ≠ 2` split is real.
- `3^53 − 2^84 = 40432553845953101497907` re-derived by hand ✓; `k_h=66` sharp (`10·0.9^66 = 0.009550 ≤ 0.01`, `k_h=65 → 0.010611 > 0.01`) ✓; `(512/511)^8 > 1.01576`, `^64 > 1.1332`, `^512 > 2.7` all verified numerically ✓.
- All 7 `holoemit` line anchors in §2 are **exact**: `Proofs.lean:698`, `IR.lean:70`, `EmitPTX.lean:16`, `:34`, `:82`, `:118`; 12 opcodes, 14 `PTXInsn` constructors, `%r0..%r30` + `%r31` + `%p0`, 24 `#print axioms` names all exist.
- `SHA256SUMS` (13 entries) ↔ `STAGE1_VERDICT.lean_static.file_shas` (5) ↔ parity report §5 (13) are **mutually consistent**; `STAGE1_REPORT.md` matches `render_stage1_report` field-for-field.

---

## Enumerated Findings

### [P1-1] Rigged BF16 carry recurrence makes two headline C5 theorems vacuous; `subUnityRneCarry` is not RNE
**`study/lean/MLabsC3C5Bridge/C5MantissaCliffs.lean:319-320, 322-326, 328-333, 335-340`**

Mechanism (exact):
```lean
def subUnityRneCarry (f num : Nat) : Nat :=
  Bool.casesOn (Nat.ble (2 ^ (f + 2) - 1) num) num (2 ^ (f + 2))
```
`Bool.casesOn b falseVal trueVal` (confirmed by `blockFlipAt`, line 571), so this is `if 2^(f+2)-1 ≤ num then 2^(f+2) else num` — a **threshold/saturating map, not round-to-nearest-even**. Concrete domain-valid counterexample: `f=7, num=509`. `509/512` is the exact midpoint between `508/512` (mantissa 254, even) and `510/512` (255, odd); IEEE RNE must return **508**, the definition returns **509**. Likewise `num=507` must round to 508, returns 507. The docstring (lines 313-318) calls it an "Exact sub-unity RNE step".

```lean
def bf16CarryIter : Nat → Nat
  | 0 => 512
  | t + 1 => Bool.casesOn (Nat.beq (bf16CarryIter t) 512) (bf16CarryIter t) (subUnityRneCarry 7 511)
```
`subUnityRneCarry 7 511 = 512` (since `ble 511 511 = true`), so the step is `if iter t = 512 then 512 else iter t` — i.e. **the identity**, and with base 512 the function is definitionally the constant 512. The recurrence never forms `h_t · 511/512`; the numerator 511 is hardcoded and the state 512 is special-cased.

Impact: `carry_scan_freeze_universal` (328) is proved by `unfold subUnityRneCarry; rw [hb]` where `hb : ble (2^(f+2)-1) (2^(f+2)-1) = true` — a tautology at the definition's own threshold. `bf16_carry_511_512_freezes_forever` (335) is a tautology of a rigged recurrence. Yet `README.md:11`, `STAGE1_REPORT.md:16` and `MLABS_C3_C5_PARITY_REPORT.md` §4 present "`1/1` forever" as a machine-checked BF16 carry-scan freeze. **The independent `>170%` error theorem (line 370) is genuinely sound**, so the quantitative claim survives; only the *freeze dynamics* are unformalized.

Fix: implement `subUnityRneCarry` as real RNE on the `2^(f+1)` sub-unity grid (reuse the mod-4 / tie-to-even case analysis already proven in `RneStep2`/`rneStep2_unique`, rescaled by `2^(f+2)`); define `bf16CarryIter (t+1) = subUnityRne 7 (bf16CarryIter t * 511)` against an explicit `h·g` rounding spec; derive the freeze from the tie-to-even lemma, not from a hardcoded branch. Add a negative test asserting `subUnityRneCarry 7 509 = 508`.

---

### [P1-2] Advertised "rational `Q` ring & order foundation" does not exist; `GZ` ring is likewise unproved
**`study/lean/MLabsC3C5Bridge/ZeroAxiomRing.lean:681-710`; claims at `study/README.md:31` and `MLABS_C3_C5_PARITY_REPORT.md` §4 bullet 1**

`README.md:31` describes `ZeroAxiomRing.lean` as a "Strictly `0`-axiom constructive `Nat`, Grothendieck `Z`, Gaussian `GZ`, and rational `Q` core"; the parity report §4 escalates this to "Constructive `0`-axiom `Nat`, Grothendieck `Z`, Gaussian `GZ`, and **rational `Q` ring & order foundation**".

Observed: `Q` (703-706) is a structure with `num/den/den_pos`; `qEq/qLe/qLt` (708-710) are three cross-multiplication `def`s. There is **no `qAdd`, `qMul`, `qNeg`, `qSub`, no `qEq_refl/symm/trans`, no `qLe_trans`, no `qMul_congr` — zero `Q` theorems of any kind**, and `VerifyAxioms.lean` prints none. `GZ` has `gzAdd/gzNeg/gzSub/gzConj/gzMul` (689-694) but only the three equivalence lemmas `gzEq_refl/symm/trans` (697-699); no Gaussian ring law is proved. All 190 theorems are over `Nat`/`Z` (plus `GZ` *equality* for Krein). The entire exact-$\mathbb{Q}$ arithmetic content lives only in Python `Fraction`.

Impact: the study's "Exact-$\mathbb{Q}$ Lean bridge" branding and the parity report's four-pillar foundation claim materially overstate what is machine-checked. A reader is led to believe rational arithmetic and Gaussian-integer ring laws are kernel-verified; they are not.

Fix: either (a) prove the `Q`/`GZ` ring & order laws and add them to `VerifyAxioms.lean` (raising the count above 190), or (b) downgrade `README.md:31` and parity §4 to "`Nat` + Grothendieck `Z` foundation; `GZ`/`Q` carriers defined for the Krein layer, rational arithmetic verified in the exact-$\mathbb{Q}$ Python oracle". Option (b) is the honest minimal repair.

---

### [P2-1] Oracle-only results attributed to the Lean proof bundle; Lean counterparts are numeric trivia
**`study/README.md:9-16, 20-22`; `MLABS_C3_C5_PARITY_REPORT.md` §4; `C5MantissaCliffs.lean:645-649, 688-692`; `C3ObstructionGame.lean:452-456, 458-461, 909-930`**

`README.md` lists under the **`C5MantissaCliffs.lean`** heading: "`[16,11,4]` Extended Hamming SECDED (`2048/2048` clean, `16/16` SEC, `120/120` DED)". Grep for `secded|SECDED|syndrome|Hamming` across `study/lean` returns **0 matches** — those counts are produced solely by `oracle.py:496-515`. Likewise `U_64 U_64^T = I_64` (`STAGE1_REPORT.md:20`) is `oracle.py:434-457`; the Lean `u64_dyadic_scale_exact` (645) is literally `4*16=64 ∧ 2*2=4 ∧ 4*4=16 ∧ 8*8=64 ∧ 2^6=64 := ⟨rfl,rfl,rfl,rfl,rfl⟩`. `bw16_d16_index2_parity_cliff` (688) is `(∀ m, 2 ≠ 4*m) ∧ (∃ m, 4 = 4*m)` — no `D_16`, no `RM(1,4)`, no `Q_16`, no lattice. The `k_h = 66` **sharp** threshold (`README.md:22`) is oracle-only (`oracle.py:889`); Lean proves only `k_h = 70` (699). `farkas_wall_breaker_3_53_gt_2_84` (458) proves a numeric identity, not a Farkas ray; `b^T y = -32/113` is oracle-only. `holoemit_ir_arithmetic_gap_obstruction` (926) is `cases op <;> rfl` over a classifier hardcoded to `false` for all 12 constructors, and `HoloEmitOp` (909-912) is an *unlinked copy* of `holoemit`'s opcode list.

Impact: "formally verified C3+C5 exact bridge" is broader than the kernel-checked content. The opcode copy does match `holoemit/IR.lean:70-83` exactly (verified), but nothing ties them.
Fix: split README/§4 bullets into "Lean-proved" vs "exact-$\mathbb{Q}$ oracle-verified"; add a Lean theorem linking `HoloEmitOp` to the real IR (or state the mirror is manual); rename the trivia theorems to reflect their arithmetic content.

### [P2-2] Vacuous verdict fields and a tautological kill-gate conjunct
**`study/oracle.py:929, 855, 956, 942, 1250`**

`g5_07_diag32_refuted = (0 != 1) and (1 != 2)` (929) is a **pure tautology**, emitted as `"g5_07_n2_refuted": true` (956) and rendered as a verified G5-07 refutation. `s2_det = 9 * 9 - (2 * 2 + 1 * 1)` (855) is hardcoded arithmetic with no Hermitian matrix, no `Z[i]`, no 3×3 block — yet `KG2` gates on `c3["hermitian_3x3_schur_det"] == 76` (1250), a conjunct that **can never fail**. `check_g5_10_valuation_bound` is exercised only negatively (R5_12); there is no positive G5-10 valuation verification.
Fix: compute both from actual domain objects (a 3×3 Hermitian `Z[i]` block; the G5-07 `n=2` diagonal valuation), or delete the fields and the tautological gate conjunct.

### [P2-3] INT8 peaks `78` / `156` are asserted, never derived
**`study/oracle.py:493-494, 548-550`; `C5MantissaCliffs.lean:449-459`**

`check_int8_mxu_fit(78)` and `(28)` are gate *inputs*; the returned `"int8_block_h2_peak": 78`, `"int8_wht8_peak": 156`, `"int8_block_h4_vnni_peak": 28` are literals. No Block-H2 / WHT_8 matrix is constructed anywhere in the bundle. Only `28` has a derivation (`blockH4_vnni_exact_bound`, universal over `a_i ≤ 7`). `156` appears solely as the R5_03 overflow input.
Fix: build the Block-H2 and `WHT_8` operators over the stated input alphabet and compute the peaks, or cite the external source anchor and label them as imported constants.

### [P2-4] `RneBinadeSpec` is single-binade only, and the evaluator↔spec bridge is unproven
**`C5MantissaCliffs.lean:150-164` (`RneStep2`, `RneBinadeSpec`), `160-164` (`rneBinadeEval`), `288, 307-308`**

`RneBinadeSpec` fixes `ULP = 2` for **all** `v > 2^p`. Real IEEE-754 ULP grows per binade. Counterexample: `p=8, v=1026` — `RneBinadeSpec 8 1026 1026` holds (`1026 = 4·256+2`), but bf16 ULP at 1026 is 8, so bf16 rounds to **1024**. All *instantiated* claims stay inside the valid binade (`wmax65WitnessUnits ≈ 9.072e15 < 2^54`; bf16 `257/258 < 512`), so no instantiated result is wrong — but the spec is not IEEE-754 globally. Separately, `rneBinadeEval`'s docstring (159) claims it "matches `RneBinadeSpec`"; **no such theorem exists** — only three numeric `rfl` conjuncts (288, 307, 308).
Fix: add `theorem rneBinadeEval_spec (p v) : RneBinadeSpec p v (rneBinadeEval p v)`; restrict the docstring/`cliff_*` narrative to `v < 2^(p+1)` or extend the spec to a binade-indexed ULP.

### [P2-5] "FP32 bit-exact" carry-scan claim overstated
**`study/README.md:11`; `STAGE1_REPORT.md:16`; `oracle.py:490`; `C5MantissaCliffs.lean:342-346, 424-427`**

`fp32_exact = (511 * (1<<15) <= (1<<24)) and (512*(1<<15) == (1<<24))` checks only that **`g` itself** is representable. `bf16_vs_fp32_exact_decay_pos` proves only `511^t < 512^t`. Neither establishes that the FP32 scan is bit-exact: `511^3 = 133432831 > 2^24`, so `g^3` is **not** exactly representable in FP32. The report line "FP32 exact (`True`)" reads as a whole-scan claim.
Fix: reword to "`g = 511/512` is exactly representable in FP32 (`f=23`)", or prove a per-step single-rounding bound.

### [P2-6] `canonical_json_bytes` has no encoder-side float/type guard
**`study/oracle.py:151-153`**

`json.dumps(obj, sort_keys=True, separators=(",",":"), allow_nan=False)` rejects only NaN/±Infinity. A finite `float` (e.g. `0.5`) introduced anywhere in the payload would be **silently serialized**, breaking the "0 floats" invariant at the exact point where the signed artifact is produced. The decoder (`load_strict_json`) is strict; the encoder is not. No test covers encoder float rejection.
Fix: add a recursive pre-encoder type whitelist (`dict/list/str/int/bool/None`) raising `FLOAT_FORBIDDEN`/`TYPE_NOT_INT`, or a `default=` hook that rejects non-whitelisted types; add a unit test.

### [P2-7] `--emit` is non-atomic and symlink-following; OS/subprocess errors are not fail-closed
**`study/oracle.py:1407-1408, 1411-1412, 1096-1131, 199-204`**

`write_bytes` on `STAGE1_VERDICT.json` / `STAGE1_REPORT.md` is a plain truncate-write: **no temp+`os.replace`, no `O_NOFOLLOW`, no `lstat` symlink check** — a planted symlink redirects the signed verdict overwrite. `verify_lean_live` calls `subprocess.run(...)` without catching `FileNotFoundError` (missing `lake`), `PermissionError`, or `subprocess.TimeoutExpired` (`timeout=180`); these escape as raw tracebacks rather than `BridgeError`. `load_strict_json` catches only `(JSONDecodeError, ValueError)`, so deeply-nested JSON raises an uncaught `RecursionError`. `--check`'s `read_bytes()` is likewise unguarded.
Fix: `os.open(..., O_WRONLY|O_CREAT|O_NOFOLLOW)` + `os.replace` for atomic emit; wrap subprocess/OS failures into `BridgeError("LEAN_SUBPROCESS_ERROR"/"IO_ERROR")`; add `RecursionError` to the JSON catch.

### [P2-8] Lean lexer ignores `Char` literals and interpolation braces
**`study/oracle.py:966-1005`**

`strip_lean_comments_and_strings` correctly handles nested `/- /- -/ -/`, `--`, and `"` strings with escapes (verified against `test_oracle.py:190-195`). It has **no `Char` (`'…'`) state**: a source containing `'"'` would open a spurious string state and desynchronize the `^theorem` scan. Interpolated `s!"…{…}"` bodies containing quotes are likewise not parsed structurally. Neither construct appears in the current bundle (so no present escape), but the forbidden-token gate is only as strong as the lexer.
Fix: add a `Char`-literal state and an interpolation-depth counter; add tamper tests for both.

### [P2-9] Over-broad `except BridgeError` in the Schur sweep; missing shape/symmetry guards
**`study/oracle.py:845-852, 611-676, 679-706, 712-737`**

The sweep classifies *every* non-`C3_SCHUR_RANGE_INCLUSION_FAIL` code as "indefinite" — including schema codes (`TYPE_NOT_INT`, `INT_BIT_LIMIT`). Not triggered by the current small-int domain, but it is a schema-error false-catch pattern. `exact_symmetric_inertia_q` assumes a square **symmetric** matrix and never validates it; `check_stacked_gram_psd` accepts arbitrary `g_b/g_a`, so a non-symmetric input yields a meaningless "inertia". `check_farkas_refutes_primal` does `n = len(a_mat[0])` (IndexError on empty) and never checks `len(b_vec)==m`, `len(y_ray)==m`, `len(x_cand)==n`.
Fix: whitelist the two indefinite codes explicitly; add symmetry/squareness/length guards raising distinct `BridgeError` codes.

### [P2-10] R5_04 is structurally guaranteed to throw rather than measuring a coverage failure
**`study/oracle.py:346-380, 1183-1185`**

`check_upper_bit_coverage(use_folded_parity=False)` disables *counting* (`folded_caught` stays 0) but the gate `require_ok(folded_caught == 48)` is unconditional — so the control throws by construction, not because a measured LSB-only coverage was found wanting. `lsb_caught` is computed (0) but never gated. The other 13 controls are genuine measured counterexamples.
Fix: when `use_folded_parity=False`, gate on `lsb_caught == 48` so the control falsifies the *measured* LSB-blindness claim.

### [P2-11] `holoemit` 24/24 axiom breakdown is unrecorded and implausible for three named theorems
**`MLABS_C3_C5_PARITY_REPORT.md` §2.1; `holoemit_lean/AxiomAudit.lean:1-24`; `holoemit_lean/HoloEmit/Proofs.lean:854-864, 445-450`**

The report states `20/24 [propext, Quot.sound]` and `4/24 [propext]`, naming `checkValidAlloc_zero_spill`, `foldedParityAlloc_valid`, `syndromeAlloc_valid`, `secdedHealAlloc_valid`. The latter three are proved **`by rfl`** (854-864) on decidable `Bool` equalities; a `rfl` proof term is `Eq.refl` and cannot depend on `propext`. `AxiomAudit.lean` stores only the 24 `#print axioms` commands — **no output transcript** — so the split cannot be confirmed from the snapshot. (The headline claim `compileToPTX_end_to_end_sound : [propext, Quot.sound]`, `0` forbidden axioms, is plausible: `Proofs.lean` uses `simp`/`decide`/`omega` but no `sorry`, `native_decide`, `bv_decide`, or custom `axiom`.)
Fix: attach the verbatim `lake env lean AxiomAudit.lean` transcript to the dossier and re-state the split; expect `[]` for the three `rfl` certificates.

### [P2-12] §2.2 TCB understatement and imprecise `IR.lean` anchor
**`MLABS_C3_C5_PARITY_REPORT.md` §2.2 row 1 and "Additional TCB Boundary"; `holoemit_lean/HoloEmit/IR.lean:166-206, 208-284`**

Row 1 says "only `renderPTXFunction` text-printing sits in TCB". The theorem's target is the **abstract** interpreter `evalPTXProg`/`execPTXInsn` (`EmitPTX.lean:40-85`); fidelity of that model to real `sm_86` PTX (e.g. `lop3.b32` imm8 minterm ordering, `popc.b32`, `setp`/`selp` predicate semantics) is itself unverified, as the report's own "Additional TCB Boundary" paragraph concedes. The two statements are in tension. Also, the SECDED row anchors `IR.lean:208-276`, but the *specs* (`foldedUpperParitySpec`, `a16SyndromeSpec`, `a16BasisWord`, `encodeA16`) are at **166-206** and `a16SecdedHealIR` runs to **284**.
Fix: state the TCB as {abstract PTX semantics model, allocator, renderer, `ptxas`/SASS}; correct the anchor to `IR.lean:166-284`.

### [P2-13] Reproduction CLI drift between `README.md` and parity report §4
**`study/README.md:52-54` vs `MLABS_C3_C5_PARITY_REPORT.md` §4**

README's `audit-check` invocation is `. --lean-audit --allow-project-import MLabsC3C5Bridge --safety-scan --include-host-hygiene`; §4 reports `--lean-audit --allow-project-import MLabsC3C5Bridge **--scripts oracle.py test_oracle.py** --safety-scan --include-host-hygiene`. The `--scripts` argument is absent from the reproducible command, so the reported `status=PASS, 0 findings` run is not exactly reproducible from the README. (`mutate --max-mutants 0 --guards require_ok` is consistent across both.)
Fix: add `--scripts oracle.py test_oracle.py` to `README.md:53-54`.

### [P2-14] C3 naming/scope overstatements and an unformalized Schur branch
**`C3ObstructionGame.lean:656-660, 672-697, 386-390, 242`; `study/README.md:19`**

- `krein_neg_subspace_blocks_psd_congruence` (656) proves only `¬ (∀ u v, zNonneg (quad2 M u v))`; its docstring asserts "cannot be congruent to any PSD operator!" — **no congruence relation is formalized**.
- `c3_obstruction_game_master` (672) advertises a "tri-certificate duality", but its Farkas leg instantiates `m=1, n=0, A=0, y=1`, whose `Aᵀy=0` hypothesis is vacuous (`j < 0`) and whose conclusion `¬∃x, 0 ≤ Q_M(w)` is a restatement of `hw`. The three "certificates" are not independent.
- `README.md:19` calls `farkas_infeasibility_exact` "Farkas infeasibility **duality**"; the theorem (386) is **soundness only** (certificate ⇒ infeasible), with no converse/existence direction. The docstring is honest; the README is not.
- Schur covers `d > 0` (242) and `d = 0` (325); **`d < 0` is unformalized** (the oracle rejects it at `oracle.py:583`). Not claimed, but a completeness gap.
Fix: rename to `…_blocks_psd`, describe the master theorem as a packaging corollary, change README "duality" → "certificate soundness", and add the trivial `d < 0 ⇒ ¬PSD` lemma.

### [P2-15] Dead, confusing proof code in a headline C3 theorem
**`C3ObstructionGame.lean:275-281` (and editorial comment at `212`)**

Inside `schur2_range_inclusion_failure_witness`, `have h2b_sq : … := by have h1 := zSq_add M.b M.b; exact zEq_trans h1 (…) |> fun h => zEq_trans h1 (…)`. The `|>` discards its left operand, and **`h2b_sq` is never used** (the proof proceeds via `h2b_ne`/`hSpos`). Line 212 also carries a leftover editorial comment ("Even faster: … OR direct 5-line expansion!").
Fix: delete `h2b_sq` and the stale comment; the theorem's real content (`Q(2b,−(a+1)) = −4b² < 0`) is correct and unaffected.

### [P2-16] Parity report §1/§3 provenance is unverifiable inside this snapshot
**`MLABS_C3_C5_PARITY_REPORT.md` §1 (18 repo pins), §3 (3.3.1-3.3.10), §3.1 bonus items**

The report asserts "Every weave claim below was verified directly against live local source checkouts on disk." The snapshot supplies **only** `holoemit_lean/`. The other 17 repositories (`wc-opti`, `silisense`, `siliquant`, `fractal-neural-synthesis`, `aletheia-s168-velocity-engine`, `weft-*`, `siligemma`, `silqing`, `wc-showcase`, `halo-private`, …) and every `file:line` anchor cited in §3 are **absent**, so none of the 10 `CONFIRMED/FALSIFIED/PARTIAL` verdicts, the `MAX_INT_BITS 2048 vs 3321 vs 3322` 3-way drift, or the two "already resolved" false-alarm catches can be independently confirmed here. They are propagated verbatim into `oracle.py:113-124` (`VERIFIED_PARITY_GAPS`) and thence into `STAGE1_VERDICT.json` / `STAGE1_REPORT.md` as *hardcoded constants*, not recomputed findings.
Fix: ship the cited excerpts (or a hashed evidence bundle) for §1/§3, and label `section33_parity_audit` in the verdict as an imported attestation rather than an oracle-computed result.

---

## Per-Theorem Audit Matrix (190/190, one line each)

Files: `ZeroAxiomRing.lean` (ZAR), `C5MantissaCliffs.lean` (C5), `C3ObstructionGame.lean` (C3), all under `study/lean/MLabsC3C5Bridge/`.

```
1. ZeroAxiomRing.lean:14 | nat_add_zero | TRIVIAL | definitional rfl, Nat.add recurses on 2nd arg
2. ZeroAxiomRing.lean:16 | nat_zero_add | SOUND | structural induction, genuine
3. ZeroAxiomRing.lean:20 | nat_add_assoc | SOUND | induction on c
4. ZeroAxiomRing.lean:24 | nat_succ_add | SOUND | induction on b
5. ZeroAxiomRing.lean:28 | nat_add_comm | SOUND | induction via zero_add/succ_add
6. ZeroAxiomRing.lean:32 | nat_add_left_comm | SOUND | rw chain from assoc/comm
7. ZeroAxiomRing.lean:35 | nat_add_right_comm | SOUND | rw chain
8. ZeroAxiomRing.lean:38 | nat_add4_swap | SOUND | 4-term rearrangement
9. ZeroAxiomRing.lean:41 | nat_add4_cross | SOUND | 4-term rearrangement
10. ZeroAxiomRing.lean:44 | nat_mul_zero | TRIVIAL | definitional rfl
11. ZeroAxiomRing.lean:46 | nat_zero_mul | SOUND | induction
12. ZeroAxiomRing.lean:50 | nat_mul_one | TRIVIAL | reduces to nat_zero_add
13. ZeroAxiomRing.lean:52 | nat_one_mul | SOUND | induction
14. ZeroAxiomRing.lean:56 | nat_mul_succ | TRIVIAL | definitional rfl
15. ZeroAxiomRing.lean:58 | nat_succ_mul | SOUND | induction + right_comm
16. ZeroAxiomRing.lean:66 | nat_mul_comm | SOUND | induction
17. ZeroAxiomRing.lean:71 | nat_mul_add | SOUND | induction, left distributivity
18. ZeroAxiomRing.lean:77 | nat_add_mul | SOUND | via comm + mul_add
19. ZeroAxiomRing.lean:80 | nat_mul_assoc | SOUND | induction
20. ZeroAxiomRing.lean:86 | nat_mul_left_comm | SOUND | rw chain
21. ZeroAxiomRing.lean:89 | nat_succ_inj | TRIVIAL | Init Nat.succ.inj re-export
22. ZeroAxiomRing.lean:92 | nat_eq_of_add_eq_add_right | SOUND | additive cancellation by induction
23. ZeroAxiomRing.lean:96 | nat_eq_of_add_eq_add_left | SOUND | via comm
24. ZeroAxiomRing.lean:100 | nat_le_refl | TRIVIAL | Init Nat.le.refl re-export
25. ZeroAxiomRing.lean:102 | nat_le_step | TRIVIAL | Init Nat.le.step re-export
26. ZeroAxiomRing.lean:104 | nat_le_trans | TRIVIAL | Init Nat.le_trans re-export
27. ZeroAxiomRing.lean:107 | nat_zero_le | SOUND | induction
28. ZeroAxiomRing.lean:111 | nat_succ_le_succ | SOUND | induction on the ≤ derivation
29. ZeroAxiomRing.lean:116 | nat_le_of_succ_le_succ | TRIVIAL | Init re-export
30. ZeroAxiomRing.lean:119 | nat_add_le_add_right | SOUND | induction on c
31. ZeroAxiomRing.lean:123 | nat_add_le_add_left | SOUND | via comm
32. ZeroAxiomRing.lean:127 | nat_add_le_add | SOUND | trans of left/right monotonicity
33. ZeroAxiomRing.lean:130 | nat_le_of_add_le_add_right | SOUND | cancellation induction
34. ZeroAxiomRing.lean:134 | nat_le_of_add_le_add_left | SOUND | via comm
35. ZeroAxiomRing.lean:138 | nat_le_add_right | SOUND | from zero_le
36. ZeroAxiomRing.lean:141 | nat_le_add_left | SOUND | via comm
37. ZeroAxiomRing.lean:145 | nat_le_antisymm | TRIVIAL | Init re-export
38. ZeroAxiomRing.lean:148 | nat_not_succ_le_zero | SOUND | cases on impossible ≤
39. ZeroAxiomRing.lean:152 | nat_not_succ_le_self | SOUND | induction
40. ZeroAxiomRing.lean:156 | nat_not_le_of_lt | SOUND | trans + irrefl
41. ZeroAxiomRing.lean:159 | nat_lt_irrefl | TRIVIAL | alias of not_succ_le_self
42. ZeroAxiomRing.lean:161 | nat_lt_of_lt_of_le | TRIVIAL | direct nat_le_trans
43. ZeroAxiomRing.lean:164 | nat_lt_of_le_of_lt | TRIVIAL | one-line trans
44. ZeroAxiomRing.lean:167 | nat_add_lt_add_right | SOUND | change + succ_add
45. ZeroAxiomRing.lean:172 | nat_add_lt_add_left | SOUND | via comm
46. ZeroAxiomRing.lean:176 | nat_add_lt_add_of_le_of_lt | SOUND | mixed strict monotonicity
47. ZeroAxiomRing.lean:179 | nat_add_lt_add_of_lt_of_le | SOUND | mixed strict monotonicity
48. ZeroAxiomRing.lean:182 | nat_mul_le_mul_right | SOUND | induction on c
49. ZeroAxiomRing.lean:186 | nat_mul_le_mul_left | SOUND | via comm
50. ZeroAxiomRing.lean:190 | nat_mul_le_mul | SOUND | trans of monotonicities
51. ZeroAxiomRing.lean:193 | nat_mul_lt_mul_of_pos_left | SOUND | cases c, strict monotonicity
52. ZeroAxiomRing.lean:200 | nat_mul_lt_mul_of_pos_right | SOUND | via comm
53. ZeroAxiomRing.lean:204 | nat_le_total | SOUND | constructive totality, no choice
54. ZeroAxiomRing.lean:212 | nat_lt_or_ge | SOUND | constructive lt-or-ge
55. ZeroAxiomRing.lean:221 | nat_le_of_mul_le_mul_left | SOUND | cancellation via totality
56. ZeroAxiomRing.lean:226 | nat_eq_of_mul_eq_mul_left | SOUND | antisymm of cancellations
57. ZeroAxiomRing.lean:231 | nat_exists_add_of_le | SOUND | induction on ≤ with explicit witness
58. ZeroAxiomRing.lean:238 | nat_pow_zero | TRIVIAL | definitional rfl
59. ZeroAxiomRing.lean:239 | nat_pow_succ | TRIVIAL | definitional rfl
60. ZeroAxiomRing.lean:241 | nat_pow_add | SOUND | induction
61. ZeroAxiomRing.lean:247 | nat_pow_mul | SOUND | induction
62. ZeroAxiomRing.lean:253 | nat_pow_pos | SOUND | induction + mul monotone
63. ZeroAxiomRing.lean:259 | nat_pow_le_pow_left | SOUND | induction
64. ZeroAxiomRing.lean:263 | nat_pow_lt_pow_left | SOUND | induction, strict for n>0
65. ZeroAxiomRing.lean:278 | nat_two_mul | SOUND | change + add_mul
66. ZeroAxiomRing.lean:282 | nat_beq_refl | SOUND | induction
67. ZeroAxiomRing.lean:286 | bool_true_ne_false | SOUND | Eq.subst motive, axiom-free
68. ZeroAxiomRing.lean:289 | nat_ne_of_beq_false | SOUND | subst + beq_refl
69. ZeroAxiomRing.lean:323 | zEq_refl | TRIVIAL | rfl on Grothendieck cross-sum
70. ZeroAxiomRing.lean:325 | zEq_symm | TRIVIAL | Eq.symm alias
71. ZeroAxiomRing.lean:327 | zEq_trans | SOUND | nontrivial cross-sum cancellation
72. ZeroAxiomRing.lean:337 | zLe_refl | TRIVIAL | Nat.le.refl
73. ZeroAxiomRing.lean:339 | zLe_of_zEq | SOUND | eq→le transport
74. ZeroAxiomRing.lean:345 | zLe_trans | SOUND | cross-sum transitivity
75. ZeroAxiomRing.lean:355 | zLt_of_zEq_left | SOUND | strict transport, left
76. ZeroAxiomRing.lean:371 | zLt_of_zEq_right | SOUND | strict transport, right
77. ZeroAxiomRing.lean:386 | zLe_of_zEq_left | SOUND | composed transport
78. ZeroAxiomRing.lean:389 | zLe_of_zEq_right | SOUND | composed transport
79. ZeroAxiomRing.lean:392 | zNot_lt_and_le | TRIVIAL | direct nat_not_le_of_lt
80. ZeroAxiomRing.lean:395 | zLe_of_lt | SOUND | succ/step weakening
81. ZeroAxiomRing.lean:398 | zLt_of_lt_of_le | SOUND | mixed transitivity
82. ZeroAxiomRing.lean:413 | zLt_of_le_of_lt | SOUND | mixed transitivity
83. ZeroAxiomRing.lean:428 | zAdd_comm | SOUND | componentwise comm
84. ZeroAxiomRing.lean:432 | zAdd_assoc | SOUND | componentwise assoc
85. ZeroAxiomRing.lean:436 | zAdd_zero | SOUND | right identity
86. ZeroAxiomRing.lean:440 | zZero_add | SOUND | left identity
87. ZeroAxiomRing.lean:444 | zAdd_neg_self | SOUND | inverse law
88. ZeroAxiomRing.lean:448 | zAdd_congr | SOUND | quotient-free congruence
89. ZeroAxiomRing.lean:454 | zNeg_congr | SOUND | neg congruence
90. ZeroAxiomRing.lean:460 | zSub_congr | SOUND | via add/neg congr
91. ZeroAxiomRing.lean:464 | zLe_add | SOUND | additive order
92. ZeroAxiomRing.lean:471 | zMul_comm | SOUND | Grothendieck mul comm
93. ZeroAxiomRing.lean:476 | zMul_zero | SOUND | annihilator
94. ZeroAxiomRing.lean:480 | zZero_mul | SOUND | via comm
95. ZeroAxiomRing.lean:483 | zMul_one | SOUND | multiplicative identity
96. ZeroAxiomRing.lean:487 | zOne_mul | SOUND | via comm
97. ZeroAxiomRing.lean:490 | zMul_add | SOUND | distributivity
98. ZeroAxiomRing.lean:497 | zAdd_mul | SOUND | distributivity via comm
99. ZeroAxiomRing.lean:501 | zMul_neg | SOUND | sign law
100. ZeroAxiomRing.lean:505 | zNeg_mul | SOUND | sign law via comm
101. ZeroAxiomRing.lean:508 | zNeg_neg | TRIVIAL | rfl involution
102. ZeroAxiomRing.lean:510 | zMul_congr_left | SOUND | mul congruence
103. ZeroAxiomRing.lean:521 | zMul_congr | SOUND | two-sided congruence
104. ZeroAxiomRing.lean:526 | zMul_assoc | SOUND | Grothendieck associativity
105. ZeroAxiomRing.lean:539 | zNonneg_iff | SOUND | sign characterization
106. ZeroAxiomRing.lean:543 | zPos_iff | SOUND | strict sign characterization
107. ZeroAxiomRing.lean:547 | zMul_nonneg | SOUND | nonneg product via witness decomposition
108. ZeroAxiomRing.lean:567 | zSq_nonneg | SOUND | square nonneg, both sign cases
109. ZeroAxiomRing.lean:579 | zPos_mul_pos | SOUND | positive product
110. ZeroAxiomRing.lean:603 | zSq_pos_of_ne_zero | SOUND | integral-domain property, key for Krein
111. ZeroAxiomRing.lean:624 | zNonneg_of_pos_mul_nonneg | SOUND | positive cancellation
112. ZeroAxiomRing.lean:636 | zPos_mul_neg_lt_zero | SOUND | sign rule
113. ZeroAxiomRing.lean:653 | zAdd_nonneg | SOUND | via zLe_add
114. ZeroAxiomRing.lean:657 | zNeg_lt_zero_of_pos | SOUND | sign flip
115. ZeroAxiomRing.lean:663 | zMul_le_mul_of_nonneg_left | SOUND | monotone mul, Farkas workhorse
116. ZeroAxiomRing.lean:697 | gzEq_refl | TRIVIAL | pair of rfl
117. ZeroAxiomRing.lean:698 | gzEq_symm | SOUND | componentwise symm
118. ZeroAxiomRing.lean:699 | gzEq_trans | SOUND | componentwise trans
119. C5MantissaCliffs.lean:35 | nat_ble_eq_true_iff_le | SOUND | constructive ble↔≤, consumed via .mp/.mpr
120. C5MantissaCliffs.lean:43 | nat_le_of_ble_true | TRIVIAL | .mp projection
121. C5MantissaCliffs.lean:46 | nat_lt_of_ble_succ_true | TRIVIAL | alias of le_of_ble_true
122. C5MantissaCliffs.lean:49 | nat_pow2_eq_four_mul | SOUND | 2^(k+2) = 4·2^k
123. C5MantissaCliffs.lean:55 | nat_pow2_mul4_exists | SOUND | p≥2 ⇒ 4 ∣ 2^p
124. C5MantissaCliffs.lean:64 | nat_mod4_exists | SOUND | exhaustive mod-4 decomposition
125. C5MantissaCliffs.lean:166 | rneStep2_total | SOUND | RNE step total on ULP=2 grid
126. C5MantissaCliffs.lean:173 | rneStep2_unique | SOUND | 16-case uniqueness, tie-to-even well-defined
127. C5MantissaCliffs.lean:197 | rneBinade_total | SOUND | binade spec total
128. C5MantissaCliffs.lean:204 | rneBinade_unique | SOUND | binade spec deterministic
129. C5MantissaCliffs.lean:215 | cliff_exact_iff | SOUND | sharp iff, correctly scoped v ≤ 2^p+1
130. C5MantissaCliffs.lean:234 | cliff_range_exact_iff | SOUND | prefix capacity iff for all V
131. C5MantissaCliffs.lean:251 | cliff_failure_witness | SOUND | +1 absorption & non-associativity, p≥2
132. C5MantissaCliffs.lean:278 | wmax64_exact_in_f64 | SOUND | 9002801208229888 ≤ 2^53 + prefix exactness
133. C5MantissaCliffs.lean:284 | wmax65_fails_1ulp_in_f64 | SOUND | 1-ULP tie-to-even drop, evaluator agrees
134. C5MantissaCliffs.lean:302 | bf16_scale256_cliff_exact_and_nonassoc | SOUND | (256⊕1)⊕1 = 256 ≠ 258
135. C5MantissaCliffs.lean:328 | carry_scan_freeze_universal | VACUOUS | unfolds threshold def at its own threshold (P1-1)
136. C5MantissaCliffs.lean:335 | bf16_carry_511_512_freezes_forever | VACUOUS | recurrence is definitionally constant 512 (P1-1)
137. C5MantissaCliffs.lean:342 | bf16_vs_fp32_exact_decay_pos | WEAK | proves only 511^t < 512^t, no FP32 exactness (P2-5)
138. C5MantissaCliffs.lean:348 | bf16_carry_511_512_step8_ratio | SOUND | (512/511)^8 > 1.01576 certificate
139. C5MantissaCliffs.lean:352 | bf16_carry_511_512_step64_ratio | SOUND | ^64 > 1.1332 certificate
140. C5MantissaCliffs.lean:356 | bf16_carry_511_512_step512_gt_27_10 | SOUND | ^512 > 2.7 certificate
141. C5MantissaCliffs.lean:370 | bf16_carry_511_512_error_gt_170pct | SOUND | genuine 8×8×8 chain ⇒ >170% error at t=512
142. C5MantissaCliffs.lean:424 | fp32_represents_511_512_exact | SOUND | g representable in 24-bit significand (only)
143. C5MantissaCliffs.lean:433 | sym_clip_exact_iff | SOUND | clip exact iff v ≤ B, both branches
144. C5MantissaCliffs.lean:449 | int8_mxu_blockH2_vs_wht8_cliff | TRIVIAL | numeric rfl on 78/156/127, peaks un-derived (P2-3)
145. C5MantissaCliffs.lean:461 | blockH4_vnni_exact_bound | SOUND | universal a_i≤7 ⇒ sum≤28≤127
146. C5MantissaCliffs.lean:477 | xorBool_comm | SOUND | 4-case Bool XOR
147. C5MantissaCliffs.lean:483 | xorBool_assoc | SOUND | 8-case Bool XOR
148. C5MantissaCliffs.lean:493 | xorBool_true_ne | SOUND | XOR-with-true has no fixed point
149. C5MantissaCliffs.lean:519 | nib_upper_flip_lsb_blind | SOUND | universal k∈{1,2,3}, LSB untouched (0/48)
150. C5MantissaCliffs.lean:539 | nib_upper_flip_toggles_fold | SOUND | universal upper-bit fold toggle
151. C5MantissaCliffs.lean:636 | block16_folded_parity_detects_all_48 | SOUND | universal 16-nibble 48/48 closure
152. C5MantissaCliffs.lean:645 | u64_dyadic_scale_exact | TRIVIAL | five rfl facts, no U_64 content (P2-1)
153. C5MantissaCliffs.lean:651 | non_square_2 | SOUND | k²≠2 over Nat, exhaustive case split
154. C5MantissaCliffs.lean:666 | non_square_8 | SOUND | k²≠8 over Nat, exhaustive case split
155. C5MantissaCliffs.lean:688 | bw16_d16_index2_parity_cliff | TRIVIAL | 2≠4m ∧ 4=4·1, no lattice formalized (P2-1)
156. C3ObstructionGame.lean:23 | zSum_congr | SOUND | sum congruence by induction
157. C3ObstructionGame.lean:31 | zSum_zero | SOUND | zero sum
158. C3ObstructionGame.lean:35 | zSum_add | SOUND | sum additivity
159. C3ObstructionGame.lean:52 | zSum_scale_left | SOUND | left scaling
160. C3ObstructionGame.lean:59 | zSum_scale_right | SOUND | right scaling via comm
161. C3ObstructionGame.lean:65 | zSum_swap | SOUND | double-sum interchange, Farkas core
162. C3ObstructionGame.lean:75 | zSum_le_zSum | SOUND | monotone sum
163. C3ObstructionGame.lean:127 | schur2_congruence_exact | SOUND | d·Q = (ad−b²)x²+(bx+dy)², all M,x,y, no d≠0 needed
164. C3ObstructionGame.lean:196 | quad2_at_schur_witness | SOUND | Q(d,−b) = d·(ad−b²)
165. C3ObstructionGame.lean:242 | schur2_psd_iff | SOUND | PSD iff cleared Schur ≥0, d>0 correctly required
166. C3ObstructionGame.lean:261 | schur2_neg_witness_of_det_neg | SOUND | explicit (d,−b) rejection witness
167. C3ObstructionGame.lean:268 | schur2_range_inclusion_failure_witness | SOUND | d=0,b≠0 ⇒ Q(2b,−(a+1)) = −4b² < 0
168. C3ObstructionGame.lean:325 | schur2_singular_range_inclusion_iff | SOUND | d=0: PSD iff b=0 ∧ a≥0, both directions
169. C3ObstructionGame.lean:386 | farkas_infeasibility_exact | SOUND | general m×n certificate soundness (one-way only)
170. C3ObstructionGame.lean:418 | farkas_lp_weak_duality | SOUND | c^T y ≤ w^T x, general m×n
171. C3ObstructionGame.lean:452 | mcproof_dual_floor_witness | TRIVIAL | rfl on 26/2 = 13
172. C3ObstructionGame.lean:458 | farkas_wall_breaker_3_53_gt_2_84 | TRIVIAL | rfl numeric identity, no Farkas ray formalized
173. C3ObstructionGame.lean:476 | krein_eigen_pairing_zero_exact | SOUND | (conj λ−μ)·ip = 0; eigen/conservation hypotheses collapsed into hcons
174. C3ObstructionGame.lean:535 | krein_broken_pt_null_norm_exact | SOUND | non-real λ + real ip ⇒ ip = 0, uses domain property
175. C3ObstructionGame.lean:630 | bridge12_nonscalar_krein_order_split | SOUND | 1≠2 split; hardcoded 25×defects independently re-derived and match
176. C3ObstructionGame.lean:656 | krein_neg_subspace_blocks_psd_congruence | WEAK | proves ¬PSD only, no congruence despite name/doc (P2-14)
177. C3ObstructionGame.lean:672 | c3_obstruction_game_master | WEAK | Farkas leg is degenerate m=1,n=0 restatement of hw (P2-14)
178. C3ObstructionGame.lean:699 | c3_anti_goodhart_holdout_bound | SOUND | division-free 1000·9^70 < 10^70; k_h=70 only, not 66
179. C3ObstructionGame.lean:742 | transverse_gl2_adjugate_identity | SOUND | A·adj(A) = det(A)·I for all A
180. C3ObstructionGame.lean:758 | mat2Mul_congr | SOUND | entrywise congruence
181. C3ObstructionGame.lean:782 | mat2Mul_assoc | SOUND | 2×2 associativity
182. C3ObstructionGame.lean:789 | mat2Trans_mul | SOUND | (AB)^T = B^T A^T
183. C3ObstructionGame.lean:796 | mat2Mul_diagScale_left | SOUND | scalar matrix = scale
184. C3ObstructionGame.lean:803 | mat2Mul_scale_right | SOUND | scale commutes with product
185. C3ObstructionGame.lean:810 | mat2Eq_trans | SOUND | entrywise transitivity
186. C3ObstructionGame.lean:813 | mat2Eq_refl | TRIVIAL | four rfl
187. C3ObstructionGame.lean:819 | transverse_gl2_bilinear_readout_invariant | SOUND | (WA)(W′adj(A)^T)^T = det(A)·WW′^T, all A incl. singular
188. C3ObstructionGame.lean:847 | warp_drive_stacked_gram_range_inclusion | TRIVIAL | ker GB ⊆ ker Q_stack immediate from GB·v = 0
189. C3ObstructionGame.lean:880 | siliquant_rcross_reversal_exact | SOUND | (D−d)(G+g)−DG = g(D−d)−dG universally
190. C3ObstructionGame.lean:926 | holoemit_ir_arithmetic_gap_obstruction | TRIVIAL | cases op <;> rfl on all-false classifier; mirror unlinked (P2-1)
```

**Tally:** SOUND 152 · TRIVIAL 34 · WEAK 3 · VACUOUS 2 · **UNSOUND 0**. No theorem is false; the two VACUOUS rows are true statements about rigged definitions (P1-1).

---

## Verification Summary

### A. Lean 4.36.0 Pure-`Init` soundness / vacuity / smuggling
| Check | Result | Anchor |
|---|---|---|
| Toolchain pin | ✅ `leanprover/lean4:v4.36.0` | `study/lean/lean-toolchain:1` |
| `packages = []` | ✅ | `study/lean/lake-manifest.json:3` |
| No Mathlib/Std/Lean import | ✅ only intra-project imports | `MLabsC3C5Bridge.lean:7-9` |
| 190 public / 16 private census | ✅ 206 total, exact | grep census |
| `VerifyAxioms` 1-to-1 coverage | ✅ exactly 190 `#print axioms`, set-equal | `VerifyAxioms.lean:9-202` |
| Private theorems hide gaps? | ✅ no — all 16 are consumed helpers | C5:77,95,113,131,134,137,140,360,573,579,599; C3:100,104,108,112,765 |
| `sorry/admit/axiom/unsafe/opaque/native_decide` | ✅ 0 (comment mentions only) | whole `study/lean` |
| `simp/omega/decide/grind/set_option/Classical` | ✅ 0 → supports `0 propext, 0 Quot.sound` | whole `study/lean` |
| `Z` Grothendieck encoding | ✅ `zEq/zLe/zLt` cross-sum correct; congruence lemmas present (no quotient axiom needed) | ZAR:296-320, 448-525 |
| `GZ` / `Q` | [WARN] carriers only, no ring/order laws | ZAR:681-710 → **P1-2** |
| `RneStep2` / `RneBinadeSpec` | [WARN] single-binade ULP=2; tie-to-even correct within binade | C5:150-158 → **P2-4** |
| `subUnityRneCarry` / `bf16CarryIter` | ❌ rigged; counterexample `f=7,num=509` | C5:319-326 → **P1-1** |
| `blockFoldedParity16` | ✅ genuine universal 48/48, no smuggling | C5:565-641 |
| `HoloEmitOp` | [WARN] faithful 12-op mirror but unlinked; classifier all-`false` | C3:909-930 → **P2-1** |
| Schur `d=0` | ✅ fully handled (both directions) | C3:325-383 |
| Schur `d<0` | [WARN] unformalized (not claimed) | → **P2-14** |
| Krein sign-flip / non-square | ✅ `zSq_pos_of_ne_zero` gives the domain property; `G=diag(3,1,1)` vs `I₃` split real | ZAR:603; C3:535-654 |
| GL(2) singular `A` | ✅ theorem holds for **all** `Mat2Z` (cleared adjugate, no `det≠0`) | C3:819-845 |
| RNE `p<2` | ✅ excluded by `hp : 2 ≤ p`; `p=2` boundary tested | C5:215,234,251; `test_oracle.py:63-70` |
| `farkas_infeasibility_exact` | ✅ sound, general `m×n`; soundness-only | C3:386-416 |
| `c3_obstruction_game_master` | [WARN] degenerate Farkas leg | C3:672-697 → **P2-14** |

### B. Exact-$\mathbb{Q}$ oracle & R5 controls
| Check | Result | Anchor |
|---|---|---|
| Float literals / float arithmetic / `round` / `math` float fns | ✅ none | `oracle.py`全文; `test_oracle.py` |
| Numeric truediv `/` | ✅ none (only `Path` `/` and f-strings) | grep |
| `isinstance(..., int)` accepting `bool` | ✅ uses `type(val) is int` | `oracle.py:135` |
| Integer truncation on exact paths | ✅ `//` only on exact multiples (LCM, gcd reduce, `26//2`) | `oracle.py:663,668,878` |
| `object_pairs_hook` duplicate rejection | ✅ `DUP_JSON_KEY` | `oracle.py:174-179` |
| `parse_float` / `parse_constant` | ✅ `FLOAT_FORBIDDEN` / `NONFINITE_JSON` (covers `-0.0`, `1e5`, `NaN`) | `oracle.py:181-186` |
| Lone `\r`, invalid UTF-8 | ✅ `CRLF_FORBIDDEN`, `UTF8_INVALID` | `oracle.py:168-172` |
| `MAX_INT_BITS` | ✅ **3321** in oracle; `3322` boundary asymmetry proven (`int("9"*1000).bit_length()==3322`); `2048` is the *external* aletheia value reported in §3.3.8, not a local inconsistency | `oracle.py:24, 525-533` |
| 1000-digit boundary | ✅ `10^999` passes, 1001 digits → `INT_DIGIT_LIMIT`, `'9'*1000` → `INT_BIT_LIMIT` | `test_oracle.py:48-51` |
| Encoder-side float guard | ❌ missing (`allow_nan=False` only) | `oracle.py:151-153` → **P2-6** |
| `type(a) is type(b)` (`1 == True` trap) | ✅ correct, tested | `oracle.py:207-219`; `test_oracle.py:55-62` |
| Domain-error wrapping | [WARN] `OSError`/`SubprocessError`/`RecursionError` uncaught | `oracle.py:199-204, 1096-1131` → **P2-7** |
| `rne_binade_exact` | ✅ matches Lean `rneBinadeEval` exactly; `p≥2`, `v≥0` guarded | `oracle.py:224-238` |
| `check_wmax_f64_exact` | ✅ `128·64·65504·2^24 = 9002801208229888 ≤ 2^53`; `65` rejected | `oracle.py:241-259` |
| `check_bf16_scale256_assoc` | ✅ left 256 / right 258 | `oracle.py:262-271` |
| SECDED `[16,11,4]` encoder | ✅ data pos `{3,5,6,7,9..15}`, checks `{1,2,4,8}`, overall parity bit 0; matches `holoemit` `a16BasisWord`/`a16SyndromeSpec` | `oracle.py:288-310`; `IR.lean:170-206` |
| SECDED syndrome/heal/DED | ✅ SEC↔odd parity, DED↔even+nonzero syn, no miscorrection; 2048/16/120 logic correct (SEC/DED sampled on one codeword — valid by linearity) | `oracle.py:312-334, 496-515` |
| `folded_upper_parity_bit` | ✅ `bit1^bit2^bit3`, matches Lean `nibUpperFold` | `oracle.py:337-343` |
| `build_u64_int` / `check_u64_inverse` | ✅ `H_4 ⊗ Had163`, target `64·I`; `Had163` verified **non-symmetric** (`mask11 bit12=0` vs `mask12 bit11=1`) so `U·U ≠ 64I` ⇒ R5_05 genuine | `oracle.py:388-457` |
| `RM14_MASKS` | ✅ verified = `span{0xAAAA,0xCCCC,0xF0F0,0xFF00,0xFFFF}` = RM(1,4), 32 words, complement-closed | `oracle.py:56-89` |
| `check_bw16_membership` | ✅ `mask = v&1`, `z = (v−bit)>>1`, RM(1,4) + even-sum gate correct | `oracle.py:460-476` |
| `check_schur2_psd` | ✅ `d<0` rejected, `d=0,b≠0` witness `(2b,−(a+1))`, `d>0` witness `(d,−b)`; counts 31/34/15 re-derived | `oracle.py:576-608` |
| `exact_symmetric_inertia_q` | ✅ **audited in depth**: row-elimination preserves trailing-block symmetry; zero-diagonal symmetric swap and `x_k→x_k+x_off` congruence both valid (`work[k][k]` becomes `2a≠0`); `basis[k]` correctly yields `v` with `vᵀAv = work[k][k]`; hand-traced `[[0,1],[1,0]]→(1,0,1)` and `[[1,0,0],[0,0,1],[0,1,0]]→(2,0,1)`; LCM/gcd witness scaling exact. [WARN] no symmetry/squareness guard | `oracle.py:611-676` → **P2-9** |
| `check_stacked_gram_psd` | ✅ `s_num·G_B − s_den·G_B G_A G_B`; `I₈,I₈,1,1 → [0,8,0]`; singular `G_B → [0,2,0]` re-derived | `oracle.py:679-706` |
| `check_farkas_refutes_primal` | ✅ `y≥0`, `Aᵀy=0` (cols: `1−1=0`, `1−1=0`), `bᵀy=−32/113`; `x=0` violates row 7 | `oracle.py:712-737, 866-880` |
| `compute_krein_bridge12_inertia` | ✅ **independently re-derived**: `25·defect` = `diag(66,−83,16)` / `diag(66,−2,−11)`; scalar `diag(16,−11,16)` / `diag(16,16,−11)` | `oracle.py:740-777` |
| `check_anti_goodhart_holdout` | ✅ division-free `M·δ_den·(ε_den−ε_num)^k ≤ δ_num·ε_den^k`; 66 pass / 65 fail re-derived | `oracle.py:780-812` |
| `transverse_gl2` | ✅ `A⁻ᵀ = (1/7)[[5,−1],[−3,2]]`, `det=7`, identity holds | `oracle.py:893-913` |
| `check_g5_10_valuation_bound` | [WARN] conflates `val_kbb≥1` and `val_s01≥t01` under one code; message misleading | `oracle.py:815-823` |
| `check_holoemit_opcode_supported` | ✅ 12-op whitelist matches `IR.lean:70-83` exactly | `oracle.py:27-40, 826-832` |
| `strip_lean_comments_and_strings` | ✅ nested comments/line comments/strings+escapes correct, newline-preserving; [WARN] no `Char`/interpolation state | `oracle.py:966-1005` → **P2-8** |
| `verify_lean_static` | ✅ `^theorem` regex correctly excludes `private`; `"axiom "` does not match `"axioms "`; 190 unique + set-equal coverage | `oracle.py:1008-1064` |
| `validate_live_lean_results` | ✅ requires **190 non-empty lines AND 190** ending `does not depend on any axioms`; fails closed on warnings/extra lines | `oracle.py:1067-1093` |
| `verify_lean_live` | ✅ isolated `TemporaryDirectory` + `copytree(ignore .lake)`, `CUDA_VISIBLE_DEVICES=""`, **`leanchecker --fresh`** confirmed (not non-fresh) | `oracle.py:1096-1131` |
| `O_NOFOLLOW` / atomic write | ❌ absent | `oracle.py:1407-1408` → **P2-7** |

**14/14 R5 controls — all genuine, domain-valid, reaching the intended invariant (0 self-throws, 0 schema-error false-catches):**

| # | Control | Domain-valid counterexample | Code reached | Verdict |
|---|---|---|---|---|
| 01 | `check_wmax_f64_exact(65)` | `128·65·65504·2^24 > 2^53` | `C5_WMAX_EXCEEDS_F64_CLIFF` | ✅ |
| 02 | `check_bf16_scale256_assoc(256,1,1)` | left 256 vs right 258 | `C5_BF16_NON_ASSOCIATIVE` | ✅ |
| 03 | `check_int8_mxu_fit(156)` | `156 > 127` | `C5_INT8_OVERFLOW` | ✅ |
| 04 | `check_upper_bit_coverage(False)` | flag disables counting, gate unconditional | `C5_UPPER_PARITY_BLIND` | [WARN] genuine code, **structurally guaranteed throw** (P2-10) |
| 05 | `check_u64_inverse(False)` | `Had163` non-symmetric ⇒ `U·U ≠ 64I` | `C5_U64_NON_INVOLUTIVE` | ✅ |
| 06 | `check_bw16_membership((2,0,…))` | `2e₀ ∈ Λ_A(RM(1,4)) \ BW₁₆`, `sum z = 1` odd | `C5_BW16_D16_PARITY_FAIL` | ✅ |
| 07 | `check_schur2_psd(1,3,0)` | `d=0, b≠0`, `Q(6,−2) = −36 < 0` | `C3_SCHUR_RANGE_INCLUSION_FAIL` | ✅ |
| 08 | `check_stacked_gram_psd(I₈,I₈,99,100)` | `Q = −I`, inertia `[0,0,8]` | `C3_GRAM_NOT_PSD` | ✅ |
| 09 | `check_farkas_refutes_primal(…, [0,0])` | valid ray, `x=0` violates row 7 (`0 > −32/113`) | `C3_FARKAS_REFUTED` | ✅ |
| 10 | `compute_krein_bridge12_inertia((1,1,1))` | scalar metric ⇒ `n₋ = (1,1)` | `C3_KREIN_SCALAR_BLIND` | ✅ |
| 11 | `check_anti_goodhart_holdout(10,1,10,1,100,65)` | `10·0.9^65 = 0.010611 > 0.01` | `C3_HOLDOUT_BOUND_EXCEEDED` | ✅ |
| 12 | `check_g5_10_valuation_bound(0,1,2)` | `val(K_BB)=0 < 1` | `C3_VALUATION_DROP` | ✅ |
| 13 | `load_strict_json(b'{"x": 1.5}')` | float literal | `FLOAT_FORBIDDEN` | ✅ |
| 14 | `check_holoemit_opcode_supported("fma.rn.bf16")` | FP op absent from 12-op IR | `HOLOEMIT_UNSUPPORTED_OP` | ✅ |

Harness meta-controls also verified: `_expect_bridge_error("X", lambda: None)` → `R5_CONTROL_SURVIVED`; wrong-code → `R5_WRONG_ERROR_CODE` (`test_oracle.py:262-267`). `run_r5_controls` returns `passed = len(controls)` only after all 14 succeed, so `14/14` is honest (`oracle.py:1145-1219`).

### C. JSON / report / CLI / `holoemit` parity
| Check | Result |
|---|---|
| `STAGE1_VERDICT.json` ↔ `render_stage1_report` ↔ `STAGE1_REPORT.md` | ✅ field-for-field identical (mode, `overall_pass=True`, payload SHA `320ef092…`, 190, 14/14, all C5/C3 numbers, 10-row §3.3 table) |
| `payload_sha256` | ✅ cross-consistent between verdict and report; canonical form (`sort_keys`, `(",",":")`, trailing `\n`) matches `canonical_json_bytes`. **Not recomputed** (no shell) |
| `axiom_verification_mode` conditional | ✅ `live_lean_verified` iff `--live-lean`; static mode renders "NOT RUN IN STATIC MODE" and `KG5="NOT_RUN_IN_STATIC_MODE"`; tested (`test_oracle.py:270-277`) |
| `SHA256SUMS` (13) ↔ verdict `file_shas` (5) ↔ parity §5 (13) | ✅ all 13 digests agree across the three documents. **Bytes not re-hashed** |
| `lean_static` numbers | ✅ `packages_count 0`, `public_theorem_count 190`, `verify_axioms_covered 190`, toolchain string exact |
| Schur 31/34/15, Krein `[2,0,1]`/`[1,0,2]`, `−32/113`, `40432553845953101497907`, `13`, `7/1`, `k_h 66/70` | ✅ all independently re-derived and matching |
| README CLI vs parity §4 CLI | ❌ `--scripts oracle.py test_oracle.py` missing from README → **P2-13** |
| `test_oracle.py` "6/6" | ✅ exactly 6 test methods (`test_01`…`test_06`), 10 Lean tamper cases |
| **§2.1** toolchain / `packages=[]` | ✅ `holoemit_lean/lean-toolchain:1`, `lake-manifest.json:3` |
| **§2.1** theorem signature @ `Proofs.lean:698-703` | ✅ **verbatim match**, anchor exact |
| **§2.1** 12 opcodes @ `IR.lean:70-83` | ✅ exact names and order |
| **§2.1** 14 `PTXInsn` @ `EmitPTX.lean:16-31` | ✅ 14 constructors (17-30) |
| **§2.1** `31 + %r31 + %p0` @ `EmitPTX.lean:34-37` | ✅ `PReg = Fin 32`, `ptxScratchReg = 31`, `List.range 31` zero-init, `.reg .b32 %r<32>`, `.reg .pred %p<1>` |
| **§2.1** 24/24 axiom names exist | ✅ all 24 resolve to real theorems |
| **§2.1** 20/24 + 4/24 split | [WARN] unrecorded; `[propext]` on three `by rfl` certificates implausible → **P2-11** |
| **§2.2** 4-tier gap analysis | ✅ correct: 12 ops are all bitwise/predicated; no `add/sub/mul/fma/ld/st/shfl/loop/cmpLt`. Shift semantics consistent (`&&&31` in IR, lowering, and rendered `and.b32 %r31,…,31`) |
| **§2.2** TCB boundary | [WARN] "only `renderPTXFunction`" understates the abstract-semantics model → **P2-12** |
| **§2.2** `evalPTXProg` @ `EmitPTX.lean:82-85`, `renderPTXFunction` @ `118-137` | ✅ anchors exact; trailing `st.global.u32 [%rd0], retReg` confirmed |
| **§4** study claims | [WARN] Q/GZ foundation and Lean-vs-oracle attribution overstated → **P1-2 / P2-1** |
| **§1 / §3 / §3.1 bonus** | [WARN] 17 of 18 repos absent from snapshot; verdicts are hardcoded constants in `oracle.py:113-124` → **P2-16** |

---

## Bottom line

The bundle is **kernel-sound where it counts**: no `sorry`, no custom axioms, no float on any trust path, an exact 190/190 public-theorem↔`VerifyAxioms` bijection, a genuinely pure-`Init` tactic profile, a correct exact-rational LDLᵀ inertia routine (including the zero-diagonal and hyperbolic-block branches), 13 unambiguously genuine R5 falsification controls, and a `holoemit` §2 whose every quoted signature and line anchor checks out verbatim. The Krein `BRIDGE_12` constants, the Schur sweep counts, the Wall-Breaker difference, and the sharp `k_h=66` threshold all survive independent re-derivation.

It is **not** a clean pass. Two significant defects require revision before the dossier can be trusted as stated: the BF16 carry-scan "freeze forever" result is a tautology of a rigged recurrence whose underlying `subUnityRneCarry` is provably not RNE (**P1-1**), and the advertised "rational `Q` ring & order foundation" has no operations and no theorems at all (**P1-2**). Sixteen further hygiene/scope issues — most notably oracle-only results attributed to the Lean bundle, two vacuous verdict fields, a missing encoder-side float guard, non-atomic symlink-following `--emit`, and an implausible `holoemit` axiom split — should be repaired or explicitly re-scoped. No P0 was found: nothing in the bundle is false, unsound, or float-contaminated, and no kill gate is wholly vacuous.
