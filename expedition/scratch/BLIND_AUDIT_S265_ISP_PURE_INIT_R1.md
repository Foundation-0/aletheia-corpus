# Independent Adversarial Audit — ISPPureInit (Pure-`Init` Lean 4.36.0)

## 1. Per-File Coverage Confirmation

All 14 files read in full via `read_file` slices (≤450 lines), plus targeted `muse.search` cross-checks. No execution, no writes.

| File | Lines read |
|---|---|
| [README.md](snap/README.md:1) | 1–41 |
| [STAGE1_REPORT.md](snap/STAGE1_REPORT.md:1) | 1–52 |
| [STAGE1_VERDICT.json](snap/STAGE1_VERDICT.json:1) | 1–171 |
| [LICENSE](snap/LICENSE:1) | 1–201 |
| [lean-toolchain](snap/lean/lean-toolchain:1), [lakefile.toml](snap/lean/lakefile.toml:1), [lake-manifest.json](snap/lean/lake-manifest.json:1), [ISPPureInit.lean](snap/lean/ISPPureInit.lean:1) | 1, 1–9, 1–6, 1–33 |
| [RatQ.lean](snap/lean/ISPPureInit/RatQ.lean:1) | 1–450, 451–900, 901–1250, 1251–1655 |
| [InvariantSubspaceLattice.lean](snap/lean/ISPPureInit/InvariantSubspaceLattice.lean:1) | 1–450, 451–900, 901–960 |
| [CyclicKrylovObstruction.lean](snap/lean/ISPPureInit/CyclicKrylovObstruction.lean:1) | 1–450, 451–900, 901–1350, 1351–1800, 1801–1997 |
| [ShiftSequenceOperator.lean](snap/lean/ISPPureInit/ShiftSequenceOperator.lean:1) | 1–450, 451–900, 901–970 |
| [VerifyAxioms.lean](snap/lean/VerifyAxioms.lean:1) | 1–280, 281–542 |
| [verify_isp_pure_init.py](snap/verify_isp_pure_init.py:1) | 1–450, 451–900, 901–1350, 1351–1800, 1801–2250, 2251–2700, 2701–3004 |

Note: arithmetic axiom counts (`58+11+7+446=522`), file-scan count (12), and oracle spot values (`det=211/60`, `13/36=1/4+1/9`) were verified by hand from source text; live Lean/Python execution was prohibited, so `RC=0`/906-constant claims in [STAGE1_VERDICT.json](snap/STAGE1_VERDICT.json:117) are *unconfirmed by execution* and assessed by code inspection only.

## 2. Severity Summary & Verdict

**OVERALL VERDICT: NEEDS-FIX** — **P0: 0 | P1: 1 | P2: 6**

No mathematical unsoundness, vacuity, or scope overclaim was found in the Lean library. The single P1 is a verifier-hardening gap (modifier-prefixed declarations evade static capture), mitigated today by the live full-environment axiom audit but blocking as a stated 1-to-1 guarantee.

## 3. Detailed Findings

### P0 — Critical / Unsound

None.

Key negative results, verified by inspection: `PreRat.eqv`/`inv`/`le`/`lt` respect the quotient ([RatQ.lean](snap/lean/ISPPureInit/RatQ.lean:174), [RatQ.lean](snap/lean/ISPPureInit/RatQ.lean:695) `mul_inv_cancel` requires `x ≠ 0`); `rotMat2_irreducible_over_Q` quantifies over *all* `U : Subspace 2` ([InvariantSubspaceLattice.lean](snap/lean/ISPPureInit/InvariantSubspaceLattice.lean:815)); `jordan3_unichain_no_fifth_subspace` quantifies over *all* `U : Subspace 3` ([CyclicKrylovObstruction.lean](snap/lean/ISPPureInit/CyclicKrylovObstruction.lean:1733)); `diag3_eight_distinct_invariants` proves pairwise distinctness via `coordMaskSubspace_injective` ([CyclicKrylovObstruction.lean](snap/lean/ISPPureInit/CyclicKrylovObstruction.lean:1950)); block-triangular equivalence requires *both* `matMul P Pinv = matId` and `matMul Pinv P = matId` ([InvariantSubspaceLattice.lean](snap/lean/ISPPureInit/InvariantSubspaceLattice.lean:695)); zero `Float`/`Classical.choice`/`sorry`/`native_decide`/`axiom` outside comments (search-confirmed); `packages = []` ([lake-manifest.json](snap/lean/lake-manifest.json:3)).

### P1 — Major / Blocking

**P1-1. Modifier-prefixed declarations evade static capture, count gates, vacuity screen, and `VerifyAxioms.lean`.**
`DECL_HEAD_RE`/`DECL_ANY_HEAD_RE` anchor at column 0 on `(theorem|def|abbrev|structure|inductive|instance)` ([verify_isp_pure_init.py](snap/verify_isp_pure_init.py:864)), so `private theorem …`, `protected theorem …`, and `noncomputable def …` match neither regex and are silently skipped in `audit_lean_source_text` ([verify_isp_pure_init.py](snap/verify_isp_pure_init.py:936)). This is not hypothetical: 20 `private theorem` declarations exist and are excluded from the 522 count and from [VerifyAxioms.lean](snap/lean/VerifyAxioms.lean:1) — e.g. `int_mul_right_cancel` ([RatQ.lean](snap/lean/ISPPureInit/RatQ.lean:34)), `det2_ne_zero_of_surjective` ([CyclicKrylovObstruction.lean](snap/lean/ISPPureInit/CyclicKrylovObstruction.lean:240)), `finSum_shift_succ` ([ShiftSequenceOperator.lean](snap/lean/ISPPureInit/ShiftSequenceOperator.lean:458)). A future tamper `protected theorem cheat : True := trivial` would evade counts, `VACUOUS_SIG_PATTERNS`, and `#print axioms` while still passing static audit. Axiom hiding is currently prevented only by the *live* `FullEnvAudit` (`Lean.collectAxioms` over all module constants, [verify_isp_pure_init.py](snap/verify_isp_pure_init.py:1276)) plus global banned-token scans — defense-in-depth, not the stated static 1-to-1 guarantee. Search confirms no `protected`/`noncomputable`/`section` in current sources, so present soundness is unaffected.
*Minimal fix:* add `private`/`protected`/`noncomputable` to the banned-token or explicitly-parsed set: either fail closed on `^(private|protected|noncomputable)\s+(theorem|def|…)` unless allowlisted with mangled-name `#print axioms` entries, or extend `DECL_HEAD_RE` with an optional modifier group and include the 20 privates in counts/`VerifyAxioms.lean`. Add a T-control for `protected theorem`.

### P2 — Minor / Nit

**P2-1. Lexer edge forms unmodeled (fail-closed direction).** `lean_strip_comments_and_strings` handles nested `/- -/`, `--`, `r"…"`, `r#"…"#`, `ident!"{…}"`, short char literals, and guillemets ([verify_isp_pure_init.py](snap/verify_isp_pure_init.py:651)), but long char escapes (`'\u{…}'`, `'\x41'`, L771–779 only blanks 3–4-char forms) and interpolated `{{` literal-brace escapes are not modeled; mislexing leaves *more* text exposed to banned-token scans or raises unterminated errors, so no silent false-negative was constructed. *Fix:* extend char-literal branch to consume `\u{…}`/`\x…` escapes; document `{{` handling or ban it. Unicode decl names are otherwise safe: `DECL_HEAD_RE` at [verify_isp_pure_init.py](snap/verify_isp_pure_init.py:865) plus `DECL_ANY_HEAD_RE` fail-closed (`LEAN_UNPARSED_DECL`) covers `«…»`/subscript names; actual names (`RatQ.lift2`, `RatQ.indOn2`) are ASCII and present in [VerifyAxioms.lean](snap/lean/VerifyAxioms.lean:59).

**P2-2. Milestone pins are spot checks, not full coverage.** All 26 `MILESTONE_TYPE_PINS` strings match the corresponding Lean signatures ([verify_isp_pure_init.py](snap/verify_isp_pure_init.py:212)), but major claims lack pins: `seqDot_rightShift_leftShift` (adjoint), `rightShift_isometry`, `leftShift_no_nonzero_eigenvalue`, `block_diagonal_reducing_iff`, `noncyclic_2d_invariant_witness`. Existence is gated by `EXPECTED_CORE_THEOREMS` and axioms by `VerifyAxioms.lean`, so risk is signature-drift only. *Fix:* add pins for the five above.

**P2-3. Python AST audit theoretical gaps.** `audit_python_ast_source` correctly bans float/complex literals, `ast.Div`/`ast.Pow` incl. `AugAssign` `/=`/`**=`, bare `assert`, plain `open`, banned imports/attrs ([verify_isp_pure_init.py](snap/verify_isp_pure_init.py:1937)), but does not ban `NamedExpr`, `Fraction("1.5")` decimal-string construction, or cross-block shadowing in `_check_block_dup_defs` (fresh `seen` per block, L1911). Current source uses none of these (search: no walrus outside strings; all `Fraction(int,int)`). The folded-`getattr` check at L2000 is dead code, subsumed by the `Name` ban at L1980. *Fix:* ban `NamedExpr` and `Fraction` with non-`int` args, or document as out-of-scope.

**P2-4. Dead code in oracles/helpers.** `v_m` is assigned then immediately overwritten ([verify_isp_pure_init.py](snap/verify_isp_pure_init.py:1506)); `q_div`/`q_pow` ([verify_isp_pure_init.py](snap/verify_isp_pure_init.py:400)) are exercised only by negative control T17, never by the three oracles (which correctly use `Fraction` `+`/`*`/`-` only). No soundness impact. *Fix:* delete dead assignment; delete or use the helpers.

**P2-5. Header understates J₃ classification strength.** [CyclicKrylovObstruction.lean](snap/lean/ISPPureInit/CyclicKrylovObstruction.lean:17) L18 says “every finitely-generated … subspace”, while `jordan3_unichain_no_fifth_subspace` (L1733) proves the stronger all-subspaces statement and `jordan3_unichain_classification_fg` (L1782) is the fg corollary. README/verdict wording (“no 5th arbitrary subspace”) matches the strong theorem. *Fix:* change header to “every `J₃`-invariant subspace”.

**P2-6. `FullEnvAudit` relies on `env.constants.map₁`.** Generated audit code iterates `env.constants.map₁.toList` ([verify_isp_pure_init.py](snap/verify_isp_pure_init.py:1286)). If a future Lean version stages imported constants outside `map₁`, coverage would shrink — but `parse_full_env_audit_output` fails closed unless every public decl appears (`FULL_ENV_UNAUDITED_PUBLIC`, L1203), so this cannot silently pass. *Fix (optional):* iterate `env.constants` via the stable `SMap` fold API.

Verified sound with no finding: `_open_dir_chain`/`safe_write_lf_utf8` fd cleanup and `O_EXCL` temp handling (L431/L521), `strict_json_loads`/`strict_json_eq` bool-vs-int strictness (L578/L624), `--static-lean --generate` and `--require-expedition-anchors` fail-closed paths (L2978, T26 L2907), standalone internal-ID scan (L2162; expedition filenames in [STAGE1_VERDICT.json](snap/STAGE1_VERDICT.json:6) are expedition-mode artifacts, correctly regenerated away in standalone mode per [README.md](snap/README.md:36)), all 30 controls genuinely exercise their claimed failure modes with exact error codes, and all three exact-ℚ oracles use only `int`/`Fraction`.

## 4. Module-by-Module Soundness & Scope Matrix

| Module | Sound | Non-vacuous | Non-tautologous | Finite / `c₀₀(ℚ)` scope |
|---|---|---|---|---|
| `RatQ` | Yes — quotient field, order, `finSum`, `Vec`/`Mat` laws verified line-by-line | Yes — `inv` at 0 guarded by `x≠0` hypotheses | Yes — `rfl` lemmas are definitional (`pow`, `matTrans_invol`) | Yes — `Fin n → RatQ` only |
| `InvariantSubspaceLattice` | Yes — `Lat(T)` closure, commutant, splitting `Z²±XZ`, both-inverse block iff | Yes — `lomonosov_nontrivial…` hypotheses satisfiable (oracle witness) | Yes | Yes |
| `CyclicKrylovObstruction` | Yes — 2D/3D CH + `det≠0` dichotomies, cross-product witnesses, companion CH | Yes — all-subspace J₃ unichain + no-complement; 8 distinct `diag3` | Yes — `diagMat_normal` content is symmetry, independently oracle-checked | Yes |
| `ShiftSequenceOperator` | Yes — `SeqQ` quotient, adjoint/isometry, `[L,R]=P₀`, tail chain | Yes — eigenvalue obstructions use finite-support descent; `ker L = span{e₀}` exact | Yes | Yes — explicitly no ℓ² claim ([ShiftSequenceOperator.lean](snap/lean/ISPPureInit/ShiftSequenceOperator.lean:24)) |
| `VerifyAxioms.lean` | Yes for 522 *public* decls; 20 privates excluded (P1-1) | — | — | Yes |
| `verify_isp_pure_init.py` | Yes modulo P1-1/P2-1..6; FS/JSON/AST/oracles/controls sound | Yes — oracles assert non-zero dets/residuals | Yes — no oracle tautologies found | Yes |
| `README.md` / `STAGE1_*` | Parity confirmed: counts 522/356, per-module 253/173, 92/66, 68/47, 109/70, oracle values, gate scopes all match source | — | — | Yes — Law-4 disclosure matches all theorem statements |

**Bottom line:** the mathematics is sound, non-vacuous, and strictly within constructive finite-dimensional `Vec n`/`Mat m n` over `RatQ` and `c₀₀(ℚ)`, with zero ℓ²/Banach/FTA overclaim. Fix P1-1 (parse or ban decl modifiers) to restore the static 1-to-1 guarantee; P2 items are hardening and documentation nits.
