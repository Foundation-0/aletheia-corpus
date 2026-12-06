# Blinded External Panel Verbatim Critiques — `HBRI` Pure-`Init` Lean `4.36.0` Formalization (`R2`)

- **Audit Round:** `HBRI` Pure-`Init` Lean `4.36.0` Formalization R2 (`2026-12-05T19:02Z`, `$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/hbri_lean4_r2_audit/PROMPT_BLIND_AUDIT.md` (`40` lines, `5,462` B, `sha256:75c8986380e92d894880e29144eded3c5fef872f1e6f5b9c4d0328c3375f7d68`, zero model/vendor/CLI/tier/host-path/tracking tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/hbri_lean4_r2_audit/pkg/` (`7` read-only `0444`/`0555` files: `HBRIIntertwiner.lean` `f8be7df1`, `VerifyAxioms.lean` `a3e67952`, `check_axioms_strict.py` `43636d5a`, `lakefile.toml` `ff609ea1`, `lake-manifest.json` `45adf13f`, `lean-toolchain` `582a63f8`, and blinded `CLAIMS_SUMMARY.md` `sha256:1ba461082dfe2dc4e4bf8b9c9ee70c9e4fa43b4c8344fa2a54c0ffff4f575f61`, deleted + `rmdir`'d post-verdict -> `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`, `rc=0`, `209.2s`, `25,449` B / `359L` log `sha256:8b9e028bdd06a5395ba685ec171fe65bde0e910693445f2a155d3dc2ff95aea8`, `homing=CONVERGING p_fail=0.12 score=+0.76` -> **`REVISE_LEAN`** `P0: 0 | P1: 3 | P2: 8`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `rc=0`, `72.9s`, `5` assistant turns, `22` RO `file_system.read_file` tool calls / `0` other tools, `461,399` B JSON log `sha256:6bad264f4a2fc705ac511d53fc46332ff624b9b5bff06f5ebc7c0e0b81ff04be`, extracted `5,261` B / `31L` critique `sha256:b6f8fcdf7a2405abd264fd83bf2ea3b83c8fcddab7ef9e801d85a26f7287221f`, `homing=CONVERGING p_fail=0.12 score=+0.75` -> **`PASS`** `P0: 0 | P1: 0 | P2: 2`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
VERDICT: REVISE_LEAN

SCOPE NOTE
Read-only static inspection. I used `read_file` only (no shell, no `lake`, no `python3`), reading all 6,814 lines of `pkg/HBRIIntertwiner.lean`, all 487 lines of `pkg/check_axioms_strict.py`, all 362 lines of `pkg/VerifyAxioms.lean`, and the three build/meta files. No proof was re-elaborated and no numeric claim was re-run through the kernel; conclusions about compilation, `0 warnings`, `353/353` and `leanchecker --fresh` are therefore judgements about *mechanism*, corroborated by hand-arithmetic spot checks (documented below), not by execution.

No P0 (unsoundness / vacuity / circularity) was found. Three P1 claim-vs-formalization gaps and eight P2 precision/hardening gaps remain, hence REVISE_LEAN rather than PASS.

=====================================================================
1. PRIOR-CLOSURE VERIFICATION TABLE
=====================================================================

Defect  | Verdict | Inspected evidence
---------|---------|---------------------------------------------------------
P0-1     | CLOSED  | `ccaOperator` L2215-2224 is built only from `ccaWhitenedCrossCov`
(alias    |         | (L2218), `G_A` (L2220-2222), `H_B` (L2223); its signature has no
removed)  |         | `PiReadB`/`OmegaB` parameter and it never calls `hbriOperator`,
          |         | `hbriCoreGL`, or `hbriWhitenedCrossCov`. `hbriWhitenedCrossCov`
          |         | L2138-2141 projects `ZB` through `PiReadB` at L2141;
          |         | `hbriOperator` L2203-2210 applies `PiReadB` on input (L2206) and
          |         | output (L2209). The two paths are genuinely independent.
P1-1     | CLOSED  | `IsReadProjectorOf` L2160-2164 (symm/idem/absorbR/absorbL);
(read-    |         | `CertifiedWhitening` L2168-2174 (`M·M = activeGramian`, both
projector |         | inverse laws, symmetry); `CertifiedCanonicalSVD` L2178-2184
/ whitening|        | (`Cw·V_r = U_r·diag rho`, `Cwᵀ·U_r = V_r·diag rho`, rho>0,
/ SVD)    |         | rho·rhoInv=1). Proofs are non-circular and consume the fields:
          |         | `T1_readProjector_absorbs_quadForm` L2238-2266 uses projSymm
          |         | L2248, absorbR L2250, absorbL L2252; `T1_certifiedWhitening_
          |         | unit_gramian` L2270-2296 uses sqEqGram/invMul/mulInv/invSymm
          |         | (L2290-2295); `T1_canonicalSVD_couples_polar_and_diag`
          |         | L2355-2374 derives `Cw V D⁻¹ Vᵀ = U Vᵀ`; `T1_hbriCoreGL_eq_
          |         | factoredCoreGL` L2376-2384 transports it. No uncoupled matrix,
          |         | no vacuous premise: all six fields are individually used.
          |         | Residual gap: certificate never inhabited (finding P1-A).
P1-2     | CLOSED  | `T1_subspaceCoords_gauge_invariant` L2403-2416,
(gauge /  |         | `T1_activeGramian_gauge_invariant` L2419-2425, `T1_whitenedCross
donor)    |         | Cov_gauge_invariant` L2429-2444, `T1_hbriWhitenedCrossCov_gauge_
          |         | invariant` L2446-2470, `T1_hbriOperator_gauge_equivariant`
          |         | L2475-2529, `T1_hbriTransport_gauge_covariant` L2532-2563,
          |         | `T1_hbriFrobResidual_gauge_invariant` L2567-2591,
          |         | `T1_hbriReadQuadResidual_gauge_invariant` L2596-2645.
          |         | Donor: `T1_donor_orthogonal_outlier_invariance` L2653-2775 —
          |         | orthogonality `P_AᵀΔA = 0` (L2657) is genuinely consumed in the
          |         | cross-term kill at L2710-2721; Pythagorean split L2697-2741;
          |         | strict `<` at L2742-2774 (uses `qLt_zero_iff` on
          |         | `||ΔA||² > 0`, not `T - T = 0`).
P1-3     | CLOSED  | `T1_hbri_eq_cca_full_read_support` L2827-2896 is non-trivial:
(CCA≡HBRI |         | `hReadData` drives the cross-covariance equality (L2855 inside
non-      |         | `hcw1`), `hReadBasis` drives `Pi·P_B = P_B` for the operator
trivially)|         | equality (L2869), and `hReadProj.projIdem` drives the read-null
          |         | quadratic identity (L2884) — three distinct hypotheses, none
          |         | discharged by `rfl` or `T - T`. `T1_hbri_eq_cca_omega_eye`
          |         | L2901-2934 does real work from `hFullRead`: it *constructs*
          |         | `IsReadProjectorOf dB OmegaB OmegaB` (L2921-2926) and derives
          |         | data/basis absorption (L2927-2930), then delegates.
          |         | `hbriInner_eq_ccaFactorization` L2779-2821 correctly
          |         | reassociates `P_B Σ^{1/2} Cw D⁻¹ Vᵀ Σ^{-1/2} P_Aᵀ` into
          |         | `H_B · G_A`; I re-derived both factorizations by hand and they
          |         | agree, so this is a real CCA derivation, not an alias.
P1-4     | CLOSED  | `T1_read_null_nuisance_cca_collapse_vs_hbri_recovery` L4061-4386:
(2r       |         | `¬(Omega = I)` proved at L4095-4104 by evaluating entry (r,r);
separation|         | `CwHBRI = Omega·CwCCA` proved at L4154-4236 (needs the
/ read-   |         | diagonal-commutation lemma L4168-4211, genuinely proved);
null)     |         | `||T_hbri − T_cca||² = 2r` L4301-4323; `Omega·T_cca = 0`
          |         | L4333-4347; `Omega·T_hbri = Omega` L4348-4349; read-projected
          |         | `||·||² = r` L4350-4378. `¬qmatEq T_hbri T_cca` derived from
          |         | strict positivity (L4386 + `qmatNe_of_frobSq_pos` L2075).
P2-1     | CLOSED  | `topRBasis` L3326-3331 is a genuine computed selector:
(selector)|         | `countStrictlyGreater` L3312-3313, `topRChannelMask` L3316-3319,
          |         | `topRIndices` L3321-3322 via `filterRangeAux`. No hardcoded
          |         | `[0,1]`/`[2,3]`: `topRSelection_firstBlock` L3392-3453 and
          |         | `_secondBlock` L3458-3519 derive the index list, the `idxGet`
          |         | map, and the basis equality purely from `hDom` (L3393/L3459).
          |         | Concrete selections `= [0,1]` / `= [2,3]` are computed
          |         | (L4506-4507, L4644-4645), not assumed.
P2-2     | CLOSED  | `T1_parametric_2r_canonical_vs_varpca_separation` L3715-4047:
(2r vs    |         | selection instantiated at L3769-3777, core collapse at
varPCA)   |         | L3794-3811, varPCA collapse at L3882-4032 (uses `hStdDom`
          |         | via `qLt_sq_of_pos_lt` L3853-3857 to force the high-variance
          |         | block), `||T_varPCA − T_cca||² = 2r` at L4034 via
          |         | `secondBlockProj_sub_firstBlockProj_frobSq` L3675-3704.
P2-3     | CLOSED  | `T1_omega_i4_r2_hadamard16_witness` L4487-4625: Gramians,
(Ω = I    |         | `Σ^{1/2}Σ^{1/2} = Σ`, `Σ^{1/2}Σ^{-1/2} = I`, unit whitened
H_16)     |         | Gramians (L4502-4503 via `T1_certifiedWhitening_unit_gramian`),
          |         | `Cw = diag(1,15/17,4/5,3/5)`, both index lists, six strict
          |         | inequalities, and the 0 / 4 Frobenius values. I re-derived the
          |         | data by hand: `H_16` rows are orthogonal of norm 16, channel
          |         | scales (1,2,10,20) give σ² = (1,4,100,400), and the mixing
          |         | coefficients (15/17,8/17), (4/5,3/5), (3/5,4/5) are unit-norm,
          |         | reproducing exactly rho = (1,15/17,4/5,3/5). Numbers are real.
P2-4     | CLOSED  | `T1_omega_rank2_r2_hadamard16_separation_witness` L4633-4711:
(Ω ≠ I    |         | `||Omega − I||² = 2`, `¬(Omega = I)`, `Cw_CCA = diag(15/17,
H_16)     |         | 4/5, 1, 12/13)`, `Cw_HBRI = diag(15/17,4/5,0,0)`, index lists
          |         | `[2,3]` vs `[0,1]`, `||T_hbri − T_cca||² = 4 = 2r > 0`,
          |         | `Omega·T_cca = 0`, `Omega·T_hbri = Omega`, read-projected
          |         | `= 2`. Hand check: correlations order 4/5 < 15/17 < 12/13 < 1
          |         | (68/85 < 75/85, 195/221 < 204/221) so top-2 is indeed {2,3},
          |         | and after projection {0,1}. Genuine, not hypothesis-shaped.
P2-5     | CLOSED  | `T3_plane_chain_loop_telescopes` L6637-6675: proved from
(3-plane  |         | associativity plus only `EBᵀEB = I` and `ECᵀEC = I` (no `EA`
loop)     |         | hypothesis — the correct minimal set). Witness L6745-6812:
          |         | three orthonormal bases (L6677-6693), three polar
          |         | certificates (L6761-6778), `RLoop2D` L6724 = L6726-6729,
          |         | `||Loop − Pi_A||² = 8/325`, `||ProjLoop − Pi_A||² =
          |         | 1081517/3570125`. I recomputed `R_AC·R_CB·R_BA` by hand =
          |         | [[323,36],[−36,323]]/325 and then `||EA(R−I)EAᵀ||² =
          |         | 2600/105625 = 8/325` exactly. Non-circular: the R's are
          |         | defined independently (L6703-6716) and certified against the
          |         | actual overlaps by computation.
P2-6     | CLOSED  | `check_axioms_strict.py`: purity denylist L48-81; comment/string
(fail-    |         | stripper L131-203 (nested block comments, escapes, unclosed
closed    |         | detection); `frac` denominator L95-97 + L220-224; namespace-stack
verifier) |         | and 1-to-1 ordered extraction L206-261; `VerifyAxioms` admits only
          |         | `import` + `#print axioms` L264-298; set + ordered equality
          |         | L339-356; isolated `lake build` with rc/stderr/"warning:"/"error:"
          |         | gates L358-379; .olean artifact assertion L381-384; uncached
          |         | `lake env lean VerifyAxioms.lean` with exact line count and
          |         | literal per-line equality L391-420; concurrent `leanchecker
          |         | --fresh` with rc and error-text gates L422-447. No bypass to a
          |         | false PASS found except the lexical gaps in P2-A..P2-E below,
          |         | all of which are backstopped by the L413-420 string gate.
P2-7     | CLOSED  | `VerifyAxioms.lean` arithmetic is exact: L4-224 = 221 HBRICore,
(353/353) |         | L227-285 = 59 Balanced, L288-330 = 43 CSR, L333-362 = 30
          |         | Bottleneck; sum 353; line budget 1 import + 353 queries + 4
          |         | section comments + 4 blanks = 362 = file length. Order matches
          |         | source order at every boundary I sampled (e.g. `qDen_mulDenPred`
          |         | last-before-`int_mul_four_swap`, `memListNat_iff_memListNatBool`
          |         | first in Family 2 at 4763, `qmatFrobSq_left_isometry` last in
          |         | `HBRICore` at 1975).
P2-8     | CLOSED  | `iLe_antisymm` L849-851, `iLt_trichotomy` L853-878,
(refine-  |         | `iLe_total` L880-888, `qLe_antisymm` L1355-1356,
ments)    |         | `qLt_trichotomy` L1358-1359, `qLt_asymm` L1361-1362,
          |         | `qLt_trans` L1364-1380, `qLt_sq_of_pos_lt` L1382-1402;
          |         | `qmatVec_eq_qmv` L1662-1667; `memListNat_iff_memListNatBool`
          |         | L4763-4780; `u = 0` interpolation conjuncts present at
          |         | L5724-5725 and proved by computation L5730; `T3_isometric_
          |         | subspace_roundtrip_zero_holonomy` L5803-5825 (genuine
          |         | strengthening: only `P_B`, `R_H` left-isometric, `r < dB`
          |         | allowed); `hubChainTransport_preserves` L5849-5863 weakened to
          |         | the transported vector (see P1-C caveat). `353` denominator
          |         | check: `1/49` for `||(6,3,2)||² = 49` and `1/1393` for
          |         | `||(36,9,4)||² = 1393` are correct. I also verified the
          |         | `19/21` linear spillover count by hand (exactly two untouched
          |         | keys are orthogonal to (6,3,2): (−2,6,−3) and (−3,2,6)),
          |         | and the `21/21` quadratic count (36u₀²+9u₁²+4u₂² > 0 always).

=====================================================================
2. NEW / REMAINING FINDINGS
=====================================================================

P0 — none.

P1-A (material gap) `HBRIIntertwiner.lean:2178-2184`, `2355-2384`, `2940-2952`
Mechanism: `CertifiedCanonicalSVD` is a hypothesis-only certificate that is
never inhabited anywhere in the package. Both consumers
(`T1_hbriCoreGL_eq_factoredCoreGL` L2376-2384 and
`T1_hbri_reduces_to_platos_key_isotropic` L2940-2980) are honest implications,
but no concrete `(Cw, U_r, V_r, rho, rhoInv)` is ever produced, and every
end-to-end witness (L4487-4711) bypasses the SVD layer via the diagonal
`Cw = diag rho` path. The "canonical SVD coupling" claim in
CLAIMS_SUMMARY.md:17 is therefore proven only conditionally and never
exercised; compatibility of `CertifiedCanonicalSVD` with the parallel
`CertifiedWhitening` hypotheses is asserted nowhere (it is satisfiable, so not
inconsistent — just undischarged).
Minimal fix: at the `Omega = I_4, r = 2` witness, set `U_r = V_r = qmatEye`,
`rho = rhoVec_i4`, `rhoInv s = qInv (rhoVec_i4 s)` and prove the six fields by
computation (`qmatEq_of_qmatEqBool rfl` for the two singular-vector laws,
`qLt_of_qLtBool`/`qEq_of_qEqBool` for `posCorr`/`invCancel`), then add
`CertifiedCanonicalSVD 4 4 2 cwCCA qmatEye qmatEye rhoVec_i4 rhoInv` as a
conjunct of L4487. Cost: O(20) lines, no new machinery.

P1-B (claim/formalization mismatch) `HBRIIntertwiner.lean:6620-6630`
Mechanism: the docstring and `T3_grassmannian_3plane_loop_witness` (L6739-6740)
advertise "Exact `SO(2)` Procrustes polar **optimality**", but
`IsCertified2DPolarFactor` only asserts (i) `RᵀR = I₂`, (ii) `det R = 1`,
(iii) `S := Rᵀ(E_YᵀE_X)` symmetric, (iv) `S₀₀ > 0` and `det S > 0`. That is a
correct SPD certificate (symmetric + positive diagonal + positive 2×2
determinant ⇒ positive definite), so the "merely symmetric?" concern is
answered: SPD *is* established, by computation, at L6765/6771/6777. But there
is no `IsProcrustesOptimal` predicate and no proof that
`∀ R' ∈ SO(2), tr(R'ᵀM) ≤ tr(RᵀM)`; the equivalence "`R ∈ SO(2)` and
`RᵀM` SPD ⇒ `R = argmax`" needs the 2×2 spectral theorem, which is not
formalized. Likewise `M = R·S` is only implicit (it follows from `R Rᵀ = I`,
itself unproven in-structure).
Minimal fix: either (a) rename the certificate/docstring to "certified SO(2)
polar factor (SPD `RᵀM`)" and strike "optimality/Procrustes", or (b) add
`IsProcrustesOptimal E_Y E_X R` and prove it for 2×2 via the explicit
eigen-decomposition of `S` (diagonalize a 2×2 symmetric matrix: `S = cI + d·J`
with `J` skew, then the trace inequality is one algebraic step).

P1-C (near-vacuous premise, disclosed but oversold) `HBRIIntertwiner.lean:5869-5884`
Mechanism: `T3_arbitrary_cycle_zero_holonomy` assumes
`hlegs : ∀ leg ∈ legs, T_{H←M}(T_{M←H} h₀) = h₀` at the very vector `h₀` that
is then transported, plus `T_{A←H} h₀ = z`. The conclusion is the composition
of identities; no dimension, rank, or isometry hypothesis contributes. The
header (L43-45) and CLAIMS_SUMMARY.md:21 present it as an "arbitrary
finite-length multi-space hub cycle cocycle induction", which overstates its
content. `hubChainTransport_preserves` L5849-5863 is the real (structural)
induction; `T3_isometric_subspace_roundtrip_zero_holonomy` L5803-5825 is the
version with genuine geometric content.
Minimal fix: keep as an auxiliary lemma but relabel it "conditional
fixed-coordinate cycle lemma", and either drop it from the headline bullet or
add a leg-level version that takes each leg's `T_{M←H}`/`T_{H←M}` to be
left-isometric rank-`r` factorizations (mirroring L5803-5825 per leg) so the
premise is not self-fulfilling.

P2-A (lexical bypass, backstopped) `check_axioms_strict.py:79-81`
Mechanism: the denylist regex has a trailing lookahead `(?![A-Za-z0-9_'])`, so
`sorryAx` (a real `Init` axiom: `sorryAx : ∀ {α}, Bool → α`) passes the purity
scan. It is still caught by the L413-420 exact-string gate (`#print axioms`
would emit `depends on axioms: [sorryAx]`), so no false PASS is reachable —
but the lexical layer is not what it claims.
Minimal fix: append `sorryAx` to `FORBIDDEN_HBRI_WORDS`, or change the
trailing guard to a word-boundary that treats a trailing capital as a hit.

P2-B (stripper edge case) `check_axioms_strict.py:131-203`
Mechanism: `strip_lean_comments_and_strings` handles line comments, nested
block comments, and string literals, but not character literals. A source
containing `'"'` (or `'/'`) would desynchronize the scanner and could hide
or fabricate tokens. No char literal exists in the current source, so this is
latent, not live.
Minimal fix: add a `ch == "'"` branch that consumes `'\''`-style escapes and
one closing quote, mirroring the string branch.

P2-C (`frac` regex gap) `check_axioms_strict.py:95-97`
Mechanism: the denominator group is a bare `([0-9]+)`, so `frac n (0)`,
`frac n (1-1)`, and `frac n d` are never checked for positivity; only
unparenthesized literals are. Since `frac n d = ⟨n, d-1⟩`, `d = 0` silently
means `/1`, i.e. a mislabeled-but-sound value — a precision hole, not a
soundness one.
Minimal fix: also match `\(\s*([0-9]+)\s*\)` in the denominator position, and
reject any `frac` whose denominator position is neither a literal nor a
parenthesized literal.

P2-D (trusted build config) `check_axioms_strict.py:307-310`
Mechanism: `lakefile.toml` is only checked for existence/regularity/UTF-8; no
schema assertion. A future `moreLeanArgs`, `leanOptions`, extra `[[lean_lib]]`
glob, or `[[require]]` would pass the static gate and be copied verbatim into
the temp build. The current 9-line file is benign (two libs, no deps), and
`lake-manifest.json`'s `"packages": []` is enforced (L325-327).
Minimal fix: parse `lakefile.toml` and assert exactly two `[[lean_lib]]`
entries with the expected names, and no `moreLeanArgs`/`moreServerArgs`/
`leanOptions`/`require` keys.

P2-E (coverage registry scope) `check_axioms_strict.py:83-85`, `48-77`
Mechanism: only `theorem` declarations are registered; `def … : Prop`,
`instance`, `abbrev`, and custom `macro`/`elab`/`syntax` commands are outside
both the 1-to-1 registry and the denylist. None of these can manufacture a
proof without an axiom (and would then be caught by L413-420), so this is
defense-in-depth erosion only.
Minimal fix: extend `_DECL_TOKEN_RE` to `(theorem|lemma|def|instance|abbrev)`
and require every `def` whose type contains `Prop` to be axiom-queried; add
`macro`, `elab`, `syntax`, `#eval` to the denylist.

P2-F (selector semantics) `HBRIIntertwiner.lean:3335-3342`, `3346-3353`
Mechanism: `ccaCanonicalTopR`/`hbriCanonicalTopR` rank channels by
`scores i := Cw i i` (the diagonal of the whitened cross-covariance). Those
entries equal the canonical correlations only when `Cw` is diagonal — which is
exactly the situation in every witness (L4504-4505, L4642-4643). The docstring
"canonical correlations for CCA/HBRI" is therefore accurate only relative to
the diagonal family; for a genuinely non-diagonal `Cw` this is a diagonal-score
heuristic, not an SVD top-`r` selection.
Minimal fix: state the restriction explicitly ("diagonal-score ranking; equals
canonical-correlation ranking when `Cw` is diagonal"), or add a lemma that for
diagonal `Cw` the diagonal equals the singular values.

P2-G (proof-term cost / audit reproducibility) `HBRIIntertwiner.lean:4487-4711`,
`4521-4536`, `4577-4581`, `6592-6612`
Mechanism: every concrete numeric claim is discharged by definitional
reduction — `@qmatEq_of_qmatEqBool 4 4 … rfl`, `qEq_of_qEqBool rfl`, `= 19 :=
rfl` — over 4×16 Hadamard data and 6×6 rationals with denominators up to
3570125. This is sound (`rfl` on `Bool` is kernel-computable and axiom-free),
but it makes the whole witness layer contingent on a successful elaboration and
expensive to re-check, and it is exactly the part a reader cannot verify without
running `lake`.
Minimal fix: none required for soundness; optionally add a comment recording
the closed-form reductions (`2600/105625 = 8/325`, `323/325` loop rotation) so
the numbers are auditable by hand without trusting the kernel replay.

P2-H (hygiene: internal round tagging inside `pkg/`) `CLAIMS_SUMMARY.md:1`, `11`
Mechanism: the deliverable claims "zero host paths or internal tracking IDs in
any file in `pkg/`". The Lean sources are clean on this axis (no host paths, no
`TODO`/`FIXME`/scratch notes, no tracking tags — I checked every comment block
while reading all 6,814 lines), but `CLAIMS_SUMMARY.md:1` carries "(`R2`)" and
line 11 carries "Summary of `R2` Closure Claims (Targeted Fixes Over Prior
Round)".
Minimal fix: retitle to "HBRI Intertwiner Package — Claims Summary" and drop
the round/prior-round references.

=====================================================================
3. VERIFIED STRENGTHS
=====================================================================

`HBRICore` (L63-1986) is a genuinely self-contained constructive kernel: `Nat`
order with explicit induction, a Grothendieck `ZPair` bridge that yields the
full commutative ordered integral-domain laws of `Int` (`int_add_assoc`
L451-462, `int_mul_assoc` L547-580, `int_mul_ne_zero` L627-655,
`iLe_antisymm` 849, `iLt_trichotomy` 853), strictly-positive-denominator
`RatQ` with real ordered-field algebra (`qEq_trans` L1034, `qMul_add` L1180,
`qMul_inv_cancel` L1228, `qLt_sq_of_pos_lt` L1382), and a parametric `QMat`
calculus with the summation toolkit (`qSum_swap` 1735, `qSum_delta_right` 1743,
`qmatMul_assoc` 1841, `qmv_mul` 1859, `qmatMul_eye_left/right` 1883/1888) plus
left-isometry inner-product and Frobenius invariance (1957-1984). Every proof is
by induction/rewriting over `Init` only; no `Decidable`, no well-founded
recursion, no `Classical`.

Family 1 is the strongest part of the package. The CCA/HBRI split is real: two
independent operator constructions (L2215-2224 vs L2203-2210) with a genuine
equivalence under full read support (L2827-2896) and a genuine, computed
separation under partial observability (L4061-4386, L4633-4711). The whitening
and read-projector certificates are structurally honest (every field is
consumed; `M²=Σ` forces the Gramian PSD, so `CertifiedWhitening` is satisfiable
but not vacuous), and the two Hadamard witnesses are genuinely numerical — I
independently reproduced `σ² = (1,4,100,400)`, `rho = (1,15/17,4/5,3/5)`,
`rho_nuis = (15/17,4/5,1,12/13)`, the `[0,1]` vs `[2,3]` selections, the
`2r = 4` separation, and the `Ω·T_CCA = 0` / `Ω·T_HBRI = Ω` read-null pair from
the raw `H_16` data. `T1_parametric_2r` carries real content: the varPCA
divergence of exactly `2r` is forced by the strict marginal-scale hierarchy via
`qLt_sq_of_pos_lt`, not assumed.

Family 2 is sound end-to-end: CSR validity is inductive over the builder
(`buildCSRPrefix_decomp` L5102-5152 is the key invariant, with exact readback
`csrRowSlice_buildCSRFromRows` L5155-5170), 1-hop equals dense adjacency
(L4990), 2-hop Gustavson equals iterated sparse and dense product (L5012-5034),
COW edits preserve `ValidCSR` while sharing untouched relations by `=` (L5188),
1-hop non-interference is universal and bit-exact (L5316-5356), and 2-hop
non-interference is correctly conditional on the intermediate support avoiding
the edit (L5372-5414). The dense obstruction is a correct closed form: the
spillover law `((φe·φu)/(‖φe‖²+λ))²‖δ‖²` (L5513-5559) is derived, not assumed,
and the spanning-key impossibility (L5565-5592) is a genuine argument. The `V24`
witness checks out by hand: `1/49` and `1/1393` are the right reciprocals,
exactly two of the 21 untouched linear keys are orthogonal to `(6,3,2)` giving
`19/21`, and the quadratic feature makes all `21/21` strictly positive.

Family 3 contains the package's deepest theorem:
`T3_exists_nonzero_int_kernel` (L6079-6200) is a real fraction-free elimination
proof — I checked the Schur-complement step (`a·A[i+1,skip j] − A[i+1,p]·A[0,skip j]`)
and the pivot-vector lift by hand, and it is correct, with strict structural
recursion on the row count and no `WellFounded`. The denominator-clearing lift
`clearRowToInt`/`findRatKernel` (L6261-6267) is also correct: multiplying each
column by `∏_{s≠j} d_s` makes `D·(T v) = A_int·v` with `D > 0`, and
`T3_exists_nonzero_rat_kernel` (L6281-6342) uses exactly that identity. Hence
`T3_bottleneck_rank_deficiency_obstruction` (L6349-6396) is a genuine
dimension-counting obstruction: for *every* `d_hub < d_true` and *every* pair of
hub maps, a computable nonzero kernel vector with `holonomySq = ‖v‖² > 0`. The
embedded-subspace version (L6439-6494) is likewise sound, using
`L_S P_S = I` to transfer nonvanishing. The `6→4→6` witness is arithmetically
correct — I verified `T_{B←H}T_{H←B} = P_B P_Bᵀ` with Frobenius defect `2` and
that the 2D chain reduces to `P_C R₁ P_Aᵀ` so the held-out batch residual is
exactly `0` — and the 3-plane loop is correct both combinatorially (telescoping
with only `EBᵀEB = ECᵀEC = I`) and numerically (`R_AC R_CB R_BA = [[323,36],[−36,323]]/325`,
`‖Loop − Π_A‖² = 8/325`). Finally, the axiom/coverage gate is structurally the
right shape: a lexical purity layer, an ordered 1-to-1 theorem registry with a
362-line/353-query exactness that I confirmed arithmetically, a warnings-clean
isolated build, a literal per-line `#print axioms` string gate, and an
independent `leanchecker --fresh` replay — with the `#print axioms` string gate
as the layer that actually makes the "zero axioms" claim unfalsifiable from
inside the source.

session_id: local-2e162daacc6164010beac4b6ff382d209af01bda30d528e1666611820d318fdf
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All files fully inspected (all 6,814 lines of `HBRIIntertwiner.lean` across 14 slices, all 487 lines of `check_axioms_strict.py`, all 362 lines of `VerifyAxioms.lean`, plus the three config files).

VERDICT: PASS

**Scope Note:** Read-only static inspection via `read_file` only; no `lake`, `python3`, shell, or write tools were invoked. Findings below are from line-by-line reading, not execution.

## 1. Prior-Closure Verification Table

| Closure | Status | Inspected lines |
|---|---|---|
| P0-1 (fail-closed verifier) | Verified: lexer strips nested block comments, line comments, escaped string literals (fails on unclosed); forbidden-token regex boundary-guarded (`(?<![A-Za-z0-9_'.])…(?![A-Za-z0-9_'])`); rejects bare `section`/`end`, duplicate/unclosed namespaces, non-positive literal `frac` denominators; strict ordered 1-to-1 theorem↔`#print axioms` match; temp-dir isolated `lake build` with warning/stderr rejection; uncached `lean` run with exact per-line `'…' does not depend on any axioms` match; `leanchecker --fresh` RC=0 on both modules; all failures via `_fail` → `SystemExit(1)` | `check_axioms_strict.py:44-487` |
| P1-1 (independent CCA vs HBRI) | Verified: `ccaOperator`/`ccaWhitenedCrossCov`/`ccaWhitenedCrossCovAB` built from `(ZA,ZB)` with no `PiReadB`/`OmegaB`; `hbriOperator`/`hbriWhitenedCrossCov` project `ZB` through `PiReadB` | `HBRIIntertwiner.lean:2236-2300` |
| P1-2 (equivalence consumes hypotheses) | Verified: `T1_hbri_eq_cca_full_read_support` genuinely uses `hReadData` (Cw equality), `hReadBasis` (outer-map absorption), `hReadProj.projIdem` (Π²=Π in the quad-residual conjunct) — not `rfl`/`T−T=0`; `T1_hbri_eq_cca_omega_eye` builds `IsReadProjectorOf` from `hFullRead` and delegates | `L2827-2933` |
| P1-3 (2r separation witness) | Verified: `T1_read_null_nuisance_cca_collapse_vs_hbri_recovery` derives `||T_hbri−T_cca||_F² = 2r`, `ΩT_cca == 0`, `ΩT_hbri == Ω`, readout gap `= r > 0`; concrete `T1_omega_rank2_r2_hadamard16_separation_witness` gives `qOfInt 4 = 2r` with `r=2` | `L4118-4330`, `L4643-4713` |
| P1-4 (whitening/SVD structures) | Verified: `IsReadProjectorOf`, `CertifiedWhitening` (isometry + symmetry + `M²=Σ` + two-sided inverse), `CertifiedCanonicalSVD` (isometries, both SVD legs, positive correlations, `rho·rhoInv=1`); `T1_hbriCoreGL_eq_factoredCoreGL` proved via `T1_canonicalSVD_couples_polar_and_diag`; no circularity found | `L2302-2385` |
| P2-1..8 (selector, CSR, holonomy, refinements) | Verified: `topRSelection_firstBlock`/`secondBlock` derive `[0..r-1]`/`[r..2r-1]` purely from strict score dominance `hDom` via `countRangeAux`/`filterRangeAux` — no hardcoded indices; `memListNat_iff_memListNatBool`, `qmatVec_eq_qmv`, `T2_csr_0_of_21_vs_dense_spillover_witness` with `u=0` interpolation conjuncts (`patchLinWitness * v24Vec 0 == delta1Witness`, `patchQuadWitness * phi0Witness == delta1Witness`), `T3_isometric_subspace_roundtrip_zero_holonomy`, `hubChainTransport_preserves`, `iLe_antisymm`/`iLt_trichotomy`/`qLe_antisymm`/`qLt_trichotomy` all present and non-vacuous | `L3265-3420`, `L1697-1703`, `L5594-5733`, `L5800-5830`, `L820-870` |

## 2. New Findings

None at P0 or P1. Two non-blocking P2 notes:

- **P2** `HBRIIntertwiner.lean:4388-4713, 6496-6613, 6614-6814`: all concrete numeric witnesses (H₁₆, V24, 6→4→6, Grassmannian `8/325`, `1081517/3570125`) are discharged by closed boolean computation (`rfl` / `qEq_of_qEqBool rfl`). Sound in pure-`Init`, but these conjuncts rest entirely on kernel reduction; mitigated by the verifier's `leanchecker --fresh` replay gate. No fix required.
- **P2** `check_axioms_strict.py:95-97`: `_FRAC_DEN_LITERAL_RE` only validates literal numeric denominators; computed denominators would evade it. All current `frac` calls use literals, so coverage is complete in practice. Optional hardening: also scan `qDen`/`denPred` constructions.

## 3. Verified Mathematical Strengths

- `HBRICore` (L44-1986): fully constructive `Nat`→Grothendieck-`Int`→exact `RatQ` ordered-field kernel with antisymmetry/trichotomy/totality, plus parametric `QVec`/`QMat` algebra (associativity, transpose duality, left-isometry inner-product/Frobenius invariance, boolean-equality soundness) — all proved without `decide`/`simp`/`omega`.
- Family 1: genuine read-projector/whitening/SVD certification chain; CCA provably independent of `Omega_B`; equivalence only under real full-read hypotheses; strict `2r>0` separation otherwise; score-driven `topRBasis` with no hardcoded bases.
- Family 2: parametric CSR↔dense 1-hop/2-hop soundness, COW edit validity + universal zero-spillover, exact rank-1/ridge spillover law, concrete `0/21` vs `19/21`/`21/21` V24 witness with `u=0` interpolation.
- Family 3: hub-cycle cocycle zero-holonomy laws, constructive fraction-free Gaussian kernel (`findIntKernel`/`findRatKernel`) giving `holonomySq = ||v||² > 0` for all `d_hub < d_true`, and a genuine `SO(2)` Procrustes polar chain (`R^T R=I`, `det=1`, `S` symmetric with `S₀₀>0`, `det S>0`) producing the nonzero Grassmannian loop `8/325`.
- Hygiene: zero imports in `HBRIIntertwiner.lean`, `"packages": []`, toolchain `lean4:v4.36.0`, no `sorry`/`axiom`/`decide`/`native_decide`/`Float`/host paths observed in any file.
~~~~
