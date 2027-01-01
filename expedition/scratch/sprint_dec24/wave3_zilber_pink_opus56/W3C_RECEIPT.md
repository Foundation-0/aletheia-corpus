# Verification Receipt: Effective Multiplicative Unlikely Intersections & Skolem Bridge

This receipt records the standalone Lean 4.37.1 compilation, fresh kernel replay, axiom inventory, 3-mode Python isolation parity digests, and planted negative-control kills for [ZilberPinkUnlikelyIntersectionBridge.lean](ZilberPinkUnlikelyIntersectionBridge.lean) and its companion deliverables listed in [SHA256SUMS.txt](SHA256SUMS.txt).

## 1. Deliverable Inventory and Code Digests

| Deliverable | Size / Scope | SHA-256 Digest (or Manifest Reference) | Status |
| :--- | :--- | :--- | :--- |
| [ZilberPinkUnlikelyIntersectionBridge.lean](ZilberPinkUnlikelyIntersectionBridge.lean) | 4,274 lines, `import Std` only, 154 theorems | `4bcbe9befbe90725f496e81fbbdc9a070a31cb86b082034887378c0cf04baaff` | `RC=0` (0 warnings) |
| [verify_zilber_pink_bridge.py](verify_zilber_pink_bridge.py) | `Fraction` + integer HNF/valuation (2,739 checks, 12 kills) | `dd936e1f8c3532e5d355eaf24b47d42bca14facdf16cc6eca4464025a4a3d80c` | 3-mode byte-identical `RC=0` |
| [verify_zilber_pink_bridge_independent.py](verify_zilber_pink_bridge_independent.py) | Zero-shared-code `QRat`/`DVRUnit` (423 checks, 14 kills) | `73ea087c6e1b7fe362f40d8a5164545ac5e9a9cfa0cb0e11c21ed7bf42040386` | 3-mode byte-identical `RC=0` |
| [ZILBER_PINK_BRIDGE_MONOGRAPH.md](ZILBER_PINK_BRIDGE_MONOGRAPH.md) | Mathematical monograph and scope boundary | Recorded in [SHA256SUMS.txt](SHA256SUMS.txt) | `apros --dupes --strict` PASS |
| [FINDINGS.md](FINDINGS.md) | 15-line executive mathematical summary | `3a24d3672988bbdebcd74d53f31c7eb700e17511bfc432e14ee19b3f224ee522` | `apros --dupes --strict` PASS |

## 2. Lean 4.37.1 Compilation and Fresh Kernel Replay (`RC=0`)

Both `lean -o` and `leanchecker --fresh` were executed under the host resource guard (`--pool lean --min-mem-gib 10 --timeout-seconds 240`), returning exit code `0` with empty stdout and empty stderr (zero errors, zero warnings), after which `/tmp/w3c_lean` was deleted.

```text
$ mkdir -p /tmp/w3c_lean
$ python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- "$HOME/.elan/bin/lean" -o /tmp/w3c_lean/ZilberPinkUnlikelyIntersectionBridge.olean ZilberPinkUnlikelyIntersectionBridge.lean
[stdout: empty | stderr: empty | RC=0 | duration: 22s]

$ python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- env LEAN_PATH=/tmp/w3c_lean "$HOME/.local/bin/leanchecker" --fresh ZilberPinkUnlikelyIntersectionBridge
[stdout: empty | stderr: empty | RC=0 | duration: 67s]

$ rm -rf /tmp/w3c_lean
```

Static source hygiene checks on `ZilberPinkUnlikelyIntersectionBridge.lean` verified zero code occurrences of `sorry`, `admit`, `axiom`, or `native_decide`, zero Mathlib imports (`import Std` is the sole import), zero em or en dashes, and zero local filesystem paths.

## 3. Verbatim `#print axioms` Inventory Across Pillars I–IV

Running `#print axioms` against the compiled environment across all 31 flagship theorems in Pillars I–IV confirmed sole reliance on Lean's three standard kernel foundations (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorryAx`:

```text
'ZilberPinkUnlikelyIntersectionBridge.dotVec_abs_le_l1_mul_linf' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.hnf_basis_linear_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.unimodular_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.anomalousRank2Unimodular' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.unlikelyExcess_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.nonempty_atypical_of_unlikely_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.anomalous_surface_gm3_infinite_atypical_subtori' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.anomalous_curve_gm3_voa_necessity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.line_gm2_open_anomalous_and_torsion_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.multiplicative_relation_of_valuation_and_sign_orthog' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.multiplicative_relation_height_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.minkowski_pigeonhole_short_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.minkowski_pigeonhole_signed_short_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.levi_ben_gerson_three_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.levi_ben_gerson_two_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.coprime_sunit23_nat_triples' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.sunit23_signed_unit_equation_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.no_rank2_relations_of_valuation_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.curveC6_sunit23_unlikely_intersections_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.ExpPolyRecurrence.skolem_zero_iff_torus_hyperplane' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.ExpPolyRecurrence.nondegenerate_iff_no_diagonal_torsion_coset' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.skolem_three_term_iff_sunit_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.skolem_degenerate_torsion_coset_infinite_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.skolem_nondegenerate_two_term_unique_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.skolem_two_term_padic_valuation_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.skolem_order3_sunit23_complete_certification' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.zp_p124_bidirectional_morphism' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.zp_p124_linear_height_trapping_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.zp_p124_quadratic_trapping_and_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.northcott_sunit_finiteness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZilberPinkUnlikelyIntersectionBridge.zp_three_way_boundary_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 4. Dual Exact Python Verifiers: 3-Mode Isolation Parity

AST audits on both Python scripts confirmed `0` floating-point constants, `0` `assert` nodes, and stdlib-only imports (`['__future__', 'fractions', 'hashlib', 'sys']` for primary; `['__future__', 'hashlib', 'sys']` for independent).

| Verifier Script | Mode 1 (`python3 -I -B`) Full Stdout SHA-256 | Mode 2 (`python3 -I -O -B`) Full Stdout SHA-256 | Mode 3 (`python3 -I -B -W error`) Full Stdout SHA-256 | Parity Verdict |
| :--- | :--- | :--- | :--- | :--- |
| `verify_zilber_pink_bridge.py` | `f60ad5adf490c2484b49fd8be928b6fe5e5ade6957f751037121445ddd6810e4` | `f60ad5adf490c2484b49fd8be928b6fe5e5ade6957f751037121445ddd6810e4` | `f60ad5adf490c2484b49fd8be928b6fe5e5ade6957f751037121445ddd6810e4` | `3/3 IDENTICAL (RC=0)` |
| `verify_zilber_pink_bridge_independent.py` | `e8c2d5eb2b944bb25152bf95c93b2cb153c478f3c6520397fff951e688a9b820` | `e8c2d5eb2b944bb25152bf95c93b2cb153c478f3c6520397fff951e688a9b820` | `e8c2d5eb2b944bb25152bf95c93b2cb153c478f3c6520397fff951e688a9b820` | `3/3 IDENTICAL (RC=0)` |

Verbatim stdout stream of `verify_zilber_pink_bridge.py`:

```text
ZILBER_PINK_PRIMARY_VERIFIER: PASS
TOTAL_EXACT_CHECKS: 2739
NEGATIVE_CONTROLS_KILLED: 12/12
PILLAR_I: unimodular=61 anomalous_curve_pts=17
PILLAR_II: pos_sunit23=7 signed_sunit23=21 c6_sunit23=6 c6_rank2=2
PILLAR_III: order3_zeros=1,2 horizon=85
PILLAR_IV: fault_kills=12
STDOUT_BODY_SHA256: 4e87ed645e685d8076c644bc167f70e96d1db33dccd4a0063081b2e85ea2004b
```

Verbatim stdout stream of `verify_zilber_pink_bridge_independent.py`:

```text
ZILBER_PINK_INDEPENDENT_DVR_VERIFIER: PASS
INDEPENDENT_QRAT_DVR_CHECKS: 423
TAMPER_MUTATIONS_KILLED: 14/14
PLUCKER_ANOMALOUS_FAMILIES: 25
PROJECTIVE_SUNIT23_COUNTS: pos=7 signed=21 c6_rank2=2
COMPANION_ORDER3_ZEROS_CERTIFIED: 2
INDEPENDENT_STDOUT_SHA256: c63ead3670570a73d34bb478ee9235e880dbb5b1ff7c3c42337d220ef7f26500
```

## 5. Planted Negative Controls and Tamper-Mutation Kills (26/26 Caught)

| Suite & Control ID | Planted Mathematical Fault / Counterexample | Catching Invariant | Verdict |
| :--- | :--- | :--- | :--- |
| Primary `N1` | Duplicate row `[(1,2,0),(1,2,0)]` with pivot `[0,1]` | Strict HNF lower-triangular zero condition fails at `(1,0)` | KILLED |
| Primary `N2` | Diagonal matrix `diag(2,1,1)` ($\det = 2$) | Fails two-sided integer inverse check $U^2 \ne I_3$ in $\mathrm{GL}_3(\mathbb{Z})$ | KILLED |
| Primary `N3` | Curve + hypersurface in $\mathbb{G}_m^3$ ($\dim V = 1, \mathrm{codim}\,T = 1$) | `unlikelyExcess(1,1,3) = 0 <= 0` rejected as non-unlikely | KILLED |
| Primary `N4` | Anomalous curve $C_{\mathrm{anom}}$ ($V^{\mathrm{oa}} = \emptyset$) tested against cap $H \le 3$ | Points $(2^k, 2^{-k}, 2^{k+1})$ exceed height $3$ at $k \ge 3$ | KILLED |
| Primary `N5` | $(-2)^1 \cdot 2^{-1}$ with $2$-adic valuation orthogonality $1 - 1 = 0$ | Odd negative-sign exponent sum evaluates to $-1 \ne +1$ | KILLED |
| Primary `N6` | Sub-pigeonhole box $n=2, r=2, B=1, H=1$ ($9 \le 25$) | Identity valuation matrix maps all $9$ vectors injectively | KILLED |
| Primary `N7` | Planted 22nd solution $(5/9, 4/9)$ to $x + y = 1$ | Prime factor $5 \notin \{2,3\}$ rejected by $S$-unit filter | KILLED |
| Primary `N8` | Rank-2 relation claim on $C_6$ point $(4, 2, 6)$ | Valuation minor $\det \begin{psmallmatrix} 2 & 1 \\ 0 & 1 \end{psmallmatrix} = 2 \ne 0$ blocks rank 2 | KILLED |
| Primary `N9` | Root pair $(2, -2)$ in two-term Skolem recurrence | Ratio $(2 / (-2))^2 = 1$ caught by torsion-coset detector | KILLED |
| Primary `N10` | Zero coercivity margin $M = 1 \cdot 1 - 1 = 0$ with $B_{\mathrm{lin}} = 1$ | Admits arbitrarily large $H = 1000$ without violation | KILLED |
| Primary `N11` | Supercritical quadratic defect $B_{\mathrm{lin}} = 5/81 > 4/81$ ($M=4/5, \kappa_2=81/25$) | Discriminant $M^2 - 4\kappa_2 B_{\mathrm{lin}} = -4/25 < 0$ escapes trapping | KILLED |
| Primary `N12` | Unrestricted $\mathbb{Q}^\times$ sequence $(2^{-12}, 1 - 2^{-12})$ on $x+y=1$ | Escapes denominator cap $1000$ when finite-place $S$-unit gate is dropped | KILLED |
| Independent `T1`–`T4` | Collinear basis, index-6 lattice, reflection $\det=-1$, negative excess | Caught by Plucker exterior minor and `det3` checks | KILLED (4/4) |
| Independent `T5`–`T9` | Odd `DVRUnit` sign, $3^b+1 \equiv 2^5 \pmod 8$, $5 \mid 2^c$, prime-5 leak, $x=0 \notin \mathbb{G}_m^3$ | Caught by `DVRUnit.is_one`, mod-8/odd-divisor descent, and torus filter | KILLED (5/5) |
| Independent `T10`–`T14` | Even/odd $(2,-2)$ cycles, $M < 0$, horizon $5/81 \to 11/81$, $C_{\mathrm{anom}}$ height $3k+1$ | Caught by companion-matrix cycle and `QRat` parabola escape checks | KILLED (5/5) |
