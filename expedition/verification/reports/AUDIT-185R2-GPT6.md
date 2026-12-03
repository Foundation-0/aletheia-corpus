# AUDIT-185R2-GPT6 — Independent Cross-Family Adversarial Audit of `Track S85` R2 (`opencode-go/gpt-6-luna`)

- **Date:** 2026-11-25T08:28Z
- **Auditor:** OpenAI **GPT-6 Luna** (`opencode-go/gpt-6-luna` via `opencode v2.4.1`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s85-mesh-transformations-unlock/` (`R2` frozen at `#2549`)
- **Verdict:** **`PARTIAL / FRAGILE`** (NOT `VERIFIED` — triggers crisp `S85` R3 closure of all live SEC/FR0 forgeries, rational-string `ValueError`, `LEAN_PATH`/`ELAN_*` env scrub, R12 Lean static scanner, manifest SHA refresh, and honest Lean-vs-REPORT theorem scoping!)

---

## Verdict: **PARTIAL / FRAGILE — not VERIFIED**

The Lean file’s pinned SHA matches the manifest, and its 18 proofs appear kernel-checkable arithmetic/algebra. But several proofs are much narrower than the claims attributed to them. More importantly, I reproduced **two re-signed SEC/FR0 semantic-forgery acceptances**, a raw large-decimal `ValueError`, and confirmed the live Lean subprocess does **not** scrub `LEAN_PATH` or `ELAN_*`. The verifier and test-file manifest entries are stale.

### Lean theorem-body audit

| # | Theorem / lines | Assessment against `REPORT.md` |
|---|---|---|
| 1 | `simplicial_boundary_sq_zero_k3` — `MeshTransformationsUnlock.lean:19–21` | Trivial cancellation identities, not a formal boundary-map or chain-complex construction. Too weak for the `B₁B₂=0` claim (`REPORT.md:48`). |
| 2 | `hodge_orthogonal_pythagorean_energy` — `:26–37` | Valid, useful generic orthogonal-sum identity. Does not establish a Hodge decomposition or the report’s particular wall energies (`REPORT.md:49–52`). |
| 3 | `line_graph_kn_edge_and_disjoint_counts` — `:44–59` | Valid polynomial identity; supports the cleared counting formula. It does not itself define edge pairs or prove the reported 168/210 partition (`REPORT.md:46`). |
| 4 | `signed_laplacian_triangle_frustrated_spd` — `:68–110` | Proves the displayed determinant is `4abc > 0`. It does **not** prove positive definiteness/inertia; determinant positivity alone is insufficient for the SPD claim (`REPORT.md:58`). |
| 5 | `signed_laplacian_triangle_balanced_singular` — `:114–141` | Valid determinant-zero algebra, but does not construct a Laplacian or prove the other reported spectral properties. |
| 6 | `double_cover_direct_sum_quadratic_form` — `:148–172` | Meaningful sum/difference square identity. Supports a local quadratic-form identity, not the complete graph-cover decomposition claim by itself. |
| 7 | `blowup_isolated_wall_flips_all_n_minus_2` — `:180–182` | Simple arithmetic (`n ≥ 3`; specialization at 8); no graph or triangle surgery is formalized. |
| 8 | `blowup_clustered_wall_masking_identity` — `:190–197` | Valid arithmetic identity and sign consequences. The sector/triangle assumptions in its docstring are not formal hypotheses. |
| 9 | `blowup_rayleigh_conductance_strict_lift` — `:202–208` | Valid strict inequality in cleared-denominator form; does not establish the broader network/surgery results. |
| 10 | `directed_ceer_loop_schur_asymmetry` — `:218–221` | Simple order preservation and commutativity. No loop or Schur metric is modeled. |
| 11 | `directed_nonnormal_transient_beats_symmetric` — `:227–237` | Valid nonzero-square inequality; does not formalize the matrices, spectrum, or transient sequence claimed in `REPORT.md:111–114`. |
| 12 | `directed_ceer_law3_damping_restores_contraction` — `:243–247` | Proves only that a square is positive under `g*m < d`. It does not prove contraction, require positive damping, or establish Hessian SPD/determinant as claimed (`REPORT.md:115`). |
| 13 | `borromean_h3_pairwise_blind_hyperedge_nonzero` — `:257–302` | Meaningful H₃ quadratic-form equality and positivity. It does not prove Borromean pairwise blindness, eigenvalues, or effective conductance (`REPORT.md:119`). |
| 14 | `borromean_h4_pairwise_blind_hyperedge_nonzero` — `:307–335` | Valid positivity of a sum of squares; not the full H₄ spectral/connectivity claims. |
| 15 | `sovereign_8gib_stack_borromean_separation` — `:341–345` | Proves a conditional arithmetic bound and `8192 < 8256`; not the specific ledger, subset failures, or hypergraph claims (`REPORT.md:121–122`). |
| 16 | `kron_reduction_3to2_resistance_exact` — `:355–364` | First equality is reflexive because both names use the same expression; second is an algebra identity. It does not prove effective-resistance invariance as claimed (`REPORT.md:126`). |
| 17 | `resistance_gram_3node_strictly_positive` — `:369–383` | Valid determinant positivity under strict triangle inequalities; a substantive but narrow 3-point result. |
| 18 | `metric_curvature_trichotomy_disjoint` — `:389–393` | Generic ordering of three integers; does not establish the report’s metric examples, determinants, or inertias (`REPORT.md:127–133`). |

### Scanner and live Lean environment

- The static gate strips comments and applies a broad banned-token regex; its rules are at `verify_s85_mesh_transformations.py:228–243`, and enforcement/name checks at `:626–635`. The tests include a substantial bypass probe set (`test_s85_mesh_transformations_r5.py:597–676`), but this is a regex gate, not a Lean parser. It is labeled R11+; I found no R12-specific marker/test.
- **Environment scrubbing is absent.** Both subprocess calls omit `env=` (`verify_s85_mesh_transformations.py:713`, `:719`), so they inherit `LEAN_PATH` and all `ELAN_*` variables. Binary selection also consults environment/PATH at `:638–655`. I found no test asserting that the live compiler receives a scrubbed environment.

### SEC/FR0 and crash findings

- **Confirmed SEC/FR0 forgery:** changing T1 counts to `incident=1, disjoint=377` passes the total-count check at `verify_s85_mesh_transformations.py:784–788`; changing T2’s reported minimum cut to `1` and switch mask to `0` passes the range-only checks at `:824–825`. I re-signed both certificates; `verify_certificate_dict(..., full_replay=False)` accepted both. FR0 runs SEC but skips clean-room replay (`:1073–1099`), so these are concrete semantic-forgery bypasses. The report’s corresponding claims are `REPORT.md:46` and `:59–61`.
- **Confirmed raw `ValueError`:** `parse_decimal_str_to_q` converts unbounded decimal substrings with `int()` at `verify_s85_mesh_transformations.py:564–575`; unlike `_parse_bounded_int` (`:489–499`), it has no digit cap. A re-signed certificate with a 4,301-digit T3 decimal caused raw Python `ValueError` during FR0. `main` catches only `S85Error` (`:1216–1219`). JSON-tree validation imposes no string-length cap (`s85_mesh_transformations_oracle.py:151–175`).
- I found no comparable ordinary-JSON `KeyError`/`TypeError` reproduction: exact-schema/type checks guard those paths. The unhandled `ValueError` is confirmed.

### Manifest check

Manifest entries in `REPORT.md:181–187`:

- **Match:** Lean source (`414` lines, `21,131` bytes, expected SHA); lakefile, toolchain, oracle, and certificate also match their listed line/byte counts and SHA values.
- **Mismatch — verifier:** report says `1,169` lines / `57,140` bytes / SHA `651c…e935`; actual is **1,223 / 60,083**, SHA **`ddcb7cbccb20c07c61d824a977d758b4d7e12e0439f99cb198c71178f472855b`**.
- **Mismatch — test file:** report says `1,127` lines / `68,323` bytes / SHA `0ffed…c879`; actual is **1,290 / 80,061**, SHA **`9e56f6247475c14d56ed376c8576e7eac25f98ae95f55c50edf415d4d039ed8e`**.
- `REPORT.md` says its SHA is external (`:189`); no expected external value is supplied here, so that hash cannot be independently checked.

Audit was read-only; no repository files were changed and no `/tmp` scratch was created.
