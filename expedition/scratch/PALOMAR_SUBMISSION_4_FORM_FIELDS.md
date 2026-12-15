# Palomar Registry Submission #4 — Exact Copy-Paste Form Sheet

**Submission URL:** `https://submit.palomar-registry.org/`
**Live Public Repository (Original Provenance & Full Git History Preserved):** `https://github.com/Foundation-0/math0` *(branch `palomar/graph-rayleigh` branched directly off `98292fa17a0d0e57df74aa8ce0fc21324f896edf`, preserving original `2026-12-11` commit `d471df6`, `2026-12-12` commit `b45f48e`, and `2026-12-14` commit `98292fa` in `git log`)*
**Submission Commit SHA:** `e324112fb24ec4a61446b85bad3c7457d2f89e2c`
**Project Directory:** `packages/graph-rayleigh-lean`
**Palomar Preflight CI on `palomar/graph-rayleigh` (100% GREEN, `mode: full`, `status: "pass"`, 0 warnings, 0 errors):** `https://github.com/Foundation-0/math0/actions/runs/49492919807`
**Self-Contained Repo CI on `palomar/graph-rayleigh` (`scripts/check.sh`, 100% GREEN):** `https://github.com/Foundation-0/math0/actions/runs/49492919347`

---

## Exact Copy-Paste Values for Every Field on `https://submit.palomar-registry.org/`

| Form Field | Exact Copy-Paste Value |
|---|---|
| **Repository** | `Foundation-0/math0` |
| **Commit** | `e324112fb24ec4a61446b85bad3c7457d2f89e2c` |
| **Comparator configuration** | `packages/graph-rayleigh-lean/comparator.json` |
| **Project directory** | `packages/graph-rayleigh-lean` |
| **Formalization metadata** | `packages/graph-rayleigh-lean/formalization.yaml` |
| **Existing Palomar ID** | *(leave blank)* |
| **Your relationship** | Select: **`I am a responsible author or maintainer of it`** |
| **How that approval was given** | *(leave blank)* |

### **Notes** *(optional private note for Palomar editors — copy-paste verbatim)*

```text
Pure Lean 4.36.0 (Init only, zero external dependencies, literal [] zero axioms across all 22 exported theorems) formalisation of fraction-free Dirichlet-Rayleigh theory on finite undirected conductance multigraphs. It proves sharp rational contrast response bounds from three observations with an exact Gram-determinant defect identity and interval-width factorisation. It proves the exact four-vertex classification Feasible <-> Realized at any positive rational contrast, four-vertex compression of arbitrary finite networks, and the sharp threshold that (10, 6, 4, 9) at contrast 2 is realised on four vertices while excluded for every one-interior and every three-vertex network at every positive scale. All network proofs use exact Nat/Int arithmetic with cleared denominators rather than real numbers, and equivalence is at a single positive rational contrast on the fixed four-vertex divider-and-spur network. Dirichlet's principle and Rayleigh monotonicity are classical, with no claim of priority beyond this formal presentation.
```

*Reference outside the Notes box (do not paste): submitted from `Foundation-0/math0` on branch `palomar/graph-rayleigh`; 22 audited theorems, Apache-2.0, literal [] axioms used (comparator `permitted_axioms: ["propext"]` for Lean Init primitives). Scope details are in the project `README.md` and `formalization.yaml`.*
- Palomar preflight: https://github.com/Foundation-0/math0/actions/runs/49492919807
- Self-contained CI: https://github.com/Foundation-0/math0/actions/runs/49492919347

---

## Verified Preflight & Metadata Reference (Auto-Read by Palomar from `formalization.yaml` & `comparator.json`)

- **Title (`project.name`):** `Sharp Graph Response from Three Observations: Constructive Dirichlet-Rayleigh Theory and Exact Four-Vertex Classification`
- **Author & Responsible Maintainer:** `Ahraz Arifuddin` (sole human author & maintainer; Leiden Declaration compliant)
- **Licence (`LICENSE` + `project.license`):** `Apache-2.0` (verified by `licensee`: `declared == detected == Apache-2.0`, SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`, `dependencies: []`, `direct_imports: []`, `untrusted_sources: []`, `trust_level: "high"`, `17` `.lean` files checked, `module_required: true`, package source `247,095` bytes)
- **Classification:** arXiv `["math.CO"]`; MSC 2020 `["05C50", "05C22", "31C20", "94C15", "68V20"]`
- **Challenge File:** `packages/graph-rayleigh-lean/Challenge.lean` — `287` lines, `16,193` bytes (strictly under Palomar's `<= 300` lines / `<= 32 KiB` auditability soft cap), SHA-256 `0809e42835afa4a306b8639de980dd333038d7f1918bffd0dcef556148bcbcdd` (`canonical_olean_sha256: 87092eab32117958a7eae426392180624df241d2aec53c0f60f9f68ea822f286`)
- **Solution File:** `packages/graph-rayleigh-lean/Solution.lean` — `0` `sorry`, `0` `native_decide`, SHA-256 `8dcb16f59eac5e9cdf1a7178acb60b48875e6d3535e197a7e031287a189fca0d`
- **Comparator Config:** `packages/graph-rayleigh-lean/comparator.json` — SHA-256 `66486032cc1b0ab6c4bc7331578ffc57ad447c2e41793c08289cab2307eeffb8`
- **Formalization Metadata:** `packages/graph-rayleigh-lean/formalization.yaml` — SHA-256 `838cbd5882ff804ecd3d22c8687a14d07003d5aff4c7a537e642d9091066d1f9`
- **Actual Axioms Used:** Literal `[]` ZERO axioms across all 22 exported theorems and all 591 non-`.injEq` local declarations across 14 local modules (`7` Lean-synthesised `*.injEq` simp lemmas use `propext` only and are unused by `Solution`; zero `Classical.choice`, zero `Quot.sound`; `comparator.json` sets `permitted_axioms: ["propext"]` solely for `nanoda_bin` compatibility with Lean `v4.36.0`'s unconditionally exported `Init` bitwise primitives `Nat.land`/`Nat.lor`/`Nat.xor`)
- **Kernels Verified:** Lean `v4.36.0` default kernel (`lake build` + `comparator` + `leanchecker --fresh Solution`), `con-ron --jobs=2 --verified` (`980` declarations accepted, `rc=0`), `nanoda_bin` (`accepted`, `rc=0`)
- **Local Hygiene & Independent Sharpness Audits:** `aletheia audit-check --safety-scan --include-host-hygiene` = `PASS` (`31` files, `0` leaks, `0` bare `assert`s, `0` host paths, `0` internal IDs, `0` AI names); `--lean-audit --allow-project-import GraphRayleigh` on `Solution.lean`/`GraphRayleigh.lean` = `PASS` (`0` findings); blinded external RO sharpness audit = `PASS_WITH_MINOR_NOTES` (`0` blocking issues; all 3 minor polish items resolved prior to commit)

### All 22 Audited Theorems (`comparator.json`, Namespace `GraphRayleigh`)

1. `GraphRayleigh.dirichlet` — Dirichlet's principle: `energy g q - energy g p = energy g (diff q p)` for harmonic `p` and boundary-agreeing `q`
2. `GraphRayleigh.harmonic_extension` — fraction-free harmonic extension: existence of `d > 0` and harmonic `q` agreeing with `d · p` on pins
3. `GraphRayleigh.common_extension` — simultaneous integer harmonic representatives `(p, q, r)` for three networks on common pins
4. `GraphRayleigh.positive_iff_linked` — two-terminal positivity: `0 < energy g p ↔ Linked g a b` under `Covers g s a b` and `p a ≠ p b`
5. `GraphRayleigh.rayleigh` — Rayleigh monotonicity: `energy g p ≤ energy (g ++ h) q`
6. `GraphRayleigh.rayleigh_eq_iff` — exact Rayleigh equality characterisation: `energy (g ++ h) q = energy g p ↔ ∀ e ∈ h, 0 < e.w → q e.u = q e.v`
7. `GraphRayleigh.resistance_order` — cross-multiplied homogeneous resistance comparison across arbitrary voltage spans
8. `GraphRayleigh.resistance_strict_iff` — exact strict resistance monotonicity iff some conducting added edge carries nonzero drop
9. `GraphRayleigh.lower_bound` — sharp lower contrast response envelope `m n B² ≤ F · (n (B - D) + m D)` for every boundary-agreeing trial potential `r`
10. `GraphRayleigh.defect_identity` — upper slack equals the Gram determinant `E_k(p - r) E_k(q - p) - ⟨p - r, q - p⟩_k²` on `k = mix m n g h`
11. `GraphRayleigh.upper_bound` — sharp upper contrast response envelope `F · Y ≤ n A Y - n² (A - B)²`
12. `GraphRayleigh.width_identity` — exact cleared interval width `X U - Y L = n (n - m)² (B - D) (A D - B²)`
13. `GraphRayleigh.single_edge` — single added edge attains the lower envelope identically at every contrast
14. `GraphRayleigh.flat_response` — zero redistribution cost (`B = D`) forces exact linear response `F = n · D`
15. `GraphRayleigh.extremal_pair` — both endpoints realised on four vertices at common span `P > 0` and scale `S > 0` whenever `0 < d < b` and `b² ≤ a d`
16. `GraphRayleigh.four_vertex_interpolation` — every rational convex mixture `(l · L/X + r · U/Y) / (l + r)` of the sharp bounds attained on four vertices
17. `GraphRayleigh.feasible_of_network` — arbitrary finite multigraph observations satisfy `Feasible m n A B D F` with no size, connectivity, or boundary-rank restriction
18. `GraphRayleigh.classification` — exact four-vertex classification `Feasible m n A B D F ↔ Realized m n A B D F` for all `m, n > 0`
19. `GraphRayleigh.four_vertex_reduction` — four-vertex compression: every finite multigraph's observations at one contrast `n / m` are realised on the four-vertex divider-and-spur network
20. `GraphRayleigh.one_interior_exact` — every network with at most one active free vertex has identically zero upper defect (`defect = 0`)
21. `GraphRayleigh.four_vertex_threshold` — sharp four-vertex witness `(10, 6, 4, 9)` at contrast `2` realised on four vertices and excluding every one-interior realisation at every positive scale `S > 0`
22. `GraphRayleigh.no_three_vertex_realization` — unconditional three-vertex impossibility: no three-vertex network under any partition into free and pinned vertices realises `(10, 6, 4, 9)` at contrast `2` at any positive scale `S > 0`
