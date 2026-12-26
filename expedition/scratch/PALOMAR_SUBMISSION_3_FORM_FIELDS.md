# Palomar Registry Submission #3 — Exact Copy-Paste Form Sheet

**Submission URL:** `https://submit.palomar-registry.org/`
**Live Public Repository (Original Provenance & Full Git History Preserved):** `https://github.com/Foundation-0/math0` *(branch `palomar/q-incidence-matroid` branched directly off `d8058dd880f5cd42118d42eb3992aab1f19489be`, preserving original `2026-12-13` commit `ab10977` and `2026-12-14` commit `d8058dd` in `git log`)*
**Submission Commit SHA:** `93e4f2654db4b58e68957090c0b48ebe422ed537`
**Project Directory:** `studies/general-q-incidence-spectral-matroid-certs`
**Palomar Preflight CI on `palomar/q-incidence-matroid` (100% GREEN, `mode: full`, `status: "pass"`, 0 warnings, 0 errors):** `https://github.com/Foundation-0/math0/actions/runs/49492795465`
**Self-Contained Repo CI on `palomar/q-incidence-matroid` (`scripts/check.sh`, 100% GREEN):** `https://github.com/Foundation-0/math0/actions/runs/49492794680`

---

## Exact Copy-Paste Values for Every Field on `https://submit.palomar-registry.org/`

| Form Field | Exact Copy-Paste Value |
|---|---|
| **Repository** | `Foundation-0/math0` |
| **Commit** | `93e4f2654db4b58e68957090c0b48ebe422ed537` |
| **Comparator configuration** | `studies/general-q-incidence-spectral-matroid-certs/comparator.json` |
| **Project directory** | `studies/general-q-incidence-spectral-matroid-certs` |
| **Formalization metadata** | `studies/general-q-incidence-spectral-matroid-certs/formalization.yaml` |
| **Existing Palomar ID** | *(leave blank)* |
| **Your relationship** | Select: **`I am a responsible author or maintainer of it`** |
| **How that approval was given** | *(leave blank)* |

### **Notes** *(optional private note for Palomar editors — copy-paste verbatim)*

```text
Pure Lean 4.36.0 (Init only, zero external dependencies, literal [] zero axioms across all 21 exported theorems) formalisation of three linked certificates with explicit non-vacuity and sharpness witnesses. The first proves the general-q projective incidence spectral gap [t+1]_q^2 - q^t = [t]_q [t+2]_q, its strict positivity for q >= 1 and t >= 1, the Gram eigenmodes, spectral moments, a cleared-denominator integer Expander Mixing Lemma, and a concrete 7 x 7 Fano-plane PG(2, 2) witness with boundary collapses at t = 0, q = -1, and q = 0. The second characterises Fano and non-Fano matroid representability over fields, proves no field realises both, gives ring-level kernel-modulus characterisations, and supplies GF(2) and GF(3) witnesses. The third proves the universal 12-variable commutative-ring Pappus polynomial identity and the coordinate-free projective Pappus theorem and non-Pappus obstruction over arbitrary commutative rings, with concrete Int witnesses for non-vacuity and necessity of the guards. These are classical results with no claim of mathematical priority, and existence of GF(q) and PG(t+1, q) for general prime powers q beyond the constructed PG(2, 2) case sits outside Lean.
```

*Reference outside the Notes box (do not paste): submitted from `Foundation-0/math0` on branch `palomar/q-incidence-matroid`; 21 audited theorems, Apache-2.0, literal [] axioms used (comparator `permitted_axioms: ["propext"]` for Lean Init primitives). Scope details are in the project `README.md` and `formalization.yaml`.*
- Palomar preflight: https://github.com/Foundation-0/math0/actions/runs/49492795465
- Self-contained CI: https://github.com/Foundation-0/math0/actions/runs/49492794680

---

## Verified Preflight & Metadata Reference (Auto-Read by Palomar from `formalization.yaml` & `comparator.json`)

- **Title (`project.name`):** `General-q Projective Incidence Spectral Bounds and Matroid Representability Certificates`
- **Author & Responsible Maintainer:** `Ahraz Arifuddin` (sole human author & maintainer; Leiden Declaration compliant)
- **Licence (`LICENSE` + `project.license`):** `Apache-2.0` (verified by `licensee`: `declared == detected == Apache-2.0`, SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`, `dependencies: []`, `direct_imports: []`, `untrusted_sources: []`, `trust_level: "high"`, `10` `.lean` files checked, `module_required: true`, package source `197,554` bytes)
- **Classification:** arXiv `["math.CO"]`; MSC 2020 `["05B25", "05B35", "05C50", "51E15", "68V20"]`
- **Challenge File:** `studies/general-q-incidence-spectral-matroid-certs/Challenge.lean` — `296` lines, `12,129` bytes (strictly under Palomar's `<= 300` lines / `<= 32 KiB` auditability soft cap), SHA-256 `0c91811e171d2280ddfb0bdefb4d6ae7f813f11db544d2c11874ca68c1c40ac2` (`canonical_olean_sha256: e301bfb71ca344a1b878a6ba7f500d623ccbaad4a82d6d8615c0493af7ae4213`)
- **Solution File:** `studies/general-q-incidence-spectral-matroid-certs/Solution.lean` — `0` `sorry`, `0` `native_decide`, SHA-256 `369f800b462b32b3fdfb49a18807692161ceb5596d5534a99262d74c37ad8ea9`
- **Comparator Config:** `studies/general-q-incidence-spectral-matroid-certs/comparator.json` — SHA-256 `5861d19729b2bec0cc26ddcd14db27874aff44cfbe3c2de2855c124b0748eb60`
- **Formalization Metadata:** `studies/general-q-incidence-spectral-matroid-certs/formalization.yaml` — SHA-256 `405f6f59488193e0bd7a10d7779331756ac11089dbbfde10968f14bd56cc07c3`
- **Actual Axioms Used:** Literal `[]` ZERO axioms across all 21 exported theorems and all 887 non-`.injEq` local declarations across 8 local modules (`9` Lean-synthesised `*.injEq` simp lemmas use `propext` only and are unused by all theorems; zero `Classical.choice`, zero `Quot.sound`; `comparator.json` sets `permitted_axioms: ["propext"]` solely for `nanoda_bin` compatibility with Lean `v4.36.0`'s unconditionally exported `Init` bitwise primitives `Nat.land`/`Nat.lor`/`Nat.xor`)
- **Kernels Verified:** Lean `v4.36.0` default kernel (`lake build` + `comparator` + `leanchecker --fresh Solution`), `con-ron --jobs=2 --verified` (`1,183` declarations accepted, `rc=0`), `nanoda_bin` (`accepted`, `rc=0`)
- **Local Hygiene & Independent Sharpness Audits:** `aletheia audit-check --safety-scan --include-host-hygiene` = `PASS` (`25` files, `0` leaks, `0` bare `assert`s, `0` host paths, `0` internal IDs, `0` AI names); `--lean-audit --allow-project-import QIncidenceMatroid` = `PASS` (`0` findings); blinded external RO sharpness audit = `PASS_WITH_MINOR_NOTES` (`0` blocking issues; 1 minor `README.md` phrasing overclaim fixed prior to commit)

### All 21 Audited Theorems (`comparator.json`, Namespace `Cert`)

1. `Cert.geoCleared` — cleared geometric sum identities $(q - 1)[t]_q = q^t - 1$ and $[t+1]_q - [t]_q = q^t$
2. `Cert.generalGap` — exact polynomial spectral-gap identity $[t+1]_q^2 - q^t = [t]_q [t+2]_q$
3. `Cert.generalPositive` — positivity and strict gap $0 < q^{m+1} < [m+2]_q^2$ for all integers $q \ge 1$ and $m \in \mathbb{N}$
4. `Cert.projectiveModes` — Gram eigenmodes $N^\top N \mathbf{1} = [t+1]_q^2 \mathbf{1}$ and $N^\top N x = q^t x$ for centered $x$ on $i < n$
5. `Cert.spectralMoments` — abstract first and second spectral-moment identities for $dI + \lambda J$
6. `Cert.generalMixing` — cleared-denominator integer Expander Mixing Lemma on $\{0, 1\}$ indicators over $\{0, \dots, n - 1\}$
7. `Cert.fanoPlaneGramWitness` — non-vacuity via explicit $7 \times 7$ $\{0, 1\}$ `PG(2, 2)` Gram witness + boundary collapses at $t = 0$, $q = -1$, and $q = 0$
8. `Cert.frameMod` — ring-level Fano frame obstruction $\det(p, q, r) = 0 \iff m \mid 2$ under `KernelAt R m` and five invertible $3 \times 3$ frame minors
9. `Cert.fano` — field characterisation of the Fano matroid $F_7$: `Realizes (· = 0) ↔ (1 + 1 : R) = 0`
10. `Cert.nonFano` — field characterisation of the non-Fano matroid $F_7^-$: `Realizes (· ≠ 0) ↔ (1 + 1 : R) ≠ 0`
11. `Cert.directSumObstruction` — no field simultaneously realises both $F_7$ and $F_7^-$
12. `Cert.fanoMod` — kernel-modulus characterisation of $F_7$: `Realizes (· = 0) ↔ p ∣ 2`
13. `Cert.nonFanoMod` — kernel-modulus characterisation of $F_7^-$: `Realizes (· ≠ 0) ↔ ¬ p ∣ 2`
14. `Cert.charZeroExclusion` — explicit exclusion of $F_7$ over any field with `KernelAt R 0`
15. `Cert.oddPrimeExclusion` — explicit exclusion of $F_7$ over any field with `KernelAt R (n + 3)`
16. `Cert.matroidFieldWitnesses` — explicit $\mathrm{GF}(2)$ witness for $F_7$, explicit $\mathrm{GF}(3)$ witness for $F_7^-$, and a `Six`-satisfying $\mathrm{GF}(3)$ counterexample proving necessity of the `Bases` guards
17. `Cert.pappusPolynomial` — universal 12-variable commutative-ring Pappus determinant identity
18. `Cert.pappusInt` — exact `Int` specialisation of the 12-variable Pappus polynomial identity
19. `Cert.pappus` — coordinate-free projective Pappus theorem over arbitrary commutative rings with seven invertible elimination minors
20. `Cert.nonPappus` — algebraic non-Pappus obstruction over arbitrary commutative rings
21. `Cert.pappusNonvacuity` — concrete `Int` Pappus hexagon (all seven minors equal to $\pm 1$, nonzero intersections $p, q, r$) plus an `Int` counterexample proving necessity of the nondegeneracy guards
