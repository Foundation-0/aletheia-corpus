# Palomar Registry Submission #2 — Exact Copy-Paste Form Sheet

**Submission URL:** `https://submit.palomar-registry.org/`
**Live Public Repository (Original Provenance & Full Git History Preserved):** `https://github.com/Foundation-0/ground0` *(branch `palomar/barba-dyadic` branched directly off `main@5c05b8c839034ac8ac48c2843845ef046f816356`, preserving original `2026-12-11` commit `3c9ba35` in `git log`!)*
**Submission Commit SHA:** `43484bf55bd1fd1a97160deeca0ad169d29e5027`
**Project Directory:** `theorems/barba-completion-dyadic-extremal`
**Palomar Preflight CI on `palomar/barba-dyadic` (100% GREEN, `mode: full`, `status: "pass"`, 0 warnings, 0 errors):** `https://github.com/Foundation-0/ground0/actions/runs/49489735074`
**Self-Contained Repo CI on `palomar/barba-dyadic` (`scripts/check.sh`, 100% GREEN):** `https://github.com/Foundation-0/ground0/actions/runs/49489734418`
**Standalone Mirror Reference (Untouched, Also 100% GREEN):** `Foundation-0/barba-dyadic` @ `7fc95bf382e7bf128b35444cfa1c92925ec29dfd` (`Palomar preflight` `runs/49488104985`, `CI` `runs/49488104679`; bit-for-bit identical `Challenge.lean`, `Solution.lean`, and `canonical_olean_sha256`)

---

## Exact Copy-Paste Values for Every Field on `https://submit.palomar-registry.org/`

| Form Field | Exact Copy-Paste Value |
|---|---|
| **Repository** | `Foundation-0/ground0` |
| **Commit** | `43484bf55bd1fd1a97160deeca0ad169d29e5027` |
| **Comparator configuration** | `theorems/barba-completion-dyadic-extremal/comparator.json` |
| **Project directory** | `theorems/barba-completion-dyadic-extremal` |
| **Formalization metadata** | `theorems/barba-completion-dyadic-extremal/formalization.yaml` |
| **Existing Palomar ID** | *(leave blank)* |
| **Your relationship** | Select: **`I am a responsible author or maintainer of it`** |
| **How that approval was given** | *(leave blank)* |

### **Notes** *(optional private note for Palomar editors — copy-paste verbatim)*

```text
Pure Lean 4.36.0 (Init only, zero external dependencies, literal [] zero axioms — not even propext, Quot.sound, or Classical.choice) formalisation of Barba completion, parity/column-Gram/score rigidity, exact two-sign uniqueness, the odd-square obstruction 2n + 1 = r^2, the dyadic extremal law M(2^t) = 2^t for all t >= 3, boundary sharpness at n = 4 (M(4) = 8 and an explicit non-completable 5 x 4 packed frame despite HasBarba 4), and a general conference-matrix / affine-plane realisation family instantiated constructively at n in {12, 24, 112, 264, 760}.

Submitted directly from the original repository Foundation-0/ground0 at theorems/barba-completion-dyadic-extremal/ on branch palomar/barba-dyadic (branched directly off main@5c05b8c8 so full commit history back to the initial 2026-12-11 commit 3c9ba35 remains intact; unrelated .lean files outside theorems/barba-completion-dyadic-extremal/ are pruned on this submission branch only so whole-repository Lean module source checks stay clean without touching main).

Full Palomar mechanical preflight (palomar-standard-v1, pipeline commit e54accd4d2753bddebc7a485cad6f6ca73ec6df5) passed with status "pass", 0 warnings, 0 errors, trust_level "high", Apache-2.0 detected, and all 17 theorems accepted across Lean 4.36.0 (comparator), con-ron (--jobs=2 --verified, 1,362 declarations), and nanoda_bin:
https://github.com/Foundation-0/ground0/actions/runs/49489735074

Self-contained verification CI (scripts/check.sh: lake build, source hygiene, 17-theorem exact kernel Expr + levelParams parity across 22 transitive local definitions, full 530-declaration zero-axiom audit confirming literal [] axioms across every exported theorem and internal module, lake env leanchecker --fresh Solution, and both stdlib exact-arithmetic Python verification suites):
https://github.com/Foundation-0/ground0/actions/runs/49489734418

Note on comparator.json permitted_axioms: all 17 exported theorems and all 530 local declarations use literal [] axioms (reflected in formalization.yaml status.axioms: [] and enforced by scripts/check.sh). comparator.json sets permitted_axioms: ["propext"] solely because Lean v4.36.0's Lake.CLI.Check.primitiveTargets unconditionally exports Nat.land, Nat.lor, and Nat.xor (whose Init definitions depend on propext), causing nanoda_bin to panic on the exported stream when propext is omitted from the allowlist.

Scope disclosure (also recorded in Challenge.lean, README.md, and formalization.yaml): all proofs live in exact Nat/Int matrix arithmetic. Four surrounding items sit outside Lean and are stated explicitly: (1) the elementary bijection to self-complementary binary codes of length n and minimum distance n/2 - 1; (2) Barba's 1933 real determinant maximality inequality over R; (3) the rational two-point Krawtchouk LP comparison and small-dimension censuses (n = 4, 8), verified in exact integer/Fraction arithmetic in verification/rigidity_tests.py; and (4) extended Paley witnesses for q in {23, ..., 127} (n <= 32512), replayed outside Lean in verification/verify.py alongside the five Lean-proved witnesses q in {2, 3, 7, 11, 19}.
```

---

## Verified Preflight & Metadata Reference (Auto-Read by Palomar from `formalization.yaml` & `comparator.json`)

- **Title (`project.name`):** `Barba Completion, Rigidity, and the Dyadic Extremal Law M(2^t) = 2^t`
- **Author & Responsible Maintainer:** `Ahraz Arifuddin` (sole human author & maintainer; Leiden Declaration compliant)
- **Licence (`LICENSE` + `project.license`):** `Apache-2.0` (verified by `licensee`: `declared == detected == Apache-2.0`, SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`, `dependencies: []`, `direct_imports: []`, `untrusted_sources: []`, `trust_level: "high"`, `26` `.lean` files checked, `module_required: true`, repo checkout `6,601,422` bytes)
- **Classification:** arXiv `["math.CO"]`; MSC 2020 `["05B20", "05B30", "15B34", "94B65", "68V20"]`
- **Challenge File:** `theorems/barba-completion-dyadic-extremal/Challenge.lean` — `216` lines, `11,086` bytes (strictly under Palomar's `<= 300` lines / `<= 32 KiB` auditability soft cap), SHA-256 `f7ec1c3822f07f48628681ebbea72533e16eb7cbe2d150758db7d5e229e26f3f` (`canonical_olean_sha256: 712e7f5f20ce4d8b6ab876c7f5551e76f5fd019672c4903be5837dd60d4820a5`)
- **Solution File:** `theorems/barba-completion-dyadic-extremal/Solution.lean` — `0` `sorry`, `0` `native_decide`, SHA-256 `62f84e38e4b3cb8e9ecc75e516565049cbe5d4b8c5063842a01c75221a62b5c8`
- **Comparator Config:** `theorems/barba-completion-dyadic-extremal/comparator.json` — SHA-256 `f35217ab4daed74592930c6908d7676d2ad82b71e00b2d43aae1d8b37b99c7d9`
- **Formalization Metadata:** `theorems/barba-completion-dyadic-extremal/formalization.yaml` — SHA-256 `69f5261d481412be54400f651358c171f1195ecb75a4bdd13858ed0e1856446c`
- **Actual Axioms Used:** Literal `[]` ZERO axioms across all 17 exported theorems and all 530 local declarations (`comparator.json` sets `permitted_axioms: ["propext"]` solely for `nanoda_bin` compatibility with Lean `v4.36.0`'s unconditionally exported `Init` bitwise primitives `Nat.land`/`Nat.lor`/`Nat.xor`)
- **Kernels Verified:** Lean `v4.36.0` default kernel (`lake build` + `comparator` + `leanchecker --fresh Solution`), `con-ron --jobs=2 --verified` (`1,362` declarations accepted, `rc=0`), `nanoda_bin` (`accepted`, `rc=0`)
- **Local Hygiene Audits:** `aletheia audit-check --safety-scan --include-host-hygiene` = `PASS` (`38` package files + `2` workflow files, `0` leaks, `0` bare `assert`s, `0` host paths, `0` internal IDs, `0` AI names); `--lean-audit --allow-project-import BarbaDyadic` = `PASS` (`25` proof files, `0` findings); blinded external RO audit = `PASS_WITH_MINOR_NOTES` (all 3 polish items resolved)

### All 17 Audited Theorems (`comparator.json`, Namespace `BarbaDyadic`)

1. `BarbaDyadic.upper` — $n \ge 8,\ 4 \mid n \implies M(n) \le n + 1$
2. `BarbaDyadic.completion` — canonical Barba completion $[\operatorname{diag}(\sigma) X \mid p]$
3. `BarbaDyadic.rigidity` — $r^2 = 2n + 1$, $X^\top X = nI + vv^\top$, and $s_i^2 = 2(n+1) - 2 p_i r$
4. `BarbaDyadic.unique_completion` — exact $\iff$ two-sign uniqueness $(u, e) = (s_1 \sigma, s_2 p)$
5. `BarbaDyadic.necessary_square` — `Realizes n (n + 1)` $\implies (\exists r,\ r^2 = 2n + 1) \land (\exists q,\ n = 2q(q + 1))$
6. `BarbaDyadic.sharp_iff_barba` — `Sharp n (n + 1) ↔ HasBarba n` ($n \ge 8,\ 4 \mid n$)
7. `BarbaDyadic.nonsquare_upper` — $(\forall r,\ r^2 \ne 2n + 1) \implies M(n) \le n$
8. `BarbaDyadic.dyadic_nonsquare` — $t \ge 3 \implies r^2 \ne 2 \cdot 2^t + 1$
9. `BarbaDyadic.sharp_dyadic` — $t \ge 3 \implies M(2^t) = 2^t$
10. `BarbaDyadic.sharp_four` — $M(4) = 8$ (sharpness of both $n \ge 8$ and $t \ge 3$)
11. `BarbaDyadic.boundary_obstruction` — explicit $5 \times 4$ packed frame admitting no row-switched Barba completion despite `HasBarba 4`
12. `BarbaDyadic.design_realizes` — general conference-matrix / affine-plane realisation at $n = 2q(q + 1)$, sharp for $q \ge 2$
13. `BarbaDyadic.sharp_12` — certified witness $M(12) = 13$ ($q = 2$)
14. `BarbaDyadic.sharp_24` — certified witness $M(24) = 25$ ($q = 3$)
15. `BarbaDyadic.sharp_112` — certified witness $M(112) = 113$ ($q = 7$)
16. `BarbaDyadic.sharp_264` — certified witness $M(264) = 265$ ($q = 11$)
17. `BarbaDyadic.sharp_760` — certified witness $M(760) = 761$ ($q = 19$)
