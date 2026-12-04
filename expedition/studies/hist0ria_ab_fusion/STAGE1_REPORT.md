# Stage-1 Verification Report — `EXP-HIST0RIA-AB-FUSION`

- **Study ID:** `hist0ria_ab_fusion`
- **Schema:** `hist0ria_ab_fusion.stage1_verdict.v1`
- **Novelty Tier:** `N1` (Phase-A `N0` historical reconstructions fused with Phase-B universal Pure-`Init` Lean `4.36.0` lifts and `SOP-22` exact-operator spectral duality)
- **Execution Envelope:** `cpu_only_exact_q_lean_4_36_0` (zero GPU, zero cloud, zero floats, zero Mathlib)
- **Axiom Verification Mode:** `live_lean` (`in_script_live_lean_verified`)
- **Status:** `PASS` (`overall_pass = true`, `6/6` kill gates `True`)
- **Verdict Payload SHA-256:** `1969ceacdfdd2ea5c9fea2bb923cb53df26dea68147090f88ab7e8d423a2add0`

---

## 1. Pure-`Init` Lean `4.36.0` Formalization (`lean/`)

- **Toolchain & Dependencies:** `leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []`, whitelisted `lakefile.toml`, `.lake`-free source tree.
- **Public Theorem Count:** **`131 / 131` literal `[]` zero axioms** (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `grind`, `0` `bv_decide`, `0` `native_decide`).
- **Live Kernel Replay & `FullEnvAudit`:**
  - `lake build` -> `RC=0`
  - `lake env lean -DwarningAsError=true VerifyAxioms.lean` -> `RC=0` (`131/131` literal `[]`)
  - `lake env leanchecker --fresh Hist0riaAB` -> `RC=0`
  - `lake env leanchecker --fresh VerifyAxioms` -> `RC=0`
  - `FullEnvAudit` (`Lean.collectAxioms` across all compiled constants) -> `RC=0`: **`675 / 675` constants** (`505` public + `170` private; `659` literal `[]`, `16` auto-generated `[propext]` constants (`11` `.injEq` + `5` `instReprZExpr*`), **`0` `Quot.sound`**, **`0` `Classical.choice`**, **`0` `bad_other`**).

| Lean Module (`lean/Hist0riaAB/`) | Public Theorems (`[]`) | Key Proved Results |
|---|---:|---|
| `IntRingNorm.lean` | `45` | Zero-axiom Grothendieck-pair `Int` ring/order core & sparse multivariate polynomial normalizer (`zpoly_eq_of_znorm_eq`) |
| `NineChaptersQ2.lean` | `43` | Constructive 2-adic irrationality of $\sqrt{2}$; quotient-free `OrderedFieldQ2` (`QFrac`, `QS2` with inverse & constructive trichotomy); *Nine Chapters* 9.16 `(8,15,17 -> d=6)` & universal `(a+b-c)(a+b+c)=2ab`; silver threshold $t^* = 2 - \sqrt{2}$ (`t*^2 - 4t* + 2 = 0`), $r = \sqrt{2}-1$, $0 < r < t^* < 1$; universal Descartes-Soddy tangent-sphere reduction `(n+1)(r+1)^2 = 2n` over `Int` and `QS2`, strict ceiling $r < \sqrt{2}-1$ for all $n \ge 1$, exact $n=8$ witness $r=1/3$, chemistry brackets |
| `PolygonAcceleration.lean` | `18` | Liu Hui (`263 CE`) universal doubling & rationalized step identities, `1/3` elimination over `Int`/`QFrac`, `35/625` vs `36/625` (`314 4/25`); Seki (`1712`) / Aitken $\Delta^2$ universal rational cancellation for any $r \ne 1$ & exact `1/4`-coincidence factorization; al-Kāshī (`1424`) $16^k = (4^k)^2$, exact $k=27$ jump ($10^{-17} \to 10^{-35}$), and sharp $k=13$ vs $k=12$ crossover; `hist0ria#1` W12 Sharaf al-Dīn al-Ṭūsī cubic invariant `4a^3 - 27x^2(a-x) = (3x-2a)^2(3x+a)`, depressed-cubic discriminant equivalence, and nonneg-root impossibility |
| `BamanaWalshDuality.lean` | `16` | Bamana `RM(1,4)` injectivity, cardinality `32`, weight enumerator `1 + 30x^8 + x^16`, Post's affine clone `A_1` closure (`const`, `NOT`, `XOR`, affine superposition) + `AND` obstruction; exact 4-stage `FWHT_16` butterfly = matrix-vector product, universal Parseval (`16 ||v||^2`), involution (`16 v`), Boolean Parseval (`256`); **SOP-22 Exact Walsh-Hadamard Spectral Duality** (`isAffine f <-> exists u, walsh16 f u = ±16`); `bent_4` flat spectrum (`|W(u)| = 4`), non-affinity, maximal distance `d_H in {6, 10}`; `U_64 = H_4 (x) H_16` Kronecker Parseval (`64 ||v||^2`) |
| `HipparchusLaw2b.lean` | `9` | Schröder-Hipparchus recurrence `s(0..10)` reaching `s(9) = 103,049` and `s(10) = 518,859`; exact 6-count equivalence (`A281000` antidiagonal `24310+60060+18018+660+1`, Kirkman-Cayley 11-gon `[1,44,616,4004,14014,28028,32032,19448,4862]`, Narayana, convolution, bracket-forest DP); **Paired Law 2b Rescue-vs-Refusal Theorem**: Liu Hui `263 CE` exact `isqrt` bracket rescue (`7/7` figures, `CERTIFIED`) + Shen Kuo `1088 CE` exact integer power refusal (`10000^43 <= 3^361 < 10000^44`, `3^361 * 10^35 < 10000^52`, `REFUSED` on `G2` & `G1`) + Plutarch `310,952 vs 310,954` honest `OPEN_NON_UNIQUE` scoping |
| **Total** | **`131`** | **`131/131` literal `[]` (`0` axioms), `FullEnvAudit 675/675` (`0` Choice), `leanchecker --fresh RC=0`** |

---

## 2. Independent Zero-Float Python Verifier, Mutation Gate & R5 Controls

- **Verifier (`verify_hist0ria_ab.py`) & Test Suite (`test_hist0ria_ab.py`):** Pure Python stdlib (`int`, `Fraction`, `math.isqrt`, `tomllib`; `0` floats, `0` bare `assert`s, `0` host-path literals, strict LF-only JSON rejecting floats/`NaN`/`±Infinity`/duplicate keys, nested-comment/string/raw-string/interpolated-string/char-literal-aware Lean lexer, full `lean/` `.lean` tree + `Hist0riaAB.lean` + exact `VerifyAxioms.lean` structure scan, strict `lakefile.toml` dict whitelist, single-pass dup-key/keyset/empty-`stderr` live Lean output validation, strict `FullEnvAudit` accounting rejecting `Quot.sound`/`Choice`/`bad_other`/partition drift, and dynamically derived `KG1`–`KG6` kill gates).
- **Computed Mathematical Cross-Checks (`KG1`–`KG4` = `True`):**
  - Core 1: `404` primitive Pythagorean triples (`>= 315`), exact `QS2` $t^* = [2, -1]$ and $r = [-1, 1]$, `15` tangent-sphere dimensions (`n = 2..16`), exact $n = 8$ witness `r = 1/3`, chemistry 4-decimal brackets, and exact first `0.4142` dimension `n = 11,124`.
  - Core 2: `40` exact `Fraction` Liu Hui/Seki cancellation & coincidence cases, outward-rounded integer intervals at `SCALE = 10^60` up to `805,306,368`-gon (`k = 27`), raw error in `(15, 16) × 10^-18`, Liu Hui in `(4, 5) × 10^-35`, Seki in `(19, 20) × 10^-35`, sharp crossover verified at `k = 13` (`49,152` sides), and `48` al-Ṭūsī cubic invariant/discriminant checks.
  - Core 3: `32` `RM(1,4)` affine functions (`{0:1, 8:30, 16:1}`), full `1,024`-pair `XOR` + `NOT` closure, `512/512` 1-bit perturbations refused (`|W| < 16`), `bent_4` flat `|W(u)| = 4` with exact Hamming distances `[6, 10]`, and `U_64 = H_4 ⊗ H_16` Parseval & involution verified.
  - Core 4: `6/6` independent counts yield `s(9) = 103,049`; Liu Hui `263 CE` unique convention `(places=1, mode=floor)` across `12` pre-declared rules with `0/12` null passes (`CERTIFIED_TRANSFORMED_EXACT`); Shen Kuo `"52"` refused (`LAW2B_G2_DOF_EXCEEDS_CONSTRAINTS`, `3^361` in `43`-myriad bracket); Plutarch `310,952 vs 310,954` (`residual = 2`, `OPEN_NON_UNIQUE`).
- **R5 Built-In Negative Controls (`KG6` = `True`):** **`20 / 20` caught** (`R5_TAMPER_S9_103050`, `R5_TAMPER_T_STAR`, `R5_TAMPER_BENT_AS_AFFINE`, `R5_TAMPER_SHEN_KUO_52_ACCEPTED`, `R5_TAMPER_AXIOM_CHOICE`, `R5_TAMPER_AXIOM_NONZERO`, `R5_TAMPER_FULLENV_CHOICE`, `R5_TAMPER_SEKI_RATIO_1`, `R5_TAMPER_KASHI_K12`, `R5_TAMPER_JSON_DUP_KEY`, `R5_TAMPER_JSON_FLOAT`, `R5_TAMPER_BOOL_AS_INT`, `R5_TAMPER_ROOT_MODULE_OPAQUE`, `R5_TAMPER_ROOT_MODULE_EVAL`, `R5_TAMPER_LAKEFILE_LEAN_EXE`, `R5_TAMPER_FULLENV_QUOT_LEAK`, `R5_TAMPER_DUP_AXIOM_OVERWRITE`, `R5_TAMPER_NONEMPTY_STDERR`, `R5_TAMPER_CHAR_LIT_COMMENT_BYPASS`, `R5_TAMPER_JSON_NEG_INF`).
- **Mutation Gate (`aletheia mutate --guards require --max-mutants 0`):** **`209 / 209` killed (`100.0%`, `0` survivors, `verdict=PASS`)**.
- **R4 `3x -I` Parity & `aletheia audit-check`:** Bit-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error` on both `verify_hist0ria_ab.py` and `test_hist0ria_ab.py`; `aletheia audit-check` (`--lean-audit --allow-project-import Hist0riaAB --safety-scan --strict-ancestors`) `PASS` (`0` warnings, `0` leaks, `0` pycache, `0` symlinks).

---

## 3. Hardening Dossier & Protocol Artifacts

- `HIST0RIA_PR_REVIEW_PATCHES.md`: Line-pinned hardening patches for all 6 Draft PRs (`hist0ria#1`, `incentre-lattices#114`, `bayt-al-hikma#27`, `cave-expedition#38`, `math0#77`, `aletheia#145`), strictly local (zero external commits or GitHub writes).
- `AB_HISTORICAL_EXCAVATION_PROTOCOL.md`: Codified A→B Two-Phase Historical Excavation Protocol ready for `aletheia#145` and `hist0ria#1`.
- `SHA256SUMS`: Cryptographic manifest covering every source file, Lean proof, report, dossier, and `STAGE1_VERDICT.json`.
