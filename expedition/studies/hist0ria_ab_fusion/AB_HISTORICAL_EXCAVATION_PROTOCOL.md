# The A → B Two-Phase Historical Excavation Protocol

**Purpose:** Formal methodology specification (ready for adoption inside `Foundation-0/aletheia/domains/history-of-science-and-transmitted-sources.md` and `Foundation-0/hist0ria/METHOD.md`) unifying **Phase A** (rapid native-terms historical discovery and Law 2b screening) with **Phase B** (primary-source closure, Pure-`Init` Lean 4 formalization, 100% mutation gating, blinded multi-architecture audit, and `SOP-22` forward operator unlocks).

---

## 1. Architectural Motivation: Why Two Phases?

Historical scientific excavations fail in two opposite ways:
1. **Premature formalization without native-terms reading (anti-Law 5):** Modern formulas projected onto transmitted figures misdiagnose intentional rounding conventions as "errors" (e.g., Liu Hui's `267,949,193,445` vs unrounded `267,949,192,431`) or accept post-hoc fits that contradict the text (e.g., Shen Kuo's small-print `"52"` vs main text `"43"`).
2. **Un-hardened discovery drafts (anti-Law 1 / Law 4):** Exploratory studies often leave recalled figures unverified against primary editions (`F5` Plimpton 322, `F6` Jing Fang), skip CI coverage for `studies/` directories, leave `aletheia mutate` `NOT_SHOWN`, or check universal identities only on finite grids.

The **A → B Protocol** separates rapid excavation from formal hardening while binding them with a strict, auditable promotion contract.

---

## 2. Phase A — Native Excavation, Paired Law 2b Screening & Hub-and-Spoke Routing

Every new historical excavation enters in **Phase A** (novelty tier `N0` known mathematics / historical reconstruction unless a genuinely new mathematical bridge is proved):

### Stage A1: `OWN_TERMS_FIRST` Capture (Law 5)
1. Record the source tradition's **native units, naming, edition, and operational procedure** before writing any modern formula (e.g., Liu Hui's *cun* and *hu* and "discarding remaining fraction"; *Nine Chapters* 9.16 *gougu* diameter; Bamana `GF(2)^4` figures; Hipparchus's *sumpeplegmena* in Plutarch).
2. Tag EVERY datum in the certificate and report with explicit provenance:
   - `Source-checked`: directly read from a named primary edition or digitized critical text (URL + section/line recorded).
   - `Computed`: derived by exact arithmetic in the standalone verifier.
   - `Reading`: structural or editorial interpretation (explicitly scoped; never counted as an independent datum).
   - `Recalled`: entered from memory without reading the primary text. **Hard Gate:** Any `Recalled` item MUST carry `PROVISIONAL_RECALLED` / `SOURCE_CHECK_REQUIRED` status and is **ineligible** for Phase B promotion or Law 2b certification.

### Stage A2: Zero-Float Exact Verifier & R4 Isolation
1. Implement all arithmetic in pure Python stdlib exact integers (`int`), exact rationals (`fractions.Fraction`), and integer square roots (`math.isqrt`) with outward-rounded integer intervals when approximating irrational constants ($\pi$, $\sqrt{2}$).
2. Enforce strict AST and runtime hygiene:
   - `0` IEEE-754 floats (`parse_float` rejected in JSON; no `float()` / `/` float division),
   - `0` bare `assert`s (use explicit fail-closed `require(cond, code, msg)` guards so `-O` never strips checks),
   - LF-only UTF-8 (`\r` rejected), canonical sorted JSON with `allow_nan=False`, duplicate-key rejection (`object_pairs_hook`), and SHA-256 payload digest,
   - Bit-identical stdout/exit across all three isolated Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).

### Stage A3: Paired Law 2b Rescue-vs-Refusal (`G0`–`G3`)
Whenever a transmitted figure disagrees with the unrounded modern value:
1. **Map candidate transformations onto pre-declared morphism families** (`T1_GAUGE_SIMILARITY` rescaled constant/unit, `T2_AFFINE_BREGMAN` tabulated offset, `T3_METRIC_CHART` notation conversion, `T6_SUBSPACE_PROJECTION` table partition, `T7_ORDER_DOMAIN_RESIDUAL` rounding/truncation order). Scribal slips are explicitly classified as non-morphism `1`-DoF-per-datum candidates.
2. **Apply strict `G2` constraint accounting:**
   - Derived quantities (e.g., `quarter_48 = side_48 // 4`) do **not** double-count as independent constraints.
   - Mathematical identities evaluated on synthetic grids (e.g., `138` rational rotation check points) are **not** empirical manuscript constraints.
   - Free parameters must be calibrated on a subset (e.g., Liu Hui's `12`-gon) and evaluated on strictly held-out transmitted figures (`24-, 48-, 96-gon`, `dof = 2 < constraints = 3`).
3. **Require paired rescue-vs-refusal calibration:** Every methodology pack or Law 2b study must exhibit:
   - A **Rescued** case passing `G0` (literal failure proved), `G1` (transformed match + null panel `N >= 10` with false-pass rate `<= max_null_rate`), and `G2` (`dof < constraints`) — e.g., Liu Hui `263 CE` (`0/12` nulls -> `CERTIFIED_TRANSFORMED_EXACT`).
   - A **Refused** case failing `G2` and/or `G1` — e.g., Shen Kuo `1088 CE` small-print `"52"` (`dof = 1 >= constraints = 1`, `9/50` nulls -> `REFUSED`).
   - An **Honest Open / Non-Unique** case where multiple competing candidates fit a single datum — e.g., Plutarch's `310,952 vs 310,954` (`OPEN_NON_UNIQUE`).

### Stage A4: Hub-and-Spoke Routing (`SOP-18`)
1. Record the cross-tradition excavation in the hub repository (`Foundation-0/hist0ria`) with typed bridges (`Same object`, `Instance`, `Same tool`, `Reading`, `Portal`).
2. Route domain-specific studies to their home repositories (`incentre-lattices`, `bayt-al-hikma`, `cave-expedition`, `math0`, `aletheia`) as zero-conflict additions under `studies/` or `domains/`.
3. **Merge-order rule:** Freeze and merge the hub PR (`hist0ria`) before finalizing spoke commit pins (`evidence/EXTERNAL_EVIDENCE.md`) so mutual draft citations never drift.

---

## 3. Phase B — Formal Hardening, Pure-`Init` Lean Lift & Forward Unlock

Promoting a Phase A study from `Draft` to `VERIFIED` requires passing all five Phase B gates:

### Stage B1: Primary-Source Closure (Law 4)
1. Zero `Recalled` figures may remain in any promoted claim: replace every `Recalled` table with a byte-checked critical edition (e.g., Robson 2001 for Plimpton 322; *Hou Han shu* 律曆志上 for Jing Fang's 60-pitch table) or quarantine the item as `PROVISIONAL_RECALLED`.
2. Record unread secondary literature that could supersede an interpretation (e.g., Hayashi 1997 for Āryabhaṭa's 5 sine entries) as an explicit blocking condition (`CONDITIONAL_PENDING_<REF>`).

### Stage B2: Pure-`Init` Lean `4.36.0` Universal Lift
1. Lift finite Python checks into **universal** machine-checked theorems in Pure-`Init` Lean `4.36.0` (`leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []`, whitelisted `lakefile.toml`, zero Mathlib).
2. Enforce the strict Pure-`Init` axiom hygiene gate:
   - **Zero** `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `native_decide`, `grind`, `bv_decide`, `unsafe`, `partial def`, `set_option`.
   - Prefer **literal `[]` zero axioms** (Grothendieck-pair `IntRingNorm` polynomial reflection + quotient-free `QFrac`/`QS2` + `match` on `Bool` instead of `ite`/`BEq Int`).
3. Verify ALL four independent Lean checks in an isolated clean temporary directory (keeping target `lean/` free of `.lake/` binaries):
   - `lake build` (`RC=0`),
   - `lake env lean -DwarningAsError=true VerifyAxioms.lean` covering 100% of public theorems (`RC=0`),
   - `FullEnvAudit` (`Lean.collectAxioms` across 100% of public AND `_private.*` constants: `choice_leaks == 0`, `bad_other == 0`, `RC=0`),
   - `lake env leanchecker --fresh <RootLib>` and `lake env leanchecker --fresh VerifyAxioms` (`RC=0`).

### Stage B3: 100% Mutation Gate (`--guards`) & CI Coverage
1. Structure verifiers with explicit `compute_*` + parameterized `validate_*` separation so every `require(...)` guard and boundary comparison is reachable and independently testable.
2. Execute `aletheia mutate <verifier.py> --work-root . --guards <guard_fn> --max-mutants 0 --test-cmd "python3 -I -B <test_suite.py>"` and require **100.0% kill rate** (`0` survivors, `truncated=False`, `null_mutant=PASS`).
3. Wire EVERY `studies/` verifier and test suite into repository CI (`Makefile` + `.github/workflows/*.yml`) across Python `3.11 / 3.12 / 3.13` and `3x -I` modes, plus `aletheia audit-check --lean-audit --safety-scan --strict-ancestors`.

### Stage B4: Blinded Multi-Architecture Adversarial Audit (`SOP-11`)
1. Before undrafting any public PR or publishing to a public repository, submit the complete self-contained artifact bundle (`lean/`, verifier, tests, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SHA256SUMS`) for blinded external review by independent model architectures.
2. Remediate every P0/P1 finding to `0` open issues, re-running live Lean + `mutate` + `3x -I` + `audit-check` after every patch.

### Stage B5: `SOP-22` Forward Operator Unlock (Law 5 — Zero Numerology)
A Phase B study achieves a **Forward Unlock (`N1`)** ONLY when the excavated historical structure maps onto a modern computational/physical operator via an **exact algebraic isomorphism, spectral duality, or obstruction theorem** — never via numerical coincidence or metaphor:
- **Example 1 (`incentre-lattices#113 × #114`):** *Nine Chapters* 9.16 right-triangle incircle on $(\sqrt{2}, \sqrt{2}, 2)$ inside `OrderedFieldQ2` yields the exact silver-ratio polytope threshold $t^* = 2 - \sqrt{2}$ (`qsApexC`) and proves the Descartes-Soddy simplex hole $(n+1)(r+1)^2 = 2n$ approaches $r = \sqrt{2}-1$ strictly from below for all $n \ge 1$.
- **Example 2 (`bayt-al-hikma#26 × #27`):** Liu Hui's `1/3` rule and Seki's $\Delta^2$ operator lift via `IntRingNorm` into universal rational cancellation theorems, quantifying exact finite-radix sensitivity ceilings ($2\times$ / $7\times$) and exact $4^k \to 16^k$ crossover ($k = 13$).
- **Example 3 (`cave-expedition#38 × holoemit`):** Bamana `GF(2)^4` geomancy (`RM(1,4)`, Post's affine clone `A_1`) is characterized by the exact integer `FWHT_16` spectral duality theorem $f \in \mathrm{RM}(1,4) \iff \exists u, |W_f(u)| = 16$ (`Parseval = 256`), dual to flat-spectrum `bent_4` ($|W(u)| = 4$, $d_H \in \{6, 10\}$), and lifts via $U_{64} = H_4 \otimes H_{16}$ directly into warp-synchronous `holoemit` PTX kernels.

---

## 4. Promotion Checklist (Phase A → Phase B Gate Table)

| Gate | Requirement | Pass Criterion |
|---|---|---|
| `G-A1` | Native terms & edition provenance | `0` unlabeled data; `0` `Recalled` items in promoted claims |
| `G-A2` | Exact verifier & `3x -I` parity | `0` floats, `0` bare asserts, bit-identical `-I -B` / `-I -O -B` / `-I -B -W error` |
| `G-A3` | Paired Law 2b calibration | Rescued (`G0–G2` pass) + Refused (`G1`/`G2` fail) + Honest Open documented |
| `G-B1` | Pure-`Init` Lean `4.36.0` | `lake build RC=0`, `0` Choice in `FullEnvAudit`, `leanchecker --fresh RC=0` |
| `G-B2` | R5 Mutation Gate | `aletheia mutate --guards ... --max-mutants 0` = **100.0% kill rate** |
| `G-B3` | Repo hygiene & CI | `aletheia audit-check --lean-audit --safety-scan --strict-ancestors PASS`; CI executes `studies/` |
| `G-B4` | Blinded audit & receipts | `STAGE1_VERDICT.json` (`--check` parity), `STAGE1_REPORT.md`, `SHA256SUMS`, `0` host-path/internal leaks |
