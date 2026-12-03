# AUDIT-205-CLAUDE — Mathematical Proof Soundness, 36-Theorem Audit, & Independent First-Principles Recomputation (`Track S105`)

- **Report ID:** `AUDIT-205-CLAUDE` *(complements `verification/reports/AUDIT-205-GROK47.md` which independently verified `746/746` SEC/FR0/FR1 leaf sweep, R12+/`#2645`/`#2728` Lean lexer, live poisoned-env `24/24` `Lean 4.36.0` compilation & `#print axioms`, Gabidulin MRD `F_2`/`F_3`, and `M_{16}`/`M_{17}`/`A_{5,17}` rational Sturm chains)*
- **Date:** 2026-11-25
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s105-dual-chow-matroid-tomography/` (8 frozen files; verified 8/8 untouched, zero `__pycache__`/`.lake`, pre/post SHA-256 identical)
- **External Collaborator Provenance (Dual Cross-Family, Zero Model Identity in Prompts per `SOP-11`):**
  1. **36-Theorem Static Soundness & Non-Tautology Audit:** Claude Code (`claude 2.1.332`, `-p --strict-mcp-config --tools "Read,Grep,Glob" --effort medium`, strict single-file read-only audit of `DualChowMatroidTomography.lean`).
  2. **First-Principles Geometric & Sturm Recomputation:** xAI Grok 4.7 Build Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, session `01a21292-03de-7193-a22e-27096bb2820e`, zero shared oracle code, `python3 -I -B`).
- **Combined Cross-Family Verdict (with `AUDIT-205-GROK47`):** **`VERIFIED_WITH_MINOR_PROSE_NITS`**
  - **Mathematical & Formal Soundness:** **100% SOUND & CONFIRMED** — all 36 Lean theorems are mathematically sound, non-tautological, free of forbidden constructs (`0` `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`/`@[implemented_by]`/`@[extern]`/`opaque`), and Theorems 20–23 (`#32–#35`) are genuinely universal `∀ q : Int, 17 ≤ q` Taylor-shift certificates (already live-compiled `rc=0`, `24/24` `⊆ {propext, Quot.sound}` in `AUDIT-205-GROK47.md`). Every first-principles affine-Gabidulin integer ($A_{5,2}$ `|E|=72`, `b=4096`, `W=[1,72,2556,28392,97246,1]`, `A_{5,17}` `24,142,482` vs `436,068,361` = `18.062284×`, $r=6,q=11$, $r=7,q=7$) and Sturm root count matches the standalone oracle and frozen certificate bit-for-bit.
  - **Minor Documentation / Docstring Nits Caught (Non-Falsifying, Worth Fixing Before PR Staging if Desired):**
    1. **`REPORT.md:56` (`q^9` vs `q^{12}` wording):** States *"Lift every direction $W \in \mathcal{S}_a$ to all $q^3$ parallel affine translates $v_0 + W$, forming $b = q^{12}$ affine 3-space blocks $\mathcal{F}_a$"*. Each individual coset family $\mathcal{F}_a$ has $q^6 \cdot q^3 = q^9$ blocks (`512` at $q=2$), while $b = m \cdot q^9 = q^{12}$ (`4,096` at $q=2$) is the **global union** across all $m = q^3$ cosets (`REPORT.md:58` uses `512` and `4,096` accurately). Also clarify explicitly that the rank-$\le 2$ pairwise intersection bound (`max = 2` points) holds *within* each coset family $\mathcal{F}_a$ (independently confirmed `2,2,2,2,2,2,2,2` across all 8 cosets at $q=2$; blocks from distinct cosets $a \neq a'$ can share up to `4` points, which is harmless under BCEL Prop 3.11 because each coset is paired with a distinct auxiliary Boolean point $e_a$).
    2. **`REPORT.md:69` (`11` vs `12` auxiliary lemmas):** States `11` uncounted auxiliary lemmas; `DualChowMatroidTomography.lean` actually declares **`36`** total theorems (`24` in `#print axioms` + **`12`** helper lemmas — confirmed directly via regex scan: `THEOREMS_TOTAL=36, PRINT_AXIOMS=24, DIFF=12`).
    3. **`DualChowMatroidTomography.lean` L402–428 docstrings:** State `"PR #569 PG(7,q) dual Chow discriminant ×576"` and `"Affine Gabidulin AG(6,q) ..."` directly over hard-coded coefficient lists (`L325–328`) without repeating inside the `.lean` docstring that the matroid-flag-algebra → polynomial-coefficient derivation lives in the pure-`ℚ` Python oracle (`REPORT.md:69` already discloses this scope honestly).

---

## Part I — Exhaustive 36-Theorem Soundness & Non-Tautology Audit (`Claude Code`, Read-Only)

**Scope:** Read ONLY `DualChowMatroidTomography.lean` (no edits, no shell commands; live `Lean 4.36.0` compilation & `#print axioms` verified independently in `AUDIT-205-GROK47.md`).

### 1. Headline Findings
1. **36 theorems total (`24` listed in `#print axioms` at L473–496 + `12` helper lemmas).** All 12 unlisted helpers are called by the listed theorems, so their axioms are transitively audited. Nothing is hidden.
2. **Zero forbidden constructs:** No `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, `@[implemented_by]`, `@[extern]`, or `opaque`. All definitions use structural recursion; `Decidable.em` (L201) uses decidable `Int` equality, not `Classical.choice`.
3. **Zero tautologies or vacuous hypotheses:** Every hypothesis is satisfiable (e.g., `(g₀, g₁, g₂) = (1, 0, 1)` at `x = -1`), and no theorem echoes its hypothesis.
4. **Honest scope boundary:** What Lean proves is polynomial algebra, sum-of-squares positivity over $\mathbb{Z}$, `gaussQ` identities, and genuine universal `∀ q : Int, 17 ≤ q` negativity of the 4 hard-coded polynomial lists (`L325–328`) via verified `shiftFast` + kernel `decide`. Linking those 4 coefficient lists to the matroid flag algebra and extending sum-of-squares positivity from $\mathbb{Z}$ to $\mathbb{R}$ are external to `.lean` (as `REPORT.md:69` explicitly states, though docstrings at `L402–428` should echo this caveat).

### 2. Theorem-by-Theorem Audit Table (`DualChowMatroidTomography.lean`)

| # | Theorem | Line | Scope | Proof Mechanism | Non-Tautological? | `#print axioms`? |
|---|---|---|---|---|---|---|
| 1 | `evalP_addP` | 58 | `∀ p r x` | induction, `simp`, `omega` | Yes: ring hom `+` | ✓ |
| 2 | `evalP_scaleP` | 70 | `∀` | induction, `rw` | Yes | ✓ |
| 3 | `evalP_negP` | 78 | `∀` | induction, `omega` | Yes | ✓ |
| 4 | `evalP_mulP` | 87 | `∀` | induction (#1, #2) | Yes: ring hom `*` | ✓ |
| 5 | `evalP_shiftP` | 98 | `∀` | induction | Yes: Taylor shift | ✓ |
| 6 | `evalP_nonneg_of_coeffs_nonneg` | 110 | `∀, x ≥ 0` | induction | Yes | ✓ |
| 7 | `evalP_pos_of_coeffs_pos` | 122 | `∀, p ≠ []` | case split (#6) | Yes (`hne` needed) | ✓ |
| 8 | `neg_of_shifted_neg_coeffs_pos` | 135 | `∀` | #5, #7 | Yes (unused downstream; #31 uses `shiftFast`) | ✓ |
| 9 | `sq_nonneg'` | 146 | `∀ a` | case split | Yes | — |
| 10 | `sq_pos_of_ne_zero` | 155 | `∀ a ≠ 0` | case split | Yes | — |
| 11 | `pos_of_mul_pos_left` | 164 | `∀` | `Int.lt_of_mul_lt_mul_left` | Yes | — |
| 12 | `quad_sos_identity` | 168 | `∀` | `simp` + `omega` | Yes: `4a(ax²+bx+c) = (2ax+b)² + (4ac−b²)` | — |
| 13 | `quad_pos_of_neg_disc` | 177 | `∀ x ∈ ℤ` | #12, #9, #11 | Yes | ✓ |
| 14 | `quartic_sos_identity` | 186 | `∀` | `simp` + `omega` | Yes | — |
| 15 | `dual_chow_quartic_pos` | 196 | `∀ g₀ g₁ g₂, x ∈ ℤ` | case `x=0`, else SoS | Yes | ✓ |
| 16 | `dual_aug_quintic_root_only_neg_one` | 216 | `∀ x ∈ ℤ` | `Int.mul_eq_zero`, #15 | Yes (note `ℤ` only; `ℝ` noted in header L7–9) | ✓ |
| 17 | `rank_four_factorization` | 228 | `∀` | `simp`, `omega` | Yes | ✓ |
| 18 | `rank_four_disc_identity` | 236 | `∀` | `simp`, `omega` | Yes: `(2g₀+g₁)² − 4g₀² = g₁(4g₀+g₁)` | ✓ |
| 19 | `rank_four_disc_nonneg` | 244 | `∀ g₀, g₁ ≥ 0` | #18 | Yes | ✓ |
| 20 | `quartic_gamma_coeffs` | 249 | `∀` | `simp`, `omega` | Yes: `[g₀, 4g₀+g₁, 6g₀+2g₁+g₂, 4g₀+g₁, g₀]` | ✓ |
| 21 | `rank_six_factor` | 261 | `∀` | `simp`, `omega` | Yes: deg-5 γ-expansion has factor `(1+x)` | — |
| 22 | `rank_six_only_root_neg_one` | 269 | `∀ x ∈ ℤ` | #21, #16 | Yes (same `ℤ`-scope note as #16) | ✓ |
| 23 | `gaussQ_zero_right` | 286 | `∀` | `cases`, `rfl` | Yes | — |
| 24 | `gaussQ_one_mul` | 289 | `∀ q n` | induction | Yes: `(q−1)[n]_q = qⁿ − 1` | ✓ |
| 25 | `gaussQ_eq_zero_of_lt` | 300 | `∀` | induction | Yes | ✓ |
| 26 | `gaussQ_self` | 314 | `∀` | induction | Yes | ✓ |
| 27 | `evalP_shiftAdd` | 347 | `∀` | induction | Yes | — |
| 28 | `evalP_shiftStep` | 363 | `∀` | `cases`, #27 | Yes | — |
| 29 | `evalP_shiftFast` | 374 | `∀` | induction, #28 | Yes: fast Taylor shift correctness | — |
| 30 | `all_pos_of_all_gt_zero` | 382 | `∀` | induction | Yes (`Bool` → `Prop` bridge) | — |
| 31 | `neg_of_shiftFast_neg_coeffs_pos` | 393 | `∀` | #29, #7, #3 | Yes: core certificate lemma | — |
| 32 | `pr569_Hstar_disc_neg_for_all_q_ge_17` | 403 | **`∀ q ≥ 17` (`ℤ`)** | #31 + kernel `decide` (44 coeffs) | Genuine universal `∀ q ≥ 17` for L325 literal | ✓ |
| 33 | `pr569_Fstar_disc_neg_for_all_q_ge_17` | 409 | **`∀ q ≥ 17` (`ℤ`)** | #31 + kernel `decide` (44 coeffs) | Genuine universal `∀ q ≥ 17` for L326 literal | ✓ |
| 34 | `affine_gabidulin_Hstar_disc_neg_for_all_q_ge_17` | 415 | **`∀ q ≥ 17` (`ℤ`)** | #31 + kernel `decide` (36 coeffs) | Genuine universal `∀ q ≥ 17` for L327 literal | ✓ |
| 35 | `affine_gabidulin_Fstar_disc_neg_for_all_q_ge_17` | 421 | **`∀ q ≥ 17` (`ℤ`)** | #31 + kernel `decide` (36 coeffs) | Genuine universal `∀ q ≥ 17` for L328 literal | ✓ |
| 36 | `affine_gabidulin_strictly_smaller_ground_set` | 427 | **`∀ q ≥ 2` (`ℤ`)** | multiply by `(q−1)`, #24, `omega` | Yes (`q⁶+q³ < [8]_q + q⁴`) | ✓ |

*(Lean toolchain fragility note: `simp only [Int.mul_comm, ...]; omega` at L174/193/233/241/258/266 and trailing `rfl` after `rw` at L311–312/319–320 are fine on pinned Lean `4.36.0` but may need minor tactic updates on future Lean upgrades.)*

---

## Part II — Independent First-Principles Geometric & Sturm Recomputation (`Grok 4.7 Build Fast`, Zero Shared Code)

Built all `4,096` affine 3-space blocks directly in $\mathbb{F}_8^2$ ($\mathbb{F}_8 = \mathbb{F}_2[x]/(x^3+x+1)$) and derived general-$q$ Whitney/flag/$\gamma$/Sturm invariants directly from geometric flag formulas without importing the repo oracle:

### 1. Finite $A_{5,2}$ Exhaustive Construction (`|E| = 72`)
| Quantity | Independently Recomputed Value | Matches Oracle & Cert? |
|---|---|---|
| $|E(A_{5,2})|$ | $2^6 + 2^3 = 72$ | EXACT |
| Distinct graph 3-spaces / total blocks | $512$ / $4,096 = 2^{12}$ | EXACT |
| Whitney $W_0, \dots, W_5$ at $q=2$ | `[1, 72, 2556, 28392, 97246, 1]` ($W_4(2) = 97,246$) | EXACT |
| Collapsed flag-$h$ at $q=2$ | `[1, 128262, 1954964, 2757770, 411691]` | Recomputed directly |
| $\gamma(H^*)(A_{5,2})$ / $\gamma(F^*)(A_{5,2})$ | `[411691, 2711031, 865899]` / `[411691, 2757770, 1018505]` | Recomputed directly |
| Within-coset max block intersection ($a=0..7$) | `2, 2, 2, 2, 2, 2, 2, 2` (affine line $\implies \text{rank} \le 2$) | EXACT (all 8 cosets!) |
| Cross-coset max block intersection (all `4,096` blocks) | `4` (distinct $e_a \neq e_{a'}$ under BCEL Prop 3.11) | Noted for `REPORT.md:56` clarity |

### 2. General-$q$ & Higher-Rank Families ($r \in \{5, 6, 7\}$)
- **$A_{5,17}$ vs $M_{17}$:** $|E(A_{5,17})| = 17^6 + 17^3 = 24,142,482$; $|E(M_{17})| = [8]_{17} + 17^4 = 436,068,361$; exact ratio `436068361 / 24142482` (`18.062284×`).
  - $\gamma(H^*_{A_{5,17}}) = (15349600526709754544356,\; 7671555032664686456016,\; 971618705289721182159)$
  - $\Delta_{H^*} = -803079342701737648941812651155060982786160 < 0$ (Sturm: **`0` real roots**)
  - $\Delta_{F^*} = -801221140302196159085049505807058587771120 < 0$ (Sturm: **`0` real roots**)
- **Rank 6, $q = 11$:** $|E(A_{6,11})| = 214,373,522$ vs $|E(M_{6,11})| = 2,593,903,511$ (`12.0999×`); $\Delta_{\gamma(H^*)} = -77101664563512604890740431783951927113095847920964911888785671 < 0$ (Sturm **`0`**; Newton $g_1^2 \ge 2 g_0 g_2$ holds while $g_1^2 < 4 g_0 g_2$).
- **Rank 7, $q = 7$:** $|E(A_{7,7})| = 282,492,056$ vs $|E(M_{7,7})| = 2,306,998,849$ (`8.1666×`); cubic $\gamma$-discriminant `< 0` (`-77376557159269251524...`), Sturm **`1`** real root, BOTH Newton inequalities ($g_1^2 \ge 3 g_0 g_2$, $g_2^2 \ge 3 g_1 g_3$) hold!
- **Oracle & Certificate Parity:** `python3 -I -B s105_dual_chow_matroid_oracle.py --standalone --json` exited `0`, empty stderr, matching `certificate_sha256` & `payload_sha256` of frozen `s105_dual_chow_matroid_certificate.json` and matching every recomputed integer field-for-field.
- **On-Disk Stability:** `8/8` frozen files, `0` `__pycache__`/`.lake`/extra files, pre/post SHA-256 maps identical.

*(Note: In Part II's script, Grok's standalone `lean --stdin` probe appended unqualified `#print axioms <name>` without the `DualChowMatroidTomography.` namespace prefix, causing `lean_rc=1`; live `Lean 4.36.0` compilation & `24/24` `#print axioms` verification were already executed cleanly with `rc=0` under poisoned env in `AUDIT-205-GROK47.md`!)*
