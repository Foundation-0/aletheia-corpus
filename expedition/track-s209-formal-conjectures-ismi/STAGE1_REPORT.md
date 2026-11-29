# Track S209 Stage-1 Verification Report (`EXP-Q106a`)

## Overview & Execution Provenance
- **Track / Experiment / Priority:** `S209` / `EXP-Q106a` / `smith_priority_q = 904689/280000`
- **Oracle Class / Mode:** `exact` (`cpu_only_pure_q_and_pure_init_lean436`)
- **Lean Verification Mode:** `live_lean_verified` (`axiom_verification_mode = live_lean_kernel_and_pinned_log`, `live_lean_executed = True`)
- **Overall Pass:** `True` (`R5 killed: 20/20`)
- **PREREG SHA-256:** `e89634491790067981dc9b1e9e8257e8776ff3951a8a414f1c43f093c8170205`
- **Payload SHA-256:** `185ba31a6bdab56134ce7f291382dec322fe14bd5d363f7dd38bb00bef907fd5`

## Kill-Gate Scorecard
| Kill Gate | Status |
| :--- | :--- |
| `ismi_openiti_heritage_verified` | `True` |
| `lean_zero_axioms_21_of_21` | `True` |
| `luminabench_plus4_witnesses_verified` | `True` |
| `pure_q_ast_and_r5_and_audit_pass` | `True` |
| `sidon_singer_c1a_oqp_verified` | `True` |

## Part A — Pure-`Init` Lean `4.36.0` Kernel Audit
- **Toolchain / Packages:** `leanprover/lean4:v4.36.0` / `packages = 0` (`lakefile_validated = True`)
- **Live Lean Kernel Check:** `live_lean_verified` (isolated temp `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `RC=0`, target `.lake`-free)
- **Zero-Axiom Theorems:** `21/21` (`Classical.choice=0`, `propext=0`, `Quot.sound=0`, `sorryAx=0`)
- **`ConjecturesAndHeritage.lean` SHA-256:** `2766bcbf0a933cc1df82c993bb6c1f20a88ad889cda606c5a6d5dc0aaf2fa911`
- **`VerifyAxioms.lean` SHA-256:** `f1c7d428494bf92f30a2ac81372934bb0bea6408980a28ca9623390d0b5c0889`
- **`axiom_audit.log` SHA-256:** `6f9f43acb7d0aff73516a0956740f1c54a257b1dc03d9ded08871b2b5cf621c0`

## Part B — Pillar 1 (`formal-conjectures` / `erdosproblems` / `OQP #23`)
- **Singer Difference Sets Verified (`Z/(q^2+q+1)Z`):** `q in [2, 3, 4, 5, 7]`
- **Erdős-Turán `N=11` Sharpness:** `[0, 1, 4, 9, 11]` (`erdos_turan_gap_sharp_at_n11=True`)
- **`C1a` 24-bin Lean Witness:** `C_1a <= 1112/675` (`<= 33/20`)
- **`C1a` 1319-bin AlphaEvolve V2 (`10^6` exact Q):** `23131646967312383/15388639436412025` (`323/250 < C1a <= 1879/1250`)
- **`OQP #23` (`d=2` Bloch Tetrahedral ETF):** off-diagonal `|<psi_i|psi_j>|^2 = 1/3` (`Welch = 1/3`, frame potential `8/1`, cleared sum `192`)

## Part C — Pillar 2 (`LuminaBench +4` 2026-11-28 Solves)
- **`unit-diameter-v2`:** BFS diameters `n=2..6` = `[1, 4, 8, 12, 19]`, `64` order-`36` eliminations max moves `972 <= 1260`, `A136184(36) = 1434`
- **`consecutive-cycle-diameter-v2`:** `253` graphs (`n <= 24`, `80201` ordered pairs), `conj18Diam(10,5) = 3`
- **`heisenberg-distance-clt`:** `13` Cayley BFS groups `d in [1, 4]` (`5421` vertices) + DP histograms `H_14(Z/2)` (`diam=28`, `mode=14`), `H_7(Z/4)` (`diam=42`, `mode=21`)
- **`rank-two-prime-power`:** `625` `q=3` differential DP-vs-brute controls + `q in [5, 7, 25, 49]` sharp `4q-4` lower vs `4q-3` extensions (`q<=7` all nonzero classes mod `q^2` checked)

## Part D — Pillar 3 (`SOP-16` `ISMI` / `OpenITI` Heritage)
- **Al-Karajī (`ISMI /person/76981`, `/text/97990`):** `sum(k^3) = (sum k)^2` verified `n=0..40` (`41` cases + universal Lean induction)
- **Al-Samawʾal (`ISMI /person/24831`, `/text/102132`):** `Z`-indexed Laurent table multiplication (`26` eval points + universal Lean theorem)
- **Ibn al-Haytham (`ISMI /person/74095`, `OpenITI 0430IbnHaytham.Manazir.ALCorpus00006-ara2`):** `30 * sum(k^4) = n(n+1)(2n+1)(3n^2+3n-1)` verified `n=0..40` (`ibn_al_haytham_brief_typo_15_rejected=True`)

## AST Hygiene & Law 5 Negative Bounds
- **AST & Safety Hygiene:** `float=0`, `div=0`, `pow=0`, `assert=0`, `banned_imports=0`, `unix_home_leaks=0`
- **Law 5 Brief Erratum Caught:** The brief stated `15 * sum(k^4) = n(n+1)(2n+1)(3n^2+3n-1)`; the mathematically exact factor is **`30`** (formalized universally in Lean & checked in pure `Q`, with denominator `15` explicitly killed by formula failure `IBN_HAYTHAM_CLOSED` in R5 `r5_ibn_al_haytham_brief_typo_denom15` and schema guard `IBN_HAYTHAM_BAD_DENOM`).
- **Scope Limitations:** Open asymptotic conjectures (`B_2[1]` `k <= sqrt(N) + O(N^(1/4))`, true infimum `C_1a in [1.292, 1.50286286]`, Zauner `d`-dimensional SIC-POVM existence) are NOT falsely claimed; verified artifacts establish zero-axiom universal algebraic cores and finite constructive bounds.

## Progression Tiers (`N0 / N1 / N2`) & External CLI Scope
- **`N0` (Core Proofs & Pure-Q Verifier):** PASS (live isolated `lake build` + `leanchecker --fresh` `RC=0` + `21/21` `0`-axiom proofs).
- **`N1` (In-Script Adversarial & AST Scope):** IN_SCRIPT_PASS (`20/20` R5 must-fail killed, `0` AST float/div/pow/assert); `aletheia mutate` is an external CLI gate (`['3x_python3_I_bit_identical_check', 'aletheia_mutate_max_mutants_0', 'aletheia_audit_check']`).
- **`N2` (External CLI Publication Scope):** VERIFY_VIA_EXTERNAL_CLI (`['3x_python3_I_bit_identical_check', 'aletheia_mutate_max_mutants_0', 'aletheia_audit_check']` must be run outside `--write`/`--check`).

| Promotion Target | Module / Theorem Slice | Role |
| :--- | :--- | :--- |
| **`Foundation-0/math0`** | `ConjecturesAndHeritage.lean` (Pillars 1 & 2: `sidon_*`, `singer_*`, `c1a_*`, `oqp23_*`, `unit_diameter_*`, `consecutive_cycle_*`, `heisenberg_*`, `rank_two_*`) | Zero-Mathlib `Init`-only algebraic cores & finite constructive witnesses |
| **`Foundation-0/bayt-al-hikma`** | `ConjecturesAndHeritage.lean` (Pillar 3: `al_karaji_*`, `al_samawal_*`, `ibn_al_haytham_*`) | Classical Arabic algebra & summation heritage linked to `ISMI` / `OpenITI` primary URIs |
