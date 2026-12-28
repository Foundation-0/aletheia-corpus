# Brief: OPUS56_PLAY2_EIM1_CERT_AND_MATH0 (Pure-Mathematics Init-Only Lean 4.37.1 Certification & `Foundation-0/math0` Write-Up Completion)

You are executing a **pure-mathematics formal certification and write-up completion** strike using **Init-only Lean 4.37.1** (`0 sorry`, `0` custom axioms, `0 Classical.choice`, `0 Mathlib`, `leanchecker --fresh RC=0`) and zero-shared-code exact-integer Python cross-oracles.

## Scope & Strict Purity Mandate
This task is **100% pure mathematics**: Lucas sequences & greatest common divisors, finite-field binary linear codes ($\mathbb{F}_2$ tensor subspaces), integer transfer matrices & algebraic eigenvalue bounds, discrete graph Laplacians / Matrix-Tree spanning counts, exact rational inequalities, and combinatorics of binary sequences.

## Workspace & Output Root
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/`
- Ship-ready deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/`
- Main report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/OPUS56_PLAY2_EIM1_REPORT.md`
- **STRICT HYGIENE:** Zero `[REDACTED_SECRET:unix_home_path]` paths in `deliverable/`. Zero secrets. Zero em dashes (`—`) and zero internal tracking IDs in public Markdown (`deliverable/README.md`, upgraded `math0` post, `PR_BODY.md`). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` (`0/0` required!) on every public Markdown file!

## Required Primary Reading First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/EIM1_RETRO_GAP_AUDIT.md` (the 78-item audit showing the 39 `COMPLETELY_MISSING` theorems/identities from `Foundation-0/math0` post 05!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/retro_checks.py` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md` (exact algebraic statements Q1–Q9, E04, E10, E24, E30/E31, E60, E75/E76!).
3. Inspect the current live state of `Foundation-0/math0` (read-only via `gh pr view 325 -R Foundation-0/math0`, `gh pr view 341 -R Foundation-0/math0`, and `main` branch post 05) to see exactly what is already merged vs open in PRs #325/#341 so our deliverable cleanly completes ALL missing certified items without duplicating merged work!
4. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory writing discipline for any public `math0` write-up/blog post prose and README/PR body).

## Part 1: Init-Only Lean 4.37.1 Formal Certification (`leanchecker --fresh RC=0`)
Build a clean, modular, **zero-axiom Init-only Lean 4.37.1** library inside `deliverable/lean/` proving the deepest missing pure-math theorems from the EIM-1 gap audit (general proofs for all parameters where algebraic, PLUS exact certified witnesses where finite/computational — ZERO `sorry`, ZERO `axiom`, ZERO `Classical.choice`, ZERO `Mathlib`!):

1. **`E04` / `Q2` — General Lucas-Sequence Return-Grid Theorem (ALL $n \ge 1, m \in \mathbb{Z}$!):**
   For the Lucas sequence $U_0 = 0, U_1 = 1, U_{n+2} = m U_{n+1} + U_n$ and companion $V_0 = 2, V_1 = m, V_{n+2} = m V_{n+1} + V_n$:
   Prove **for ALL $n$ and $m$** (general algebraic theorem, NOT just a finite table!):
   $$g_n(m) = \gcd(U_n(m), U_{n-1}(m) - 1) = \begin{cases} |V_r(m)| & n = 2r,\ r\text{ odd} \\ \gcd(|m|, 2)\,|U_r(m)| & n = 2r,\ r\text{ even} \\ 2 & n\text{ odd},\ m\text{ odd},\ 3 \mid n \\ 1 & \text{otherwise} \end{cases}$$
   Plus explicit certified corollaries including $g_{24}(1) = 144$!
2. **`E60` / `Q7` — Singing Lear 3-Tensor Binary Linear Code Exact Theorem:**
   On $V = \mathbb{F}_2^4$ and $V^{\otimes 3} = \mathbb{F}_2^{64}$, formalize:
   $$C^\perp = (\langle \mathbf{1}\rangle \otimes V \otimes V) + (V \otimes \langle \mathbf{1}\rangle \otimes V) + (V \otimes V \otimes \langle \mathbf{1}\rangle)$$
   Prove exact dimension ($\dim C^\perp$, $\dim C$), exact minimum distance, exact dual orthogonality, exact single-error detection fraction **`12641 / 14336`** across all six-character payloads, AND the exact `64`-tag single-flip error-detection guarantee!
3. **`E30` / `E31` / `Q5` — Nonzero-Beat Transfer-Matrix & Exact Algebraic Spectral Bounds:**
   For the exact integer matrix $M_B = I + 2A + \cdots + B A^{B-1}$ and rate $R_B = \log_2 \lambda_B$:
   - Formalize the exact matrix recurrence, exact integer characteristic polynomials for $B = 2, 3, 4, 5, 6$, exact algebraic proof that $\lambda_2 = 3 + 2\sqrt{2}$ (root of $x^2 - 6x + 1 = 0$), exact rational sandwich bounds certifying $R_B$ to high precision, exact minimal polynomial $x^2 - 3x + 1 = 0$ certifying magnitude cost $\log_2((3+\sqrt{5})/2) = 2\log_2 \varphi$, and exact zero joint excess!
4. **`Q1`, `Q3`, `Q4`, `Q8`, `Q9`, `E10`, `E75/E76` — Exact Discrete & Algebraic Theorems:**
   - **`Q1`:** Exact rational bracket $\frac{96159173517946807642}{10^{20}} < \gamma_3 < \frac{96159173517946807643}{10^{20}} < \frac{26}{27}$ and certification that $27$ is the first failing denominator with the 8-digit, 4-letter preperiod!
   - **`Q3`:** Exact rooted policy count $N = \det L$ and exact $2^f$ consistent total orders for $f$ unpinned components!
   - **`Q4`:** Exact least displacement identity $p_v = (h - d_v)_+$!
   - **`Q8`:** Exact integer floors of $10^6 J$ at $m \in \{4, 8, 16, 32\}$ (`893718, 982012, 958426, 891707`) and exact global ratio **`11/4`** vs uncapped **`25/9`** at $(T, C, W, m) = (2, 11, 9, 8)$!
   - **`Q9`:** Exact Marionettes counts `20, 10, 4` at ranks `3, 4, 5`, and exact `(4, 1, z, 1, z, 5)` for $z \in \{1, 2, 3, 4\}$ distinguished by $8+z$!
   - **`E10` (relay normal form)** and **`E75/E76` (half-shifted key + one-block induction)** plus as many remaining items from the 39 `COMPLETELY_MISSING` list as can be proved cleanly to zero-axiom perfection!

Verify the Lean build strictly:
- `lake build` -> `RC=0`
- `leanchecker --fresh` (via `$HOME/.local/bin/leanchecker`) on ALL modules -> `RC=0`
- `#print axioms` audit -> ONLY standard Lean core (`[]` or `propext`/`Quot.sound` — ZERO `sorryAx`, ZERO `Classical.choice`, ZERO custom axioms — explicitly record exact axiom list in `deliverable/axiom_audit.txt`!).

## Part 2: Zero-Shared-Code Exact Python Verifier + Adversarial Mutation Tests (R4 Parity)
- Build an independent exact-integer (`int`, `fractions.Fraction`) Python verifier & adversarial falsification/tamper suite in `deliverable/verify/` covering every single theorem & explicit counterexample/boundary negation (100% parity under `python3 -I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s in library code, 0 `__pycache__`).

## Part 3: Upgraded `Foundation-0/math0` Post 05 Write-Up (`apros 0/0`)
- Draft the complete, publication-ready upgrade to the `Foundation-0/math0` EIM-1 write-up (`deliverable/math0_post05_upgrade.md` + `deliverable/README.md` + `PR_BODY.md`) folding in ALL newly certified theorems (`E04`, `E10`, `E24`, `E30/E31`, `E60`, `E75/E76`, `Q1–Q9`, bronze-dial / dots-register / binary-signal structural duals, honest scope tags, zero internal IDs, zero em dashes!) and verify EVERY public Markdown file passes `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` with `0` errors and `0` warnings!
- Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (`sha256sum -c SHA256SUMS` 100% OK).

## Report Required
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/OPUS56_PLAY2_EIM1_REPORT.md` summarizing:
- Exact theorem count, `leanchecker --fresh` exit code, exact `#print axioms` output, exact count of `COMPLETELY_MISSING` items driven from `39 -> N` (target `0` or explicit accounting of any non-mathematical / prose-only items),
- Exact Python R4 parity & tamper test results,
- Exact `apros` gate results (`0/0`),
- Recommended target branch & PR path in `Foundation-0/math0` (coordinating cleanly with open PRs #325 / #341!).
