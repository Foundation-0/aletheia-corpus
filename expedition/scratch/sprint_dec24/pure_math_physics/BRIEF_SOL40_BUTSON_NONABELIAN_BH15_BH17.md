# Package Sealed Study: Exhaustive Non-Abelian Bordered Group Cores for BH(15, 12) and BH(17, 12)

## Authoritative Inputs (Read In Full First!)
1. Primary mathematical proof & results (§7 "Butson cores beyond abelian groups"):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra92_fallback_witt_mod4/ASTRA92_BATCH2_FULL_REPORT.md`
2. Reference exact verifier (`butson()` and `cores()`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra92_fallback_witt_mod4/verify_fallback_batch2.py`
3. Mandatory external writing skill (READ BEFORE writing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Mission
Build a completely self-contained, public, 9-file sealed study bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17/`

Exact 9 files (NO extra files, NO `__pycache__`, NO `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_butson_nonabelian.py` (primary verifier)
4. `independent_oracle.py` (zero-shared-code independent oracle)
5. `mutate_butson_nonabelian.py` (strictly paired semantic mutation + certificate-tamper + dynamic crash-accounting suite)
6. `verify_bundle.py` (self-contained bundle verifier & resealer supporting `--root <dir> --check` and `--root <dir> --seal`)
7. `CERTIFICATES.json` (canonical exact certificates, integer/rational representations only — zero JSON floats)
8. `BUNDLE_RECEIPT.json` (sealed runtime receipt — zero hardcoded constant metrics; real measured runtime & counts)
9. `SHA256SUMS.txt` (LF-only SHA-256 manifest of the 8 other files)

## Mathematical Content (Exact, Zero Overclaiming!)
Prove and exhaustively verify that **no bordered group core exists for Butson Hadamard matrices $BH(15, 12)$ or $BH(17, 12)$ over any group of order 14 or 16** (covering every abelian and every non-abelian group of orders 14 and 16, extending prior bordered abelian-core results):
1. **Bordered Group-Core Equation:** For a normalized bordered core over a finite group $G$ of order $N-1$ with entries in $\mu_{12} = \langle \zeta_{12} \rangle$ ($\zeta_{12}^4 - \zeta_{12}^2 + 1 = 0$, integral basis $1, z, z^2, z^3$), the group-ring element $c = \sum_{g \in G} c_g g \in \mathbb{Z}[\zeta_{12}][G]$ satisfies $\sum c_g = -1$ and $c c^* = N \cdot 1_G - \sum_{g \in G} g$. State honestly that this rules out bordered group cores (including both left/right and inverse conventions by relabeling), NOT unrestricted non-group-core Butson matrices.
2. **Exact Index-2 Abelian Half Reduction:**
   - Every group of order 14 ($C_{14}, D_{14}$) has an index-2 abelian subgroup $K \cong C_7$.
   - Every group of order 16 (all 14 isomorphism classes: 5 abelian and 9 non-abelian!) has an index-2 abelian subgroup $K \in \{C_8, C_4 \times C_2, C_2^3\}$ (prove this explicitly in `MANUSCRIPT.md` via Sylow/center/maximal-subgroup structure!).
   - Writing $c = e + o g$ for $g \notin K$, conjugation $\alpha(x) = g x g^{-1} \in \mathrm{Aut}(K)$ with $\alpha^2 = \mathrm{id}$, and $h = g^2 \in K$ with $\alpha(h) = h$, derive the exact decoupled necessary & sufficient conditions:
     - $s_e + s_o = -1$, $|2 s_e + 1|^2 = N$ (norm condition in $\mathbb{Z}[\zeta_{12}]$),
     - $(e e^* + o o^*)_j = -1$ for all $j \in K \setminus \{0\}$,
     - $R_j + \overline{R_{-\alpha(j) - h}} = -1$ for all $j \in K$, where $R = e \cdot \alpha(o^*)$.
3. **Exact Exhaustive Verification + Positive Control:**
   - Exact positive control at $N = 7$, $K = C_3$ (order 6 groups $C_6, S_3$): ordered half pool `78`, involutory automorphisms `2`, normalized candidate pairs `4`, hits `4` — AND explicitly exhibit & directly verify an actual $7 \times 7$ bordered $BH(7, 12)$ matrix $H H^* = 7 I_7$ in $\mathbb{Z}[\zeta_{12}]$ (both engines!).
   - Exhaustive nonexistence at $N = 15$, $K = C_7$: ordered half pool `282,240`, involutory automorphisms `2`, normalized candidate pairs `0`, hits `0`.
   - Exhaustive nonexistence at $N = 17$, $K \in \{C_8, C_4 \times C_2, C_2^3\}$: ordered half pool `2,657,032`; automorphisms `(4, 6, 22)`; normalized candidate pairs `(624, 832, 2688)`; hits `(0, 0, 0)`.
   - Also explicitly classify & verify in code all 14 isomorphism classes of groups of order 16 (and 2 of order 14) showing every single group is covered by at least one tested $(K, \alpha, h)$ triple!

## Two Zero-Shared-Code Exact Engines
Define "primary verifier" and "independent oracle" clearly on first use in `README.md` and `MANUSCRIPT.md`.
- **Primary verifier (`verify_butson_nonabelian.py`):** Exact packed integer $\mathbb{Z}[\zeta_{12}]$ arithmetic ($1, z, z^2, z^3$ with $z^4 = z^2 - 1$), full exhaustive half-pool enumeration, autocorrelation hash-bucket matching, cross-term $(K, \alpha, h)$ check across all involutory $\alpha$ and fixed $h$, explicit $BH(7,12)$ witness check, and explicit check that all 14 groups of order 16 and 2 of order 14 map into tested $(K, \alpha, h)$ triples.
- **Independent oracle (`independent_oracle.py`):** Zero shared code or helper modules with the primary verifier! Independently implements $\mathbb{Z}[\zeta_{12}]$ via explicit 4-tuple polynomial arithmetic modulo $z^4 - z^2 + 1$ (NO bit-packing!), independently computes exact conjugate-transpose multiplication $H H^* = 7 I_7$ on the $BH(7,12)$ positive control over explicit $7 \times 7$ matrices, independently enumerates the exact multiset compositions and norm solutions $|2 s_e + 1|^2 = N$ for $N \in \{7, 15, 17\}$, independently verifies the exact half-pool cardinalities (`78`, `282240`, `2657032`), independently computes the full involutory automorphism sets $\mathrm{Aut}_2(K)$ (`2, 2, 4, 6, 22`) and fixed points $h = \alpha(h)$, and independently replays the full exhaustive candidate-pair and cross-term checks for ALL $(N, K)$!
- **Performance requirement:** Optimize cleanly in pure Python `int` so full 3-mode verification of the entire bundle completes quickly (target `< 35s` per mode; benchmark carefully!). If the independent oracle replays the full `2,657,032` enumeration directly without bit-packing, keep it clean and fast (e.g. direct integer 4-tuple autocorrelation using precomputed 12-root table and integer-keyed bucket matching so both engines finish the full exhaustive proof independently in `< 20s`!).

## Strict Hardening Requirements (Zero Known Audit Pitfalls!)
1. **100% Exact `int` (or `from fractions import Fraction` only):**
   - **NO `ast.Pow` or `pow`** anywhere in bundle Python files (use integer shifts `1 << k` or explicit multiplication!).
   - **Ban `import fractions`** (only `from fractions import Fraction` if used), ban `truediv`, `float`, `complex`, `round`, `Decimal`, `eval`, `exec`, `getattr`, `__import__`, float-producing `os.stat` attributes, and chained `os.path` / module re-export bypasses.
   - **Ban float parsing in `json.loads`:** pass `parse_float=reject_float` everywhere JSON is loaded, enforce this in the AST scanner, AND include a live negative control in `verify_bundle.py` for EVERY closed AST/float/JSON bypass!
2. **Paired Mutations + Cert Tampers + Dynamic Crash Accounting (`mutate_butson_nonabelian.py`):**
   - At least 14 strictly paired source-logic mutations (28+ total) where EVERY `(primary, oracle)` pair injects the EXACT SAME conceptual mathematical fault (e.g. wrong cyclotomic relation $z^4 = z^2 + 1$, wrong norm target $|2s_e+1|^2$, skipped automorphism, omitted $h$ twist, wrong conjugate sign on $R$, skipped $j \ne 0$ lag, altered $N=7$ control expectation, dropped subgroup $K$, etc.), ALL rejected by live mathematical checks in pure-math mode (separate from certificate-tamper refusals).
   - At least 14 certificate-tamper controls rejected by BOTH engines (strict UTF-8, no BOM).
   - Dynamic crash controls covering ALL 6+ exception classes (`OSError`, `ValueError`, `TypeError`, `KeyError`, `IndexError`, `RuntimeError`, and `SyntaxError` via runtime `raise SyntaxError("control")` inside the math probe function confirming execution genuinely reached the math stage!) at BOTH math stage AND certificate stage across BOTH engines (24+ crash controls!), confirming `crash_as_kill == 0` AND verifying via a live self-check that wrongly scoring a crash as a mathematical rejection causes `crash_as_kill > 0` and fails!
3. **Self-Contained `verify_bundle.py`:**
   - **NO private/internal label deny-list** in public `verify_bundle.py` (keep only generic hygiene: reject absolute host user-home paths and NUL/control bytes).
   - Pure-path `TMPDIR`/`TEMP`/`TMP` containment guard that NEVER creates any file inside `--root`, with a live negative control verifying zero files created inside `--root`.
   - Unresolved-component `os.lstat` walk on `--root`, ancestors, and all bundle files independently in ALL 4 entrypoints.
   - Distinct clean exit codes/labels (`10` `MATH-REJECT`, `11` `CERT-REJECT`, `12` `GUARD-REJECT`, `13` `TIMEOUT`), generous timeouts (`120s` child / `600s` outer) with kill/reap on timeout, real `-O` parity checked inside `verify_bundle.py`, binary CRLF + digest-mismatch + malformed-line manifest controls, and ZERO hardcoded constant receipt metrics!
4. **Prose (`apros`), Hygiene & 3-Mode + RO Replay:**
   - Grounded historical references in `MANUSCRIPT.md` (Butson 1962, Horadam *Hadamard Matrices and Their Applications*, De Launey / Lampio-Szöllősi-Östergård on Butson classification — only verified standard facts!).
   - Zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names in ANY of the 9 files.
   - `PYTHONDONTWRITEBYTECODE=1` everywhere; verify `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` and on `MANUSCRIPT.md` — BOTH must pass `0` failures and `0` warnings!
   - Reseal `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt`, then run ALL 3 modes AFTER final reseal:
     - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root . --check`
     - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root . --check`
     - `PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root . --check`
     All 3 must exit `0`, empty stderr, byte-identical stdout!
   - Test a fresh `0444/0555` RO copy in `/dev/shm/ro_test_butson_nonabelian` confirming exact stdout SHA-256 and empty stderr, then clean up (`chmod -R u+w /dev/shm/ro_test_butson_nonabelian && rm -rf /dev/shm/ro_test_butson_nonabelian`).
   - Write a concise `<= 22`-line receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/BUTSON_NONABELIAN_PKG_RECEIPT.md`
