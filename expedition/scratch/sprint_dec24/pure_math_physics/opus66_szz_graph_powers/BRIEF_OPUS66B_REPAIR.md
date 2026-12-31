# Surgical Repair & Verification Hardening — Slow-Factorial Neighbourhood Complexity & Graph Powers

You are executing a complete surgical repair of the study in the current working directory (`MANUSCRIPT.md`, `verify_szz_powers.py`, `mutate_szz_powers.py`, `run_r4.py`, `OPUS66_SZZ_POWERS_REPORT.md`, `R4_RECEIPT.json`, `SHA256SUMS.txt`).

## First Step
Read `AUDIT_OPUS66_VERDICT.md`, `MANUSCRIPT.md`, `OPUS66_SZZ_POWERS_REPORT.md`, `verify_szz_powers.py`, `mutate_szz_powers.py`, and `run_r4.py` in full. An independent review returned `PASS_WITH_FIXES`: the central result (Theorem 1(a) slow-factorial neighbourhood complexity $\Theta_\varepsilon((n\log n)^{1+\varepsilon})$, Theorem 1(b) matching upper bound, and Proposition 9 sharpness) **SURVIVED**, and every blocker (`B1`–`B3`) and warning (`W1`–`W5`) has an exact, surgical fix.

## Mandatory Repairs (Resolve EVERY Blocker & Warning)

### Blockers
1. **B1 — Repair Lemma 6 (`MANUSCRIPT.md`)**:
   - The auxiliary graph uses levels $1,\ldots,r$, so vertices $w \in A$ (distance $0$ to themselves) cannot be separated from distance-$1$ neighbours by their trace on $A \times [r]$ (witness: $G=K_2$, $A=\{x\}$, where both $(x,0)$ and $(y,0)$ have identical trace $\{(x,1),\ldots,(x,r)\}$).
   - Restrict the trace-encoding assertion explicitly to $w \notin A$ (for $w \notin A$, every distance to $A$ is $\ge 1$, so the first occupied level uniquely recovers $d_r(w,a)$ with an empty column encoding $r+1$).
   - Account for $w \in A$ separately (contributing at most $|A|$ additional capped-distance profiles), updating the Lemma 6 bound from $K_0 r |A|$ to **$(K_0 r + 1)|A|$**.
   - Confirm that Lemma 7 (which selects representatives outside $A$) and the full induction for Theorem 5 / Problem 8 carry through verbatim with the corrected constant $(K_0 r + 1)|A|$ (explicitly noting the $K_2$ boundary case for $w \in A$).

2. **B2 — 100% Read-Only In-Memory Mutation & Robust R4 Harness (`mutate_szz_powers.py`, `run_r4.py`)**:
   - Eliminate ALL disk writes, `tempfile` directory creation inside the repo, or temporary `.py` files in `mutate_szz_powers.py`. Execute each mutated script source completely in memory via `subprocess.run([sys.executable, *flags, "-"], input=mutated_source, text=True, capture_output=True, check=False)`.
   - Harden `run_r4.py`:
     - Validate subprocess return codes and stderr emptiness BEFORE parsing JSON; catch `json.JSONDecodeError` explicitly and report structured failure diagnostics rather than crashing.
     - Verify consistency between subprocess exit code and JSON `"status"` fields.
     - Pin the exact expected mutation inventory (count + ordered mutation IDs / digest) inside `run_r4.py`.
     - Verify that `verify_szz_powers.py`, `mutate_szz_powers.py`, and `run_r4.py --check` ALL exit `0` when executed on a strictly read-only copy of the package (`chmod -R a-w` in `/tmp/ro_check_szz_powers_$$`, removed cleanly after testing!).

3. **B3 — Quantifier Precision & Sharp Fixed-$r$ Universality Threshold $\delta \ge 1/(r-1)$ (`MANUSCRIPT.md`, `OPUS66_SZZ_POWERS_REPORT.md`)**:
   - State Proposition 9's quantifier order unambiguously: $\forall \delta > 0\; \exists r \ge 2\; \exists \mathcal{C}$ (hereditary of speed $O((n!)^{1+\delta})$ with $\mathcal{C}^{(r)}$ universal).
   - Add a clean, self-contained **Proposition / Theorem (Fixed-$r$ Necessary Threshold)** proving the matching necessary condition **$\delta \ge \frac{1}{r-1}$** for any hereditary class $\mathcal{C}$ of speed $O((n!)^{1+\delta})$ whose $r$-th power $\mathcal{C}^{(r)}$ contains all finite graphs:
     - Take all labelled graphs $J$ on $m$ terminals with $b = \lceil m\log m\rceil$ edges; choose an inclusion-minimal realization in $\mathcal{C}$ keeping one shortest path of length $\le r$ per edge and deleting non-essential nonterminals ($s \le (r-1)b$ nonterminals).
     - Show every retained nonterminal lies on every shortest path of length $\le r$ between some pair of terminals, so every automorphism fixing all terminals fixes every nonterminal (distance from the first terminal determines position along that shortest path); hence all $s!$ labellings of nonterminals are distinct and distinct $J$ yield disjoint labelled families.
     - Deduce $\binom{\binom{m}{2}}{b} \le \sum_{s=0}^{(r-1)b} \frac{C^{m+s}((m+s)!)^{1+\delta}}{s!}$, whose log comparison yields $(1-o(1))b\log b \le (\delta(r-1)+o(1))b\log b$, hence $\delta \ge \frac{1}{r-1}$ (showing explicitly that $r=2, \delta=1/2$ is impossible, and Proposition 9 attains the exact threshold!).
   - State it cleanly as a mathematical result in the manuscript (do NOT mention any review/audit process or vendor/model names).

### Warnings
4. **W1 — Discard Infeasible Partitions (`MANUSCRIPT.md`)**:
   - In Lemma 4 / Case 2, explicitly discard impossible partitions with $b > \binom{a}{2}$ (which contribute $0$ graphs) BEFORE defining $X$ and taking logarithms, eliminating the $a=1, b\ge 1$ ($\log 1 = 0$) edge case.
5. **W2 — Clarify Asymptotic Speed Family (`MANUSCRIPT.md`, `OPUS66_SZZ_POWERS_REPORT.md`)**:
   - Explicitly state that Theorem 1 establishes optimal order for the asymptotic speed family $O((n!)^{1+\varepsilon})$ (allowing a finite multiplicative constant $K$, not every prescribed $K=1$, noting explicitly that at $n=3$, $6^{1+\varepsilon} < 7$ for small $\varepsilon$).
6. **W3 — Strengthen All 6 Weak/Vacuous Verifier Checks & Kill All 6 Auditor Mutations (`verify_szz_powers.py`, `mutate_szz_powers.py`)**:
   - `auxiliary`: (i) verify the exact $G=K_2, A=\{x\}$ collision for $w \in A$; (ii) verify exact trace-decoding injectivity for ALL $w \notin A$ across nontrivial graphs and verify the corrected bound $(K_0 r + 1)|A|$; (iii) verify the auxiliary graph is strictly non-empty and recovers every capped distance $d_r(w,a)$ for $w \notin A$ (kills the empty-auxiliary-graph mutant!).
   - `forest_bound`: test sizes large enough that the forest bound is strictly smaller than the total number of labelled graphs on $n$ vertices (non-vacuous separation!).
   - `closure`: test parameter regimes where the closure encoding upper bound is strictly smaller than the total number of graphs (non-vacuous!).
   - `case_two`: validate the complete $\gamma, C_1, C_2$ inequality chain with non-vacuous witnesses AND explicitly test the $b \le \binom{a}{2}$ feasibility guard.
   - `dyadic_sum`: test non-power-of-two $n/a$ ratios as well as dyadic points, and test inclusive vs strict threshold boundaries.
   - `exp_bounds`: add and enforce an explicit lower bound on the number of series terms relative to the argument (`terms >= required_min(x)`), rejecting insufficient term counts cleanly, and verify the exact rational tail bound.
   - Add an exact integer/rational verification check for the fixed-$r$ universality obstruction counting inequality (e.g., verifying exact factorial/binomial ratios and strict separation at $r=2, \delta < 1$ or finite threshold witnesses) in `verify_szz_powers.py`.
   - Expand `mutate_szz_powers.py` to include mutations covering ALL 6 gaps identified in `AUDIT_OPUS66_VERDICT.md` (empty auxiliary graph, strict vs inclusive threshold, dropping degree-1 counting factor, corrupting `exp_bounds` upper bound, dropping $w \notin A$ guard, dropping $b \le \binom{a}{2}$ guard, corrupting fixed-$r$ threshold check) in addition to the original 48 mutations. Every single mutant must be killed (`100%`, `0` survivors, `0` misattributed)!
7. **W4 — Propagate Outer Interpreter Flags (`mutate_szz_powers.py`, `run_r4.py`)**:
   - Propagate `sys.flags.optimize` (`-O` / `-OO`) and active warning error filter (`-W error` detected via `warnings.filters`) to every child mutant process in `mutate_szz_powers.py`.
   - Enforce strict CLI argument handling (invalid flags exit `2`, zero traceback; test mixed `-h --bogus` or unknown flags cleanly).
8. **W5 — Provenance & File Inventory Accuracy (`MANUSCRIPT.md`, `OPUS66_SZZ_POWERS_REPORT.md`)**:
   - List ONLY source files actually present in `sources/`; remove any assertion that a Zenodo tombstone file exists in `sources/`, and qualify any external provenance accurately while keeping honest `N0`/`N1`/`N2_provisional` novelty classifications.

## Strict Hygiene & Exact-Arithmetic Rules
- **Pure exact arithmetic** across all Python files: ZERO `float` literals/calls, ZERO `complex`, ZERO bare `assert` statements (use explicit `if not ...: raise ...` or failure records), ZERO `/` true-division (use `fractions.Fraction` or `//`).
- **Zero leaks** in `MANUSCRIPT.md` and all `.py` files: ZERO `/home/` paths, ZERO internal IDs (`OPUS`, `ASTRA`, `VIBE`, `SOP-`, `LPI-`, `EXP-`, `AUDIT-`, `CS-`), ZERO model/vendor/CLI names, ZERO `em-dash` or `en-dash` clutter in manuscript prose where avoidable, ZERO `__pycache__` (always run with `PYTHONDONTWRITEBYTECODE=1` and `-I -B`).
- Do NOT touch or modify anything inside `sources/` or `AUDIT_OPUS66_VERDICT.md`.

## Mandatory Final Verification Battery
Run all of these cleanly with `PYTHONDONTWRITEBYTECODE=1`:
1. `python3 -I -B verify_szz_powers.py`
2. `python3 -I -B mutate_szz_powers.py` (`100%` killed, `0` survivors, `0` misattributed)
3. `python3 -I -B run_r4.py --write` followed by `python3 -I -B run_r4.py --check` (`3x R4` across `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout + JSON, `0` stderr, AST check clean)
4. **Strict Read-Only Copy Test:** copy the package files (`MANUSCRIPT.md`, `verify_szz_powers.py`, `mutate_szz_powers.py`, `run_r4.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`) into `/tmp/ro_test_szz_powers_$$`, `chmod -R a-w /tmp/ro_test_szz_powers_$$`, run `verify_szz_powers.py`, `mutate_szz_powers.py`, and `run_r4.py --check` inside that read-only directory (must ALL exit `0`!), then `chmod -R u+w` and `rm -rf /tmp/ro_test_szz_powers_$$`.
5. Regenerate `SHA256SUMS.txt` (relative paths only covering all deliverable files: `MANUSCRIPT.md`, `verify_szz_powers.py`, `mutate_szz_powers.py`, `run_r4.py`, `R4_RECEIPT.json`, `OPUS66_SZZ_POWERS_REPORT.md`) and verify `sha256sum -c SHA256SUMS.txt` exits `0`.
6. Verify `0` `__pycache__` directories and `0` `/home/` leaks across all deliverable files.
7. Write `OPUS66B_REPAIR_REPORT.md` (`<= 80` lines) with:
   - Point-by-point closure table for `B1`–`B3` and `W1`–`W5`
   - Exact verifier check count, exact mutation count (`K/K`, `0` survivors), exact 3-mode R4 hashes, exact read-only copy test result (`PASS`)
   - Exact `sha256sum` of every deliverable file and confirmation `SHA256SUMS.txt` passed `RC=0`.
