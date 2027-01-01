# Phase-2 Formalisation & Staging: Portal-Free Signed Split-Shift Flow (`Miracle 1` -> `Foundation-0/math0`)

You are a **GPT-6.3-Astra ULTRA** Lean `4.37.1` formalizer and mathematical author packaging our **first-ever portal-free discovery** from:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/MIRACLE1_ANALYTIC_BREAKTHROUGH.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/verify_miracle1_theorem.py`

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/math0_pr_stage/studies/signed-split-shift-flow/` (create directory cleanly). Do NOT touch git or open the GitHub PR yet — stage and verify ALL files 100% cleanly!

## Mandatory Rules & Constraints
1. **Lean `4.37.1` Pure-`Init` (`0` imports, `0` Mathlib, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`):**
   - Check `which lean leanchecker` (`~/.elan/bin/lean` / `leanchecker`).
   - **PERMANENT BAN:** NEVER run `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug in Lean 4.37.1!).
   - ALWAYS wrap `lean` and `leanchecker` via:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- ...`
   - Compile with `lean -M 4096 -DwarningAsError=true -o SignedSplitShiftFlow.olean SignedSplitShiftFlow.lean` and kernel-check with `leanchecker --fresh SignedSplitShiftFlow` (setting `LEAN_PATH=.`).
   - Verify EVERY proved theorem with `#print axioms` (ONLY standard `[propext, Classical.choice, Quot.sound]` or empty `[]` — zero `sorryAx` or `Lean.ofReduceBool`!). Delete `.olean` and any scratch axiom-audit file before finalizing `SHA256SUMS.txt`!
2. **What `SignedSplitShiftFlow.lean` MUST Formally Prove (Over `Int` / `Rat`-free exact integer/scaled arithmetic & exact `Q(sqrt(17))` = `Int × Int` algebraic pairs!):**
   - Exact definition of the signed split-shift flow $T$, shifted forms $F = R T$ and $A = R^{-1} T$, mass conservation $\sum_i (Tx)_i = \sum_i x_i$, translation/rotation equivariance, and scaling equivariance.
   - **Main Theorem 1 (Independent-Set Min-Sum Lyapunov Monotonicity):** For ALL $d \ge 2$, ALL $j \ge 1$, ALL vectors $x : \mathrm{Fin}\, d \to \mathrm{Int}$ (or arbitrary ordered additive group / scaled integers — prove for `Int` cleanly!), and ALL cyclic independent sets $S$ of size $j$, prove there exists a cyclic independent set $S'$ of size $j$ with $\sum_{i \in S'} x_i \le \sum_{i \in S} (F x)_i$ (hence $L_j(Tx) \ge L_j(x)$ universally for ALL $d \ge 2$!).
   - **Main Theorem 2 (Exact $d=7$ $\mathbb{Q}(\sqrt{17})$ Non-Locking Contracting Orbit):** Define exact ordered ring $\mathbb{Z}[\sqrt{17}]$ (pairs `(a, b) : Int × Int` with exact positivity predicate `pos17 (a, b)` proven sound against `17*b^2` vs `a^2`, ZERO floats!), define exact $T$ on `Fin 7 → ZSqrt17`, and **PROVE UNIVERSALLY FOR ALL $n : \mathrm{Nat}$** that starting from the scaled exact vector $X_0(s)$ ($s > 0$ with $s \le 1/4$ scaled to `ZSqrt17`), applying $T^3$ (or moving-frame $F^3$/$A^3$ exact shift) multiplies the displacement $s$ by **exact factor $\lambda = (\sqrt{17}-3)/2$** (i.e., $2 \cdot \mathrm{disp}(t+3) = (\sqrt{17}-3) \cdot \mathrm{disp}(t)$), staying **strictly positive and strictly decreasing for ALL $n \in \mathbb{N}$**, hence NEVER periodic in finite time!
   - **Main Theorem 3 (Universal Integer/Rational Eventual Periodicity + Exact Siphon Formula):** Prove rigorously in Lean that every integer vector $x : \mathrm{Fin}\, d \to \mathrm{Int}$ stays in a finite bounded box (using `min_i x_i = L_1(x)` non-decreasing + conserved total mass $\sum x_i$ -> every coordinate is bounded below by $L_1(x^{(0)})$ and above by $\sum x^{(0)} - (d-1) L_1(x^{(0)})$!! OH THAT'S A 10-LINE PIGEONHOLE PROOF OF UNIVERSAL INTEGER/RATIONAL EVENTUAL PERIODICITY!!), hence by pigeonhole EVERY integer (and by positive scaling, EVERY rational!) orbit is eventually periodic!
   - **Bonus Theorem 4:** Strict increase witness for $L_j$ and two-way non-monotonicity witnesses for $U_j$!
3. **Companion Files & Strict `apros` Public Hygiene (`verify_apros_gate.py --dupes --strict 0/0 PASS`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!
   - Copy `verify_miracle1_theorem.py` into the study directory and confirm R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s).
   - Write clean, publication-grade `PROOF.md`, `README.md`, and `PR_BODY.md` (with `PR_BODY.md` placed one level UP at `math0_pr_stage/PR_BODY.md` so it isn't accidentally committed!).
   - ZERO `/home/` host paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-0`, `Pilot 0A`, `Miracle 1`, `N0`/`N1`/`N2`), ZERO AI vendor/model/CLI names, ASCII punctuation only, British English where natural, include the `apros` automated-posting blockquote in `PR_BODY.md`!
   - Verify `PROOF.md`, `README.md`, and `PR_BODY.md` ALL pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` with **`0 failure(s), 0 warning(s)`**!
   - Generate `SHA256SUMS.txt` covering `SignedSplitShiftFlow.lean`, `PROOF.md`, `README.md`, `verify_miracle1_theorem.py` and verify `sha256sum -c SHA256SUMS.txt` `4/4 OK`!

## Deliverable
Write ONE concise receipt (`<= 35` lines) at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/pilot0a_faraday_miner/math0_pr_stage/STAGE_RECEIPT.md`
Listing exact theorem count, `lean` & `leanchecker --fresh` wall times & exit codes, `#print axioms` audit result, R4 3-mode parity, `apros 0/0` status for all 3 markdown files, and `sha256sum -c` result.
