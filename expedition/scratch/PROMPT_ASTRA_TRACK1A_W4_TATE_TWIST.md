# Frontier Pure-Math Expedition — Track 1A Wave 4: Higher Tate-Twist Tower & Inert-Prime Staircase (Mod-p^{2r} Dwork-Crystal Lift)

You are executing a frontier pure-mathematics discovery, adversarial falsification, and proof/formalization wave on the all-r CM modular Atkin–Swinnerton-Dyer (ASD) / Bala supercongruence tower.

## Primary Context to Read First (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/CM_ASD_WHY_PEEL_AND_UNLOCKS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/probe_inert_digit.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/ASTRA_CM_ASD_SELF_METAREFLECTION.md`
- Check also the Lean formalization in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/` (e.g. `CmAsdCore.lean` or adjacent files) to match exact conventions.

## Workspace & Isolation Rules (Strict)
- Put ALL Python scripts, logs, proofs, and `FINDINGS.md` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/`.
- If you build a Lean 4.36.0 pure-`Init` formalization (no Mathlib, matching `CmAsdCore.lean` / `Bala`), create an isolated project in `/var/tmp/track1a_tate_twist_w4_lean/` and serialize ALL `lake build` and `leanchecker` commands via `flock /tmp/lean_build.lock <cmd>` (do NOT pass `-j 1` to `lake build` on Lean v4.36.0; verify `$HOME/.local/bin/leanchecker --fresh <RootModule>`).
- Do NOT touch or commit to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/` or any `math0` git working tree (other workers are active there).
- Keep all code, Lean files, and `FINDINGS.md` free of absolute host paths (`[REDACTED_SECRET:unix_home_path]`) and internal track/ticket labels.
- All Python verification scripts MUST use exact integer/rational arithmetic (`int`, `fractions.Fraction`), ZERO bare `assert` statements (use explicit `if not cond: raise RuntimeError(...)`), and pass `3x -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` byte-identical stdout).

## Scientific Mission (Steelman + Adversarial Falsification + Exact Proof)
In Wave 3, exact probes discovered three empirical phenomena beyond the proved $v_p(Q_a^{(1)} \Delta_r) \ge 2r-1$ theorem:
1. **Inert-Prime Staircase ($a_p = 0$, $s \in \{3, 4, 6\}$):** $v_p(Q_0^{(1)} \Delta_r) \ge \lfloor 5r/2 \rfloor - 2 = (2r-1) + \lfloor (r-2)/2 \rfloor$ (`409/409` checks, `0` drops across $r \le 8$).
2. **Higher Tate-Twist Tower ($s \in \{3, 4, 6\}$, ordinary & inert):** Applying $Q_a^{(k)} = \det(1 - p^k \Phi_E L) = 1 - a_p p^k L + p^{2k+1} L^2$ yields $v_p(Q_a^{(2)} Q_a^{(1)} \Delta_r) \ge 3r - 4$ (`189/189` inert + `79/79` ordinary checks, including $p=m=13, n=5$), and clearing $H^0(3) \oplus H^1(3)$ jumps toward slope `4r`.
3. **Genus-0 Higher Twist ($s = 2$, and compare $s = 1$):** For $s=2$ (where $d_r$ satisfies $p^{3r}$), applying $(1 - p^3 L)$ jumped valuations from $3r$ to $4r - 1$ (`[7, 11, 15, 19, 23]` at $p=5$).

Attack ALL THREE rigorously:

### Objective 1 — Adversarial Stress-Test & Exact Sharp Law Discovery
Before proving anything, actively try to **BREAK** each conjecture with exact-integer computations:
- Test edge cases: small primes ($p = 2, 3$ if applicable vs $p \ge 5$), $p \mid m$, $p \mid n$, negative & larger $m$, larger $n$, higher $r$ (as deep as fast exact modular arithmetic allows, e.g. $r \le 10$ for small $p$), and $s = 1, 2, 3, 4, 6$ (plus check whether $s = 5$ or non-CM $s$ exhibits any analogue or clean obstruction).
- Determine the **EXACT** threshold and leading constant for:
  - Genus-0 ($s=1, 2$): exact operator $P_K(L) = \prod_{j=?}^K (1 - \alpha_j p^{?} L)$ giving slope $(K+?)r - c_K$, including whether $(1 - p^3 L)$ vs $(1 - p^k L)$ holds for ALL primes $p \ge 5$ and ALL $m, n$ or fails at specific $(p, m, n)$!
  - Higher Tate-Twist Tower ($s=3, 4, 6$): exact minimal sharp bound for $Q_a^{(2)} Q_a^{(1)} \Delta_r$ (is $3r - 4$ universal for $p \ge 5$, or what exact correction depends on $v_p(n)$, $v_p(m)$, $s$, $p$?), AND test depth 3 ($Q_a^{(3)} Q_a^{(2)} Q_a^{(1)} \Delta_r$ vs including the $H^0(k)$ factor $(1 - p^{?} L)$!). Does $H^0(2) = (1 - p^2 L)$ or $H^0(3) = (1 - p^3 L)$ also need to be cleared, or does $Q_a^{(k)}$ alone suffice? Test explicitly!
  - Inert-Prime Staircase ($a_p = 0$): does $\lfloor 5r/2 \rfloor - 2$ survive $r = 9, 10$, $p \mid m$, $p \mid n$, all inert $p \ge 5$, and what happens to $Q_0^{(2)} Q_0^{(1)} \Delta_r$ in the inert case (does the slope jump to $\lfloor 7r/2 \rfloor - c$ or stay $3r - c$)?

### Objective 2 — Exact Mathematical Proofs (Mod-$p^{2r}$ / Mod-$p^{kr}$ Dwork-Crystal Reduction)
For every surviving law (and any repaired law if an edge case falsified the naive bound):
- Lift the Wave-3 rational/Dwork-crystal reduction beyond mod $p^r$ to mod $p^{2r}$ (and general mod $p^{Kr}$ where possible).
- Pin down the EXACT algebraic/cohomological mechanism for:
  1. Why genus-0 ($s=1, 2$) admits the exact $(1 - p^k L)$ higher-order annihilator tower (explicit closed-form binomial / $p$-adic Lucas-Jacobstahl / exponential lift proof!).
  2. Why $Q_a^{(2)} Q_a^{(1)} \Delta_r$ (and any needed $H^0$ factor) clears the $O(p^{2r-1})$ residue to slope $3r - c$, and whether the general depth-$K$ tower $\prod_{k=1}^K \widetilde{Q}_a^{(k)} \Delta_r \equiv 0 \pmod{p^{(K+1)r - c_K}}$ is a theorem!
  3. Why supersingular / inert primes ($a_p = 0$, where $\Phi_E^2 = -p \cdot \mathrm{Id}$ on $H^1_{\mathrm{cris}}(E)$) gain the extra $+\lfloor (r-2)/2 \rfloor$ half-slope to reach $\lfloor 5r/2 \rfloor - 2$ — prove it cleanly from the $p$-adic digit/binomial structure and the $H^1(2)$ cancellation!

### Objective 3 — Pure-`Init` Lean 4.36.0 Certification (As Much as Cleanly Compiles)
- In `/var/tmp/track1a_tate_twist_w4_lean/`, formalize in pure-`Init` Lean 4.36.0 (`0` Mathlib, `0` sorry, `0` warnings, `[]` or `[propext]` only, `leanchecker --fresh RC=0`) the cleanest universal theorem(s) proved in Objective 2 — e.g.:
  - Exact genus-0 higher Tate-twist tower algebraic identity / $p$-adic valuation lift, AND/OR
  - Exact operator factorization / Dwork-crystal mod-$p^{2r}$ reduction lemma & inert-prime cancellation kernel (the algebraic spine proving $\lfloor 5r/2 \rfloor - 2$ and/or $3r - c$ from the $p$-adic recurrence/crystal identities!).
- Do NOT pad with trivialities; prioritize airtight, non-vacuous universal theorems matching the quality of `Bala` and `CmAsdCore.lean`.

## Hard Time-Management Guardrail
- Your wall-clock timeout is `900s` (15 minutes).
- **At latest by `660s` (11 minutes elapsed)**, STOP running new exploratory sweeps, ensure your Python verifier passes `3x -I` byte-identical, ensure any Lean project builds cleanly + passes `leanchecker --fresh` (under `flock /tmp/lean_build.lock`), write a rigorous, self-contained `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/FINDINGS.md`, and write a concise `<= 25`-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_w4_tate_twist_receipt.txt` covering:
  - Exact falsifications / counterexamples found (if any) & repaired sharp bounds
  - Exact theorems proved (with verbatim formulas & proof sketches)
  - Exact Python verification counts (`3x -I` status + SHA-256)
  - Exact Lean module path, theorem count, axiom set, `lake build` & `leanchecker --fresh` exit codes
  - Open next-wave frontier question
