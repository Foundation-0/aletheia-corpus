# Blinded Independent Audit: k = 4 Taletskii Potential and Inequality Package

You are conducting a strict, adversarial, read-only mathematical and computational audit of the package staged in the current directory (`FINDINGS.md`, `PROOF_FULL_K4_TALETSKII.md`, `verify_taletskii_k4_full.py`, `SHA256SUMS`).

## Scope and Rules
1. Strictly read-only audit: do NOT modify any file inside this snapshot directory or write files to disk. Run independent Python checks via heredoc (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B - << 'PY' ... PY`) and emit your complete, self-contained `BLINDED_AUDIT_R1.md` audit report as your final markdown response.
2. Do NOT take any claim on trust. Independently verify every mathematical statement, algebraic derivation, graph witness, asymptotic family, and computational check.

## Mandatory Audit Checks
1. **Integrity & 3-Mode R4 Reproducibility (`verify_taletskii_k4_full.py`):**
   - Run `sha256sum -c SHA256SUMS`.
   - Run `verify_taletskii_k4_full.py` in all 3 modes with `PYTHONDONTWRITEBYTECODE=1`:
     - `python3 -I -B verify_taletskii_k4_full.py`
     - `python3 -I -O -B verify_taletskii_k4_full.py`
     - `python3 -I -B -W error verify_taletskii_k4_full.py`
   - Confirm exit code 0, empty stderr, identical stdout SHA-256 across all 3 modes matching `FINDINGS.md`, and zero bare `assert`s or skipped checks inside `verify_taletskii_k4_full.py`.
2. **Independent Zero-Shared-Code Re-Verification (Run via heredoc `python3 -I -B - << 'PY'` with zero file writes):**
   - Independently parse or reconstruct the connected `{1,4}` witness $G_{61}$ (and $G_{62}$ if present) from `PROOF_FULL_K4_TALETSKII.md` / `verify_taletskii_k4_full.py`.
   - Using an independent exact-integer routine (no shared code with `verify_taletskii_k4_full.py`), independently verify:
     - Connectivity, vertex count $n=61$, edge count $E=119$, degree multiset strictly subset of $\{1,4\}$, $S = \sum_v (d_v - 4) = -6$ (or whatever exact definition of $S$ is stated in the manuscript — check consistency of sign convention!).
     - Exact number of independent sets $i(G_{61})$ and exact 4-dominating / $D_4(G_{61})$ count (verify the exact definition of $D_4(G)$ against Taletskii's published definition!).
     - Exact inequality $D_4(G_{61})^4 \cdot 2^{-S} > i(G_{61})^4$ (i.e. $\Phi(G_{61}) > 1$).
   - Independently verify the transfer-matrix / recurrence proof for the infinite connected `{1,4}` family $H_r$ ($n = 74r + 70, S = -6(r+1)$): check connectivity, degrees, base cases $r=0,1,2$, spectral/ratio lower bound $\Phi(H_r) > (100137/100000)^{r+1}$ for ALL $r \ge 0$, and check for ANY subtle off-by-one, boundary-gadget, or induction-base gap!
   - Independently check all positive proofs in `PROOF_FULL_K4_TALETSKII.md`:
     - Complete graph classification $\Phi(K_n) > 1 \iff n = 6$ for ALL $n \ge 1$.
     - Average degree $\ge 8 \implies \Phi(G) < 1$ (check edge cases, small $n$, isolated vertices, sign of $S$).
     - $\Delta(G) \le 4 \implies D_4 \le (5/4)^{S/2} i$ (check sign of $S$! Wait: if $\Delta \le 4$, then $S \le 0$! Verify whether the exponent is $S/2$ or $-S/2$ and whether the direction is right for $S \le 0$!).
     - `{1,4}` leaf bound $D_4 \le (1241/1970)^{n_1} i$ (check edge cases: $K_2$, $K_{1,4}$, small trees, disconnected vs connected).
     - Disconnected $K_6 \cup K_2$ ($S=0, D_4=22 > 21=i$) and connected $k=5$ witness ($n=10, D_5=37 > 35$).
     - Repaired conjecture interval $[425/157, 2.82649]$ and $D_4^6 \le (14/5)^S i^6$.
3. **Definition, Scope & Prior-Art Honesty Check:**
   - Verify whether Taletskii's exact definition of $D_k(G)$ (independent dominating sets? $k$-independent sets? dominating sets of size...?) and $\Phi(G)$ and $S(G)$ match the paper / `Foundation-0/math0` conventions (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_taletskii_full_k4_attack/prior_456_seal` ONLY if needed to verify notation, or read `PROOF_FULL_K4_TALETSKII.md` self-contained definitions).
   - Flag ANY sign error, unproved step, hand-wave, missing case, overstated novelty, or mismatch between `FINDINGS.md`, `PROOF_FULL_K4_TALETSKII.md`, and `verify_taletskii_k4_full.py`.

## Output Format
Emit the complete `BLINDED_AUDIT_R1.md` report directly as your final markdown response (do not write files), starting with:
- `VERDICT: PASS` | `VERDICT: PASS_WITH_FIXES` | `VERDICT: FAIL`
- Concise defect table (`D1, D2, ...` with exact file/line/equation and severity `CRITICAL`/`MAJOR`/`MINOR`)
- Independent recomputation receipts (exact integers for $G_{61}$, $H_0, H_1, H_2$, $K_n$, `3× R4` stdout SHA-256).
