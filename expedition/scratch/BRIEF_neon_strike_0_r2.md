# Brief: `neon-strike-0-r2` — Round-2 Hardening & Full Closure of `STRIKE-0` (`track-s243-schur-steklov-pi-galois`)

You are a `gemini-4-neon-xhigh` formal-math proving agent performing a surgical Round-2 closure of ALL findings from our independent blinded adversarial audits of `$HOME/Projects/expedition/track-s243-schur-steklov-pi-galois/`.

## Primary Inputs (Read All 3 Carefully!)
- Audit Report A: `$HOME/Projects/expedition/verification/reports/AUDIT-S243-R1-PEER-A.md` (0C / 3H / 5M / 7L)
- Audit Report B: `$HOME/Projects/expedition/verification/reports/AUDIT-S243-R1-PEER-B.md` (0C / 0H / 0M / 2L)
- Mutation Report: `$HOME/Projects/expedition/scratch/MUTATE_S243.txt` (55% kill rate — needs dedicated R5 negative test suite hitting 100% kill rate under `--max-mutants 0`!)

## Required Round-2 Fixes (Close EVERY H, M, L — Zero Compromises!)
1. **Close `H1`:** Read `AUDIT-S243-R1-PEER-A.md` lines 42–51 verbatim and either (a) prove the full algebraic iff connecting $S_N$ rationality to $N \in \{2,4,6,8,12\}$ directly in Lean 4.36.0 pure-`Init` (closing the exact gap identified by Peer A between the Schur matrix entries and the Niven–Chebyshev root classification!), OR if any analytic step requires $\cos(\pi d/N) \in \mathbb{R}$, state the exact pure-`Init` algebraic theorem honestly with ZERO overclaiming in both Lean docstrings and `STRIKE0_RECEIPT.md`! Prefer PROVING the strongest possible exact algebraic theorem in Lean!
2. **Close `H2`:** Read `AUDIT-S243-R1-PEER-A.md` lines 52–58 verbatim and upgrade `TaylorJet7A12.lean` so the 7-jet of `A12(a)` is DERIVED by composing elementary `Ser7` formal operations (`inv`, `mul`, `add`, `pow`, formal sin/cos/exp/rational-function jet recursion from first principles) rather than feeding pre-computed answer coefficients!
3. **Close `H3`:** Read `AUDIT-S243-R1-PEER-A.md` lines 59–64 verbatim and make the Steklov / Euler $\pi^2/8$ rational sandwich concrete and instantiated (using explicit rational Archimedes bounds on $\pi$ and explicit rational sequence terms — no uninstantiated abstract placeholders!).
4. **Close `M1`, `M2`, `M3`, `M4`, `M5` and ALL `L` findings from BOTH reports:**
   - `M1`: Instantiate the all-even-$N$ sum rule on concrete ring instances (`N = 2, 4, 6, 8, 12`, including the `Z[sqrt D]` ring!).
   - `M2`: DERIVE the concrete Schur couplings ($N=2,4,6,8,12$ including `S_12 = [109/21, -8/7, -8/21, -2/7, -8/21, -8/7]`) directly via exact matrix-inverse/Schur verification (`A_OO * X = A_OE` and `S_N = A_EE - A_EO * X`) in Lean, not hand-entered constants!
   - `M3`: Replace `by_cases` in `AquariusA2.lean` with constructive decidable `if` / `Decidable` branching (zero classical smell).
   - `M4`: Expand banned-token scanner in `verify_strike0.py` to include `unsafe`, `implemented_by`, `extern`, `opaque`, `macro`, `elab`, `partial`, `native_decide`, `sorry`, `admit`, `axiom`.
   - `M5` & `Peer B L1/L2`: Fix novelty tags to 100% honest Law-4 scope (`N0` / `N1` / `N2` strictly justified), align docstring R5 count with actual count, scrub ALL internal tracking IDs (`track-s243*`, `STRIKE-0`, etc.) and raw/home paths from public-facing `STRIKE0_RECEIPT.md` (or add a clean `README.md` + `ATTRIBUTION.md`), and keep zero model/vendor names anywhere!
5. **100% Mutation Kill Rate (`aletheia mutate --max-mutants 0`):**
   - Refactor `verify_strike0.py` cleanly + add `test_strike0_r5.py` so `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_strike0.py --test-cmd "python3 -I -B test_strike0_r5.py" --max-mutants 0` achieves **100% kill rate (0 survivors)** AND `verify_strike0.py` + `test_strike0_r5.py` pass `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts)!
6. **Live Verification:**
   - Re-run `lake build` (`0` warnings), live `lean VerifyAxioms.lean` (ALL exported theorems ONLY `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` `native_decide`), and `aletheia audit-check . --safety-scan --lean-audit --allow-project-import SchurSteklov` (`0` findings!).
   - Close your final turn with `post_message` (`<=8L`, `<=1500B`, `[done]` with theorem count, mutation kill rate, axiom verdict, SHA-256s) AND `swarm_wait` together!
