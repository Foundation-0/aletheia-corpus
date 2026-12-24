ALETHEIA-SCOPE: pure-lean

You are executing the **fast, focused wrap-up of Stage 2B (`LPI-297`)**.
In Pass 1 (65 pure `claude-opus-5-6` turns), you already inspected the Lean 4 proofs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/repo/` and created `lean_audit/`, `lean_freiman/`, and notes extracted into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/OPUS56_PASS1_NOTES.txt`.
Also read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/ALG_SIEVE_FIELD_TEST_REPORT.md` (lines 1-60 and 145-195) so your `SOP-27` Why-Peel incorporates Astra's exact `aletheia alg-sieve` field-test findings (Weetman `C_5` = our odd-girth $A$, Horn $J-2A$, pentagon $J+2I+A$; `C_7` cubic factor miss; Jalan–Moshkovitz $H_4$ = Folkman `3I+F`; Dukes row 10 `__int128` overflow).

STRICT TIME BUDGET (finish in <= 4 minutes, <= 20 turns — DO NOT re-scan the whole 10,682-file repo!):
Read `OPUS56_PASS1_NOTES.txt`, inspect your `lean_audit/` & `lean_freiman/` files, do ONLY targeted line-range checks if a citation needs confirming, and IMMEDIATELY write and verify all 4 deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/`:

1. **`MATH_TRANSFER_REPORT.md`**:
   - **Active Erdős Target Audit (`#616` & `#361`, plus `#554`, `#1192`, `#1194`):** Exact Lean `sorry`/axiom status, unconditional vs conditional caveats (e.g., `#616` `tau <= ceil((r+2)/(5+10^-8))` vs `3/16` lower bound; `#361` $F(N,t)=\lfloor N/q\rfloor+q-2$ sparse Freiman `3k-3` hypothesis; `#554` odd-cycle Ramsey vs our B3 odd-girth solve), and exact collision impact on our 14 active Erdős targets (`#151,#195,#243,#273,#311,#361,#600,#616,#628,#642,#644,#686,#1056,#1082`).
   - **Cross-Pillar 4-Step Bare-Form Transfer Table (`PASS`/`FAIL`):** Test `Weetman C_5` / `rainbow C_7`, `Bell-Skandera`, `Betetermin FCC/BCC cold-spot`, `Cosimple zonotope`, `Jalan-Moshkovitz` / `AFKK`, `Nordhaus-Gaddum`, `perm-expanders (1/4)`, `review/tutte-growth-sequences-1222`, and `review/planar-distance-moments` against our `math0`, `continuum`, `incentre-lattices`, `bayt-al-hikma` repos — killing fake analogies brutally!
   - **Top 2 Concrete Actionable Strikes** for our repos (`math0` / `continuum` / `aletheia`).
2. **`SOP27_WHY_PEEL_LPI297.md`**:
   - Mandatory recursive Why-Peel (at least 4 layers deep) + strict T1–T4 false-bedrock sieve covering BOTH `DELTA_REPORT.md` AND `ALG_SIEVE_FIELD_TEST_REPORT.md`:
     - Layer peel on `#616` (`1/5` vs `1/(5+10^{-8})` vs `3/16` — T1 prototype artifact vs discharging transition),
     - Layer peel on `#361` (why sparse Freiman `3k-3` stalls the interior),
     - Layer peel on why `Weetman C_5` / `rainbow C_7` / `Jalan-Moshkovitz H_4` / `FCC-BCC` / `Bell-Skandera` converge onto our `math0`/`continuum` Gram-spectral / eigenspace / positivity bedrock — AND why `aletheia alg-sieve` v1 caught `C_5` yet missed `chi(C_7) = (x-2)(x^3+x^2-2x-1)^2` (explicit T1–T4 verdict!).
3. **`verify_lpi297_transfers.py`**:
   - Exact stdlib `int`/`fractions.Fraction` ONLY, **ZERO bare `assert`s**!
   - Independently verify at least 4 concrete transferred identities/bounds (e.g., `#616` `3/16` vs `1/(5+10^{-8})` rational thresholds, `#361` $F(N,t)$ table, `C_5` exact matrix identities $A$, $J-2A$, $J+2I+A$ & `C_7` exact polynomial factorization $\chi(C_7)=(x-2)(x^3+x^2-2x-1)^2$, Betetermin FCC $D_3$ Gram $\det=2$ vs dual $4G_{\mathrm{BCC}} \implies G_{\mathrm{FCC}} G_{\mathrm{BCC}} = 4I$, Jalan–Moshkovitz $H_4$ vs Folkman `3I+F`), PLUS tamper-rejection self-tests!
   - Run and confirm bit-identical stdout across ALL 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
4. **`RECEIPT_STAGE2B_TRANSFER.md` (`<= 25` lines!)**:
   - Exact `#616` & `#361` audit verdicts + collision status on our 14 targets
   - Top 4 bare-operator transfer verdicts (`PASS`/`FAIL`) + `verify_lpi297_transfers.py` 3-mode R4 stdout SHA-256 + tamper pass count
   - `SOP-27` Why-Peel T1–T4 bedrock summary
   - Top 2 actionable repo strikes + SHA-256 of all 3 deliverables.
