# Task W15-A3: Deep Bare-Operator Peel of Goldbach-Proofs (`lsernau/grh-lean` Lineage) + `pml777/collatz-cycle-bound` Lean Check

You are running in `$HOME/Projects/expedition`. Do NOT write anything to `/tmp` (RAM tmpfs is 80% full); put all temporary files inside `scratch/lpi206_ml_campaign/w15a3_work/`.

## Context
In `W15-A2`, we discovered:
- `github.com/Goldbach-Proofs` (`goldbach.tech`, 11 public repos, 964 branch refs, 47 open PRs, 26 papers) builds on **`lsernau/grh-lean`** (same `lsernau` author lineage as `lsernau/abc-lean`!), containing vendored `src/Statements.lean`, `src/Main.lean`, `src/New/Reduction/OneSidedBound.lean`, `src/New/Spanning/Frames/RealShells.lean`, `TwoGauges.lean`, plus `granville-smooth-intervals` (1,103 Lean files, 0 sorrys), `binary-goldbach-chowla` (820 Lean files, 0 sorrys), `linnik-goldbach-k3-grh-eh` (931 Lean files), `leck` (35 Lean files).
- `pml777/collatz-cycle-bound` has 2 Lean files (`FibreBarrier.lean`, `FibreBarrierRow.lean`, 0 sorrys/axioms) + `jump_law: T^n(x + 2^n y) = T^n(x) + 3^(count n x) y`, proving conditional lower bounds `k >= 1,643,749,725,074` odd terms / `t >= 2,605,281,674,813` shortcut steps.
- `w15a_portals/` already holds the local checkouts and snapshots! Inspect `scratch/lpi206_ml_campaign/w15a_portals/` FIRST before any network fetch.

## Objectives
### 1. `lsernau/grh-lean` Bare-Operator Dissection & Cross-Check vs `lsernau/abc-lean` + `math0` + `DAZE`
- Inspect the vendored `lsernau/grh-lean` source files already in `scratch/lpi206_ml_campaign/w15a_portals/` (`Statements.lean`, `Main.lean`, `OneSidedBound.lean`, `RealShells.lean`, `TwoGauges.lean`, and `shortgrh.html`).
- Extract verbatim:
  1. The **exact Lean statement** of `New.grh` / `Statements.lean` (is it literally classical GRH for all Dirichlet L-functions `L(s, chi) != 0` for `Re(s) > 1/2`, or a modified / weak / shifted / conditional statement? Check every type, definition, and import!).
  2. The **exact core proof engine** (`OneSidedBound.lean`, `RealShells.lean`, `TwoGauges.lean`, `IsCutBessel`) — strip ALL labels (Stage A -> B) to its bare mathematical operators!
  3. **Compare directly against `lsernau/abc-lean`** (where the two foundational primitives were Strassen duality `rel_of_forall_lt` and Cantor diagonalization `+1/4 mod 1` with `HasFullNorm` / CAT(0) curvature-rigidity — check our local `abc-lean` notes/reports in `scratch/` or `cartography/` if present!) AND against our **`DAZE` / `math0`** Schur/Krein/zeta-zero work:
     - Does `lsernau/grh-lean` use the **same** Strassen-duality / Cantor-diagonalization / CAT(0) Hilbert-space mechanism as `abc-lean`, OR a genuinely different analytic engine (Bessel/frame/two-gauge shell recursion)?
     - Check if `Goldbach-Proofs/GBPF-DepRebuild` or `goldbach.tech`'s 26-paper inventory (`w15a_portals/`) contains any other landmark formalizations (`RH`, `abc`, `Twin Primes`, `Elliott-Halberstam`, `Granville smooth intervals`, `leck` fast Lean checker) worth targeting or contributing to!
  4. **Check `leck`** (`w15a_portals/`): what is `leck`? Is it an independent Lean 4 kernel/checker we should benchmark or compare against `leanchecker` / `verge`?

### 2. `pml777/collatz-cycle-bound`: Exact Lean Statement Audit + Local Compile Check + Rational Slope Tightening Test
- Read the FULL text of both `.lean` files in `scratch/lpi206_ml_campaign/w15a_portals/collatz-cycle-bound/` (plus `lakefile.lean`/`lakefile.toml` and `lean-toolchain`).
- Check exact theorem statements, all axioms/hypotheses (`Grid`, Barina `2^71` floor, row-2 finite table), and whether `lean` / `lake` on this host can compile them cleanly (check toolchain match first — do NOT download gigabytes of Mathlib cache if toolchain mismatches; check `lean --version` and `lakefile` first and only run `lake build` if fast/self-contained, bounded by `timeout 120`!).
- Write an exact-`fractions.Fraction` Python probe `scratch/lpi206_ml_campaign/w15a3_work/collatz_continued_fraction_probe.py` (0 bare asserts, 3x R4 byte-identical!) that:
  1. Reproduces the exact `log_2(3)` continued-fraction convergent ladder (`p_n/q_n` for `n=1..30`) and identifies EXACTLY which convergent(s) generate `k = 1,643,749,725,074` and `t = 2,605,281,674,813` (and how `2^71` selects that convergent via Eliahou / Hercher / FibreBarrier)!
  2. Tests the exact **Law-5 transfer** to our `math0` / `abc-lean` / `verge` tools: what is the **next convergent** above `2^71` (e.g., if the verification floor moves to `2^72`, `2^73`, `2^75`, `2^80` or if row-3/row-4 barriers tighten the slope), and is there a real mathematical obstruction or improvement opportunity?

### 3. Full SOP-25 x SOP-27 Recursive Why-Peeling (T1-T4 Certificate Ledger)
Peel every key finding (`New.grh` exact statement vs classical GRH, `lsernau/grh-lean` vs `abc-lean` bare-operator comparison, `leck` architecture, `collatz-cycle-bound` convergent structure & hypotheses) through `T1-T4` (`CERTIFIED_BEDROCK` / `FALSE_BEDROCK_SUSPECT` / `OPEN_BOUNDARY`).

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W15A3_GRH_SHELLS_COLLATZ_DEEP.md`
2. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W15A3_GRH_AND_COLLATZ.md`
3. `scratch/lpi206_ml_campaign/RECEIPT_W15A3_GRH_SHELLS_COLLATZ.md` (strictly `<=20` lines, exact verbatim Lean types/names, exact numbers, SHA-256s, and verdicts).
