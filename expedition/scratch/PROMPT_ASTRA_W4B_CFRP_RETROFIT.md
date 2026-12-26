# Wave 4B — `aska-physical/cfrp-truss` & `cfrp-strengthening` Exact-$\mathbb{Q}$ & C11 `__int128` ACI 440.2R / Retrofit Certifier

You are an autonomous frontier structural-mechanics & exact-verification engineer (Aletheia Method Laws 1–5, R1–R5, SOP-9, SOP-27).

## Mission
Excavate BOTH `https://github.com/aska-physical/cfrp-truss.git` AND `https://github.com/aska-physical/cfrp-strengthening.git` (`gh issue list` & `gh pr list` on both, `SOP-9`), and pick the primary highest-impact target (or produce clean orthogonal feature branches in BOTH checkouts under `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4b-cfrp-truss` and `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4b-cfrp-strengthening` — CPU-only, `CUDA_VISIBLE_DEVICES=""`, ZERO pushes/PRs, ZERO Lean/Lake builds, peak RSS `<250 MiB`):

1. **Exact-$\mathbb{Q}$ (`Fraction`/`int`) Structural Retrofit & ACI 440.2R Certifier:**
   - Formulate ALL governing checks in exact rational/integer arithmetic (exact squared inequalities for all radicals like $\sqrt{f'_c}$ and debonding strain $\varepsilon_{fd} = 0.41 \sqrt{f'_c / (n E_f t_f)} \le 0.9 \varepsilon_{fu}$!):
     - **Flexural & IC-Debonding Envelope:** Exact neutral-axis cubic/quadratic rational brackets, steel yield vs concrete crushing vs FRP rupture vs IC debonding switchovers, exact ACI 440.2R strength-reduction factor $\phi(\varepsilon_t)$ transition brackets (`0.65`–`0.90`), AND exact minimal integer counterexamples where ignoring IC debonding or over-reinforcing shifts failure from ductile steel-yield to brittle concrete-crushing/debonding!
     - **Truss-Anchor Pull-Out, Concrete Confinement & Self-Sensing Piezoresistive Bounds (`cfrp-truss`):** Exact rational equilibrium, strut-and-tie anchor force envelope, shear-strengthening $\psi_f V_f$ caps, and exact sensitivity/SNR detectability bounds for self-sensing strain readout (honestly separating verified analytical models from untested physical pull-out/lab specimens!).
2. **`SOP-27` Recursive "Why?" Peeling:**
   - Peel Layer 1 → Bedrock on WHY brittle FRP debonding caps usable carbon-fiber strength far below tensile rupture ($\varepsilon_{fd} \ll \varepsilon_{fu}$) and why optimal reinforcement ratio $\rho_f^*$ sits at an exact algebraic cusp between debonding and concrete crushing; state the exact scaling law & bedrock fracture-energy limit.
3. **Independent Standalone C11 `__int128` Verifier(s) & `>=100`-Mutant R5 Suite:**
   - Standalone overflow-checked C11 verifier (`gcc -O3 -Wall -Wextra -Werror`, `ASan+UBSan` clean!).
   - Both Python and C11 accept all valid certificates and reject `>=100` (`100%`) distinct structural/boundary/overflow mutants across `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s!), `3×` byte-identical stdout, and `sha256sum -c SHA256SUMS`.

## Clean Public Hygiene
- Commit cleanly on feature branch(es) (`feat/exact-aci440-retrofit-cert` / `feat/exact-truss-anchor-cert`) off `main` (NO pushes or remote PRs).
- ZERO internal IDs (`Wave 4*`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in tracked files, ZERO model/vendor names, ZERO secrets.
- Write a concise (`<=28`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4B_CFRP_RETROFIT_DEC11.md` with checkout path(s), branch(es), commit SHA(s), exact switchovers & counterexamples, mutant counts (Python + C11), `ASan/UBSan`, `3×` determinism, peak RSS, and `SHA256SUMS` digest(s).
