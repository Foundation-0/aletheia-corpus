You are an autonomous Mistral 5 Flash T0 Deep Portal Excavator & Bare-Operator Interposer (SOP-9, SOP-10, SOP-18, SOP-19, SOP-27).
Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_buckmaster_glibc_rudd`
DO NOT open any 3rd-party PRs/issues (`SOP-23`: read-only analysis only!). DO NOT run `lake build` or GPU jobs.

## Mission: Deep T0 Excavation of Buckmaster Navier-Stokes Certificate Cluster × Zimmermann `glibc244.pdf`
Inspect ALL files in `./buckmaster/` and `./zimmermann/` (and read specific high-signal files from GitHub via `curl`/`gh api` as needed — NEVER download the 1.4 TB HF tarballs, only read HF `README.md` & `SHA256SUMS.parts`!):
1. **Buckmaster `navier-stokes-certificate-audit` (`1,018` Lean files + `ASSUMPTIONS.md` + `Audit/Common/Assumptions.lean`):**
   - Catalog EVERY explicit assumption in `ASSUMPTIONS.md` and `Audit/Common/Assumptions.lean` (especially CUDA / floating-point / `exp` / matmul / IEEE-754 / rounding / library assumptions!).
   - Inspect `tristanbuckmaster/navier-stokes` PR #1 and `certificate/nsorbit/` architecture, plus `tristanbuckmaster/navier-stokes-certificate-julia` (`STATUS.md`, `stages.toml`) to see WHICH verification stages are still incomplete or open in Julia!
2. **Zimmermann `glibc244.pdf` (`./zimmermann/glibc244.txt`, 67 KB):**
   - Extract the exact tables/worst-case ULP bounds across `glibc 2.44`, `CUDA`, `CORE-MATH`, `LLVM`, `Intel`, `AMD`, `musl` for `fp32/fp64/fp80/fp128` (especially `exp`, `log`, `sin`, `cos`, `pow`, `erfc`, `lgamma`, `j0/y0`, `fma`, and any worst-case >1 ulp or >1000 ulp anomalies!).
3. **Exact Bare-Operator Cross-Pollination (`Stage A -> B`, ZERO vocabulary smuggling, strict `NO_FORCED_LINK`):**
   - Map EXACT operator/assumption seams between:
     (a) Buckmaster's CUDA/`libm` floating-point audit gap <-> Zimmermann's `glibc 2.44` / `CUDA` / `CORE-MATH` worst-case ULP bounds;
     (b) Buckmaster's unforced self-similar blow-up coercive+finite-rank certificate <-> our `Foundation-0/continuum#107/#108/#109` (forced NS-388 blowup/computation, Resolution-Horizon $R^*$, weighted dwell `32`, endpoint noise `4/81`) — clearly distinguishing unforced DSS vs forced NS-388 (`NO_FORCED_LINK`!);
     (c) Zimmermann's `CUDA` / `glibc` non-deterministic ULP drift <-> our bit-exact SM_89 deterministic inference stack (`Moissanite-Labs/kernels#118/#119/#120`)!
4. **Actionable Post-Reset Codex Ultra Strike List:**
   - Identify the TOP 3 highest-value, concrete, falsifiable mathematical/Lean/certificate breakthroughs a `gpt-6.3-astra --thinking ultra` swarm can execute IMMEDIATELY after the ~00:53Z Codex reset (e.g., closing a concrete Lean assumption in `Assumptions.lean`, building an exact rational ULP-enclosure theorem bridging Zimmermann's bounds to PDE/inference verification, or proving a sharp unforced-vs-forced certificate comparison lemma).
Write your full T0 report to `./BUCKMASTER_ZIMMERMANN_T0_DEEP_MAP.md` (with exact file:line/URL citations & SOP-27 Why-Peel!) and a compact `<=25L` executive summary to `./BUCKMASTER_ZIMMERMANN_EXEC.md`.
