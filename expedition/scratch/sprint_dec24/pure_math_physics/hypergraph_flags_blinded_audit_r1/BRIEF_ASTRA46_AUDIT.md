# Blinded Independent Zero-Shared-Code Audit: Extremal Hypergraph & K4 Ramsey Flag Algebra Certificates

## Scope & Blinded Discipline
You are conducting an adversarial, zero-shared-code independent audit of a candidate exact-rational Flag Algebra certificate package located in the read-only snapshot:
`SNAPSHOT=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hypergraph_flags_blinded_r1`

Write all outputs strictly inside your working directory:
`OUT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hypergraph_flags_blinded_audit_r1`

Rules:
1. Treat `SNAPSHOT` as strictly read-only. Never modify, chmod, or delete anything in `SNAPSHOT`.
2. Do NOT import, copy, or reuse any code or tables from `SNAPSHOT` inside your independent verifier `independent_audit_hypergraph_flags.py`. Build all combinatorial generation, canonical isomorphism deduplication, flag-product counting, exact-rational PSD checking, slack verification, and sharpness-witness checking from first principles using ONLY Python standard library (`int`, `fractions.Fraction`, `itertools`, `json`, `math`, `hashlib`, etc. — ZERO `float`, ZERO `numpy`, ZERO `scipy`, ZERO external packages).
3. Enforce Law-3 / R4 rigor on all code you write: pure stdlib exact rational arithmetic, ZERO bare `assert` statements, `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with `0` stderr and `0` warnings.
4. Keep `PYTHONDONTWRITEBYTECODE=1` and `CUDA_VISIBLE_DEVICES=""`. Do NOT push to GitHub or Hugging Face.

## Audit Checklist (Execute Every Item)
1. **Snapshot Integrity & Inventory:**
   - Verify `SHA256SUMS` inside `SNAPSHOT`.
   - Inventory all 16 certificates in `SNAPSHOT/certificates/` and inspect `verification_report.json`, `independent_recheck_report.json`, `mutation_report.json`, `R4.json`, and `PRIOR_ART_HYPERGRAPH_FLAGS.md`.
2. **Zero-Shared-Code Independent Re-Proof (`independent_audit_hypergraph_flags.py`):**
   - Independently enumerate ALL unlabeled admissible target graphs / 3-uniform hypergraphs on $n$ vertices (checking isomorphism via canonical bitmask/permutation minimization from scratch) for EVERY certificate's forbidden-subgraph / induced-density specification.
   - Verify the candidate's target set matches your independently enumerated universe with ZERO missing or spurious admissible structures! (Flag Algebra proofs are trivially forged if even ONE admissible $n$-vertex hypergraph is dropped from the slack check.)
   - Independently enumerate all flags of each declared type $\sigma$ (with labeled vertex set $|\sigma|$ and unlabeled remaining vertices) and independently compute exact rational flag-product coefficients $p(F_1, F_2; H)$ and target objective densities $d(T; H)$ by exact subset/injection enumeration over all vertex permutations.
   - Independently verify every PSD matrix $Q_\sigma$ is symmetric and positive semidefinite over $\mathbb{Q}$ using exact rational pivoted $LDL^\top$ (checking every pivot $d_i \ge 0$, every zero pivot has an identically zero remaining Schur-complement row/column — no rank cheating or silent pivot drops).
   - Independently check the Flag Algebra master inequality on EVERY admissible $H$ in the full universe:
     $\text{obj}(H) + \sum_{\sigma} \langle Q_\sigma, P_\sigma(H) \rangle \le B$ (for upper bounds) or $\ge B$ (for lower bounds), checking exact equality / non-negative rational slack on every $H$ with exact `Fraction` arithmetic.
   - Independently check any symmetry-averaging / blowup / Ramsey / induced-density reductions claimed by any certificate! Make sure no hidden assumption, wrong normalization factor (e.g., $\binom{n}{k}$ vs $n^k$ vs labeled vs unlabeled), or wrong sign is smuggled in.
   - For every certificate claimed to be **sharp** (all 6 claimed sharp certificates, plus check whether any others are tight), independently verify the explicit extremal construction / blowup limit achieves the exact rational bound!
   - Perform a runtime zero-float trace check on the candidate's `verify_hypergraph_flags.py` (using `sys.setprofile` or AST + runtime hook) AND on your own `independent_audit_hypergraph_flags.py` to confirm ZERO `float` objects occur in arithmetic or certificate checking.
3. **Adversarial Attack & Soundness Audit (`adversarial_probe_hypergraph_flags.py`):**
   - Inspect `SNAPSHOT/verify_hypergraph_flags.py` line-by-line for trust-surface holes: JSON duplicate keys, bool-as-int (`isinstance(True, int)`), string/float smuggling, skipped target structures, unverified type-graph isomorphism, unverified flag labeling, missing symmetry check on $Q$, unverified zero-pivot Schur rows, malformed rational strings, skipped blowup/sharpness checks, bare `assert`s, or silent exception swallowing.
   - Build and run `>= 40` novel adversarial attack cases against `SNAPSHOT/verify_hypergraph_flags.py` (writing mutated temp copies inside `OUT/tmp_attacks/` and cleaning up afterwards). Every malformed/forged certificate MUST be rejected with non-zero exit code / explicit failure!
   - Also run the candidate's own `verify_hypergraph_flags.py`, `independent_recheck.py`, `mutate_hypergraph_flags.py`, and `run_r4.sh` against the read-only snapshot (redirecting any temp output to `OUT/candidate_repro/` if needed) to verify reproducibility and `3x R4` parity.
4. **Honest Novelty & Prior-Art Audit (Law 4):**
   - Audit every claim in `SNAPSHOT/PRIOR_ART_HYPERGRAPH_FLAGS.md` and every certificate's novelty tag (`N0`/`N1`/`N2`).
   - Confirm whether every bound is classical/known (`N0`) or genuinely new (`N1`/`N2`), checking Turán densities ($\pi(K_4^3) \le \dots$, $\pi(K_4^{3-}) \le \dots$, $F_{3,2}$, $K_4$ Ramsey / Goodman / Mantel / Turán / induced $K_4^-$ / Razborov / Baber-Talbot / Falgas-Ravry-Vaughan / Pikhurko literature). Flag any overclaimed novelty or inaccurate historical attribution.

## Required Deliverables in `OUT`
1. `BLINDED_AUDIT_VERDICT.md`:
   - Clear top-line verdict: `PASS`, `PASS_WITH_FIXES`, or `FAIL`.
   - Complete table of all 16 certificates: ID, problem, exact rational bound, universe size $|U_n|$ (independently verified), PSD rank/pivots, min rational slack, sharpness verified (Y/N), novelty tag (`N0`/`N1`/`N2`), independent re-proof status.
   - Explicit itemized findings: Blocking (`B1..Bk`) and Non-Blocking (`N1..Nm`), with exact file:line citations into `SNAPSHOT`.
   - Full adversarial probe results (`X/Y` caught vs any escapes) and `3x R4` parity table.
2. `independent_audit_hypergraph_flags.py` (zero shared code, pure stdlib, `3x R4` verified).
3. `adversarial_probe_hypergraph_flags.py` (`>= 40` novel probes, pure stdlib, `3x R4` verified).
4. `audit_summary.json` (machine-readable counts, hashes, per-certificate exact bounds, float count, probe pass/fail counts, `R4` results).
5. `candidate_hardening.patch` (unified diff against `SNAPSHOT` fixing any `B*` or `N*` findings if `PASS_WITH_FIXES`, or clearly noting `NO_PATCH_NEEDED` if clean `PASS`).
6. `SHA256SUMS` covering all deliverables in `OUT` (verified via `sha256sum -c SHA256SUMS`).
