# Blinded Zero-Shared-Code Mathematical & Adversarial Audit: Exact-Rational Noncommutative SOS Certificates (Bell / Contextuality / NPA / DI-Randomness)

## Target Snapshot (READ-ONLY — DO NOT MODIFY)
- Blinded candidate snapshot: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/nc_sos_bell_blinded_r1/`
- Your working & output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/nc_sos_bell_blinded_audit_r1/`

Do NOT access any external directories outside this snapshot and your working directory. Do NOT modify any file inside the read-only snapshot.

---

## Audit Mandate (Adversarial Multi-Basis Verification — Law 3 & Law 4)
You are auditing a candidate release claiming `24` exact-rational Noncommutative Sum-of-Squares (NC-SOS) certificates across Bell inequalities (`A01–A12`), NPA hierarchy levels (`B01–B09`: `I3322` L1+AB/L2/L3, `CGLMP3` L1+AB/L2, `CGLMP4` L1+AB/L2, `I4422` L1+AB/L2), and Device-Independent Randomness (`C01–C03`), with `8` exact zero-gap sharp certificates, `4` provisional `N1_provisional` tags (`B04–B07`), exact Gaussian-rational quantum realizations attaining `L <= U`, `1,140/1,140` mutations killed, and `3x R4` parity.

Perform a complete, ruthless, zero-shared-code audit in your working directory:

### 1. Snapshot Integrity & Candidate Suite Execution
1. Run `sha256sum -c SHA256SUMS` inside the read-only snapshot (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`).
2. Run the candidate's own scripts (`verify_nc_sos_bell.py`, `independent_recheck.py`, `mutate_nc_sos_bell.py`, `run_r4.sh`) cleanly without modifying the RO snapshot (run against a temporary copy in your working dir if any script writes JSON reports to CWD, and clean up afterwards!). Inspect AST of both candidate verifiers for zero floats (`float`, `math.sqrt`, `numpy`, `scipy`) and zero bare `assert`s.

### 2. Zero-Shared-Code First-Principles Re-Derivation (`blinded_recheck_nc_sos_bell.py`)
Write a completely independent, pure-stdlib Python (`int` / `fractions.Fraction` only, `0` floats, `0` imports from the snapshot!) verifier from mathematical first principles:
1. **Quotient *-Algebra Rewriting System:** Independently implement canonical normal-form reduction for involution algebras ($X^2 = 1$), projector algebras ($P^2 = P$, orthogonality $PQ = 0$), and party-commutation relations, verifying confluence / Hermitian involution $(m_a^\dagger m_b)^\dagger = m_b^\dagger m_a$ on every word appearing in all `24` certificates.
2. **Exact-Rational Polynomial Identity & Ideal Terms:** Re-check the exact noncommutative identity
   $$U\cdot 1 - B + \sum_i \mu_i (C_i - c_i \cdot 1) + \sum_i (f_i C_i + C_i f_i^\dagger) = \sum_{a,b} Q_{ab}\,\mathrm{red}(m_a^\dagger m_b)$$
   coefficient by coefficient in exact `Fraction` arithmetic for ALL `24` certificates, paying special adversarial scrutiny to:
   - the `A10` Hardy ideal terms $f_i C_i + C_i f_i^\dagger$ (confirming $C_i$ is genuinely a Hermitian projector with $c_i = 0$ so $\langle f_i C_i + C_i f_i^\dagger \rangle = 0$ holds unconditionally on every state satisfying $\langle C_i \rangle = 0$ via Cauchy-Schwarz!),
   - the `C01–C03` DI-Randomness eavesdropper-algebra relations (`1+AB+E`, confirming `E` commutes with `A, B` and the guessing-probability objective / CHSH constraint are faithfully encoded without missing sign or normalization factors!),
   - exact canonical definitions of `CHSH`, tilted CHSH, `Mermin3`, `Svetlichny3`, `GYNI3`, `Peres-Mermin`, `KCBS`, `Elegance/Gisin`, `Hardy`, `BC3/BC4`, `I3322`, `CGLMP3`, `CGLMP4`, `I4422` against standard physics literature conventions!
3. **Exact Fraction-Free Rational PSD Verification:** Independently check symmetry ($Q = Q^\top$) and exact rational LDL^T / Schur PSD (confirming every pivot $\ge 0$ AND every zero pivot has an identically zero remaining Schur row/column!) on ALL `24` Gram matrices (including the `88x88` `B03_I3322_L3` and `85x85` `B07_CGLMP4_L2` matrices!).
4. **Exact Gaussian-Rational Quantum Realizations (`L = Tr(rho B)`):** Independently verify for ALL `24` certificates that $\rho$ is Hermitian, $\mathrm{Tr}(\rho) = 1$, $\rho \succeq 0$ (exact rational / Gaussian-rational PSD!), every operator satisfies exact Hermiticity, involution/projector, orthogonality, and party-commutation relations, every equality constraint $\mathrm{Tr}(\rho C_i) = c_i$ holds EXACTLY, and $\mathrm{Tr}(\rho B) = L \le U$ (with $L = U$ on all `8` sharp certificates)!

### 3. Adversarial Attack & Code-Hardening Probes (`blinded_adversarial_probes.py`)
Inspect both `verify_nc_sos_bell.py` and `independent_recheck.py` line by line and run adversarial attack probes on temporary copies inside your working directory testing:
- ideal-term abuse (non-projector $C_i$ or $c_i \ne 0$ or asymmetric $f_i C_i$ without $C_i f_i^\dagger$),
- eavesdropper non-commutation / normalization attacks on `C01–C03`,
- complex / Gaussian-rational non-PSD density matrix $\rho$ with positive diagonal,
- zero-pivot nonzero-Schur-row tampers,
- `MANIFEST.json` / `STATEMENTS` binding escapes, strict JSON parsing escapes (surrogates, booleans, duplicate keys, trailing newlines), unclosed file handles.

### 4. Prior-Art & Novelty Audit (`PRIOR_ART_NC_SOS_BELL.md`)
Critically audit the `N1_provisional` novelty tags on **`B04_CGLMP3_L1AB`, `B05_CGLMP3_L2`, `B06_CGLMP4_L1AB`, `B07_CGLMP4_L2`**:
- Check whether exact-rational (zero-float) NC-SOS certificates for CGLMP3/CGLMP4 already appear in prior published literature (e.g. Acín-Durt-Gisin-Latorre, Navascués-Pironio-Acín, Zohren-Gill, Tavakoli et al. RMP 2024, Magron-Wang TSSOS/NCTSSOS, Klep-Magron-Povh, Pironio-Navascués-Acín 2010, etc.) or whether `N1_provisional` (or `N0` downgrade) is justified, and flag the `B07 > B06` rounding slack transparently.

### 5. Deliverables
1. `blinded_recheck_nc_sos_bell.py` (run with `3x R4` parity: `-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout) + JSON report.
2. `blinded_adversarial_probes.py` + JSON results.
3. If any verifier hardening bugs exist, produce a clean unified diff patch `candidate_hardening.patch` relative to the snapshot root (and verify on a temporary patched copy inside your working dir).
4. **`BLINDED_AUDIT_VERDICT.md`** stating an unambiguous verdict (`PASS`, `PASS_WITH_FIXES`, or `FAIL`), exact audited counts, novelty verdict (`N0` vs `N1_provisional`), every blocker/non-blocker finding, and reproduction commands.
