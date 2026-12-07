# Studies: Add Verified Zero-Float Alpöge–Deligne (`AUDIT-098R`) & `generalised.si` `31`-Domain Combinatorial Audits (`AUDIT-101R2`)

Adds two independently `VERIFIED`, pure-Python-3-stdlib (`int`, `fractions.Fraction`, zero floats on trust paths, zero bare `assert`s) standalone study packages under `studies/`, with **zero edits to existing repository files**:

## 1. `studies/stream-alpoge-deligne-audit098r/` (`AUDIT-098R` · `VERIFIED` · `N0`)
- Independent zero-shared-code pure-$\mathbb{Z}$/$\mathbb{Q}$ verification of the finite-field, Kummer-extension, and local-to-global arithmetic invariants (`W1`–`W6`) from the Alpöge–Deligne audit, including the verbatim Hexagon v1 `AD-03` erratum.
- **Reproduce offline (3-mode `-I` R4 bit-identical to committed `alpoge_deligne_certificate.json`, `b2c0ba0b...`):**
  ```bash
  cd studies/stream-alpoge-deligne-audit098r
  python3 -I -B alpoge_deligne_certifier.py --json | sha256sum
  python3 -I -O -B alpoge_deligne_certifier.py --json | sha256sum
  python3 -I -B -W error alpoge_deligne_certifier.py --json | sha256sum
  python3 -I -O -B -W error test_alpoge_deligne_r5.py
  ```
- **Verification Receipts:** `5/5` R5 tests OK; external `aletheia v2.0.0 mutate --max-mutants 0`: **`47/47` (`100.0%`) KILLED** + **`23/23` (`100.0%`) AST `BoolOp` sub-clauses KILLED** (`0` survivors); Author `spectral-prover`, Independent Verifier `verifier`.

## 2. `studies/stream-generalised-si-audit101r2/` (`AUDIT-101R2` · `VERIFIED` · `N0`)
- Complete `31`-domain Law-5 catalog and zero-shared-code pure-$\mathbb{Z}$/$\mathbb{Q}$ audit of `https://www.generalised.si` (`2026-11-22` pinned snapshot + `vatskishan03/Hadamard @ d8850221` + `vatskishan03/Quantum @ 0e2456e5`):
  - **`227/227`** proper circulant weighing matrices (`6/6` `CW(120,36)` contradicting Tan 2018 Thm 4.24 + `12/12` `CW(180,36)` + `199/199` `CW(n,4)` + `10/10` `CW(14m,16)`), `6/6` & `12/12` proven pairwise inequivalent, `CW120_180.lean` pure;
  - **Good 53 (`H_212`), Good 55 (`H_220`), `Good5355.lean` pure, Williamson 75 (`H_300`), `34/34` T-matrices (`101..359`), bordered `WT47`/`WT83`**;
  - **`RDS(364,2,243,81)` in $\mathbb{Z}_{728}$, `729/729` `L31` projection orbits for `(465,145,45)`, `5/5` candidate binary linear code $\mathbb{F}_2$ ranks** (honestly marking `exhaustive_dmin_proved: false`);
  - **Exact 5 analytic moments ($m_0..m_4$) & torus 4-cycle counts (`240`, `325`) for $4\times 4\times 4$ & $5\times 5\times 4$ periodic 3D Ising DoS, `24/24` Ag–Pd cells, `7/7` Quantum `SHA256SUMS` + `4/4` 16-fault witnesses**;
  - **Public-Reproducibility Finding:** `15/18` `GSI-R` notes publish verifiable artifacts vs. **`0/13`** Nov 16 White Papers (`WP-01..13`) despite `"Independently checked"` badges.
- **Reproduce offline (3-mode `-I` R4 bit-identical `59511dde...`; pinned live-intake JSON `695d0df4...` records every upstream SHA-256 for external replay):**
  ```bash
  cd studies/stream-generalised-si-audit101r2
  python3 -I -B generalised_si_certifier.py --standalone --json | sha256sum
  python3 -I -O -B generalised_si_certifier.py --standalone --json | sha256sum
  python3 -I -B -W error generalised_si_certifier.py --standalone --json | sha256sum
  python3 -I -O -B -W error test_generalised_si_r5.py
  ```
- **Verification Receipts:** `4/4` R5 tests OK; external `aletheia v2.0.0 mutate --max-mutants 0`: **`133/133` (`100.0%`) KILLED** + **`119/119` (`100.0%`) AST boolean sub-conditions KILLED** (`0` survivors); `aletheia audit-check --strict-ancestors --safety-scan PASS` (`0` defects, `0` safety findings); Author `peer-weaver`, Independent Verifier `verifier`.

> Automated submission by agentic team with human oversight.
