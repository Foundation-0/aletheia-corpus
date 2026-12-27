# Round 2 Adversarial Ping-Pong, Soundness Audit & Execution: Grid-Cert-Q (Exact-Rational Stability & Fault Ride-Through Certification for 100%-Renewable Low-Inertia Grids)

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike1_grid_cert_q`.
CPU-only, `CUDA_VISIBLE_DEVICES=""`, Python 3 stdlib ONLY (`fractions.Fraction`, `math`, `json`, `hashlib`, etc.; zero external packages, zero bare `assert`s — use explicit `if ...: raise ValueError(...)`).

## Context
Read `PROMPT_OPUS56_GRID_CERT_Q_R1.md` and Round 1's 1,305-line validated dyadic ball-arithmetic / Taylor-model flow-tube synthesizer at `deliverable/grid_cert_engine.py`.
Round 1 completed the core validated flow-tube engine (`ball`, `bmul`, `bsincos`, Taylor models, `PWL`/`Soft` inverter current saturation, Kron reduction, Picard-Lindelof enclosures, near-orthogonal `TubeSet` reorientation, and `tube_ride_through`) and hit its 1200s wall timeout right before finishing the certificate generator driver, zero-shared-code checker, mutation tests, and final docs.

## Your Round 2 Mission (Adversarial Audit -> Complete -> Execute -> Zero-Shared-Code Verify -> Seal)

### 1. Adversarial Mathematical Soundness Audit of `deliverable/grid_cert_engine.py`
Audit EVERY mathematical primitive in `deliverable/grid_cert_engine.py` with extreme rigor:
- Check `ball`, `bmul` (is `+2` tight/sound for all signs and magnitudes?), `badd`, `bneg`, `bsup`, `bdivint`, `binv_pos` (zero/negative guard!), `_sincos_point` & `bsincos` (exact Taylor truncation remainder + outward rounding!), Taylor model multiplication `tdot`/`tball`/`tsincos`, `PWL` and `Soft` saturation bounds (especially across non-smooth saturation kinks!), `kron` admittance reduction, `picard` contraction/inclusion proof, `advance`, `segment_set`, and terminal Lyapunov/ROA capture `captured(...)`.
- Document EVERY soundness flaw, subtle edge case, rounding gap, or missing truncation fix you catch in `deliverable/AUDIT_R1_ENGINE.md`, and fix every single one cleanly in `deliverable/grid_cert_engine.py`!

### 2. Complete Certificate Synthesizer & Generate All Civilization-Impact Benchmarks (`deliverable/generate_grid_certs.py` -> `deliverable/certificates/*.json`)
Make sure the synthesized certificate suite proves ALL FOUR core civilization-impact claims with exact rational arithmetic:
1. **Low-Inertia Saturated GFM Inverter — Certified Safe CCT & Certified Instability Witness (Two-Sided CCT Bracket):**
   - Synthesize an exact certified **fault ride-through tube** (`SAFE` up to $t_{\text{safe}}$) AND an exact certified **loss-of-synchronism / instability witness** (`UNSAFE` at $t_{\text{unsafe}} > t_{\text{safe}}$) for a low-inertia grid-forming (GFM) inverter under hard hardware current saturation $I_{\max}$, producing a tight machine-checkable rational bracket $t_{\text{safe}} < \text{CCT} \le t_{\text{unsafe}}$.
2. **Linearization-Blindness Counterexample (Why Current Grid Certification Tools Fail):**
   - Construct an explicit, physically realistic low-inertia GFM contingency where standard linearized small-signal eigenvalue analysis certifies strict stability ($\max \operatorname{Re}(\lambda) < 0$), YET exact nonlinear rational flow-tube certification proves unavoidable **loss of synchronism** under current saturation and fault clearing!
3. **Saturation-Aware Controller Breakthrough (Exact Rational Advantage Proof):**
   - Compare a standard droop/VSM GFM inverter against an improved **saturation-aware / virtual-impedance / dynamic-damping GFM controller** at the **exact same hardware current limit $I_{\max}$**, and certify with exact rational flow tubes that the improved controller achieves a strictly larger certified Critical Clearing Time (and larger certified terminal Region of Attraction) — with concrete % CCT gain certified!
4. **Multi-Bus 100%-Renewable Low-Inertia Grid Contingency (3-Bus / 4-Bus / IEEE-9-Bus Reduced Kron Network):**
   - Certify nonlinear fault ride-through AND post-fault small-signal damping margin on a multi-inverter zero-synchronous-inertia (or ultra-low-inertia) Kron-reduced network (pushing to as many buses as runs cleanly in <60s total CPU wall time — aim for at least 3-bus/4-bus full nonlinear flow-tube + IEEE 9-bus Kron-reduced contingency if feasible within runtime budget!).

### 3. Zero-Shared-Code Independent Verifier (`deliverable/check_grid_certificate.py`)
- MUST share **ZERO** code with `grid_cert_engine.py` (no imports from `grid_cert_engine.py`!).
- Uses independent exact integer / `fractions.Fraction` outward-rounded interval arithmetic (NOT copying `grid_cert_engine.py`'s helpers) to independently verify EVERY certificate in `deliverable/certificates/*.json`:
  - Re-derives Kron reduction from raw network parameters,
  - Independently checks every Picard-Lindelof enclosure step $X(t_k) + [0, h] \cdot f(B_k) \subseteq B_k$ and step-to-step inclusion $X(t_{k+1}) \subseteq X_{k+1}$,
  - Independently checks saturation bounds, frequency/angle safety envelopes, terminal Lyapunov/ROA invariance $\dot{V}(x) < 0$ on the capture boundary, and instability barrier escape for `UNSAFE` witnesses!
- Distinct fail-closed exit/status codes (`ACCEPT`, `MATH_REJECT`, `SCHEMA_REJECT`, `EXEC_ERROR`).

### 4. Adversarial Mutation Suite + 3x R4 Mode Parity (`deliverable/mutation_tests.py`)
- Construct at least **12** distinct adversarial certificate mutations (perturbed step enclosure, overstated safe CCT, weakened current saturation limit, forged Kron admittance, fake terminal capture radius, flipped instability witness, dropped fault segment, float-injected JSON token, etc.).
- Verify: `100%` of valid certificates `ACCEPT` and `100%` of mutated certificates `MATH_REJECT` or `SCHEMA_REJECT` (`0` false accepts, `0` crashes counted as rejections!).
- Verify **byte-identical** verification summary JSON across all 3 Python modes:
  - `python3 -I -B deliverable/check_grid_certificate.py --all --json`
  - `python3 -I -O -B deliverable/check_grid_certificate.py --all --json`
  - `python3 -I -B -W error deliverable/check_grid_certificate.py --all --json`

### 5. Clean Documentation, Seal & Compact Findings
- Write `deliverable/THEOREMS.md` (exact mathematical statements, Picard/Lyapunov/barrier theorems, scope, assumptions, and limitations), `deliverable/README.md` (clean public prose, NO em dashes U+2014, NO `/home/` paths, NO internal IDs), and seal `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` clean, `0` `__pycache__`).
- Write `deliverable/FINDINGS.md` (`<=38` lines) reporting:
  - Every bug/gap caught & fixed in Round 1's `grid_cert_engine.py`,
  - Exact rational CCT bracket `[t_safe, t_unsafe]` for baseline vs saturation-aware GFM controller (+ % CCT gain),
  - Exact linearization-blindness counterexample numbers (linear eigenvalues vs certified nonlinear escape time),
  - Multi-bus low-inertia grid certification results (bus count, states, step count, wall time),
  - Independent checker verdict, mutation kill score (`K/K`), 3x R4 SHA-256, and `SHA256SUMS` count.

Execute everything completely and verify every single command on disk before finishing.
