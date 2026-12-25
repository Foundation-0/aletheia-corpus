# Civilizational Aerospace Engineering Strike: `OrbitSchur-Flight` (Exact Attitude Control, Conjunction Covariance Fusion & Bit-Budgeted Safe-Mode Telemetry)

Scope & Hard Rules:
- Pure physics, control theory, numerical linear algebra, and exact discrete mathematics for spacecraft attitude control, orbital debris conjunction screening, and deep-space fault-recovery telemetry (`--scope systems`).
- ZERO machine learning, neural networks, quantization of weights, inference engines, or GPU usage (`CUDA_VISIBLE_DEVICES=""`). ZERO Lean builds.
- Work strictly inside `$HOME/Projects/expedition/scratch/sprint_dec24/opus17_orbitschur_flight/`.
- Explicit disclaimer everywhere: mathematical/algorithmic research prototype evaluated on synthetic orbital & attitude scenarios only; NOT flight-certified avionics or operational space-traffic software.

Mission — Build a self-contained, production-clean, exact-verified package `orbitschur_flight` solving three coupled aerospace-safety bottlenecks:

1. **Module 1 — `attitude_wy.py` (+ `csrc/wy_attitude.c` C99 shared library compiled with `-O3 -fPIC -shared -lm`):**
   - Implement exact zero-field-safe rank-1 Householder-WY `SU(2)`/`SO(3)` quaternion/spinor attitude propagator $G = I - (1 - q) u u^*$ using `-expm1` cancellation protection for near-zero angular-rate steps (`||omega|| dt -> 0`).
   - Implement exact rational ($\mathbb{Q}/\mathbb{Q}[i]$) verification oracle proving unit-norm conservation, zero-axis continuity, and exact `Q1.15` fixed-point rounding sticking-floor (`R_stick`) trapping intervals (e.g., showing exactly when radiation-hardened fixed-point flight controllers trap small-rate corrections in persistent deadbands, including the `q = 4/5` 5-value sticky trap `[-2, 2]` and aligned-axis condition-number blowup $\kappa_2(P_{64}) = 2^{64}$ vs safe re-orthogonalization / dithered update).
   - Benchmark (`bench1_attitude_wy.py`): $10^5$-step LEO tumble + micro-pointing campaign comparing `Householder-WY` (Python + C99) vs standard Rodrigues, RK4 quaternion, and naive fixed-point `Q1.15` (reporting unit-norm drift, pointing error in arcsec, `Q1.15` sticking-floor deadband failure vs repair, and C99 speedup).

2. **Module 2 — `conjunction_schur.py` (Woodbury-Schur Multi-Station Debris Conjunction Fusion & Correlated-Drag Fault Audit):**
   - Implement exact multi-station precision fusion $P^{-1} = P_0^{-1} + H_S^\top \Sigma_{N,SS}^{-1} H_S$ and rank-$k$ Woodbury-Schur incremental station add/drop/blackout updates under **correlated thermospheric-drag / solar-flux nuisance noise** ($\rho > 0$), plus greedy Schur-complement tracking-station scheduler maximizing $\frac{1}{2}\log\det(I + H_S^\top \Sigma_{N,SS}^{-1} H_S)$.
   - Implement **exact non-Gaussian maneuver/bias fault audit (`grounding_audit`)**: explicitly test a same-covariance non-Gaussian unmodeled thruster/drag fault (constructed with identical second-moment covariance $C$ to the nominal Gaussian model) showing exact mutual-information loss (including an exact rational discrete verification case of the `LogForm` identity $I(X;Z)-I(X;Y)=I(X;E|Y)-I(X;(Y,E)|Z)+I(X;Z|Y,E)$ and the centered-Gaussian 99%-retention / 95%-confidence sample-size floor $n \ge 384$).
   - Benchmark (`bench2_conjunction_schur.py`): synthetic $N=500$ LEO conjunction catalog with correlated drag noise across ground radar/optical stations — compare correlated-Schur whitening vs diagonal independent-station fusion (miss rate on high-risk conjunctions, false-maneuver fuel rate, Woodbury incremental screening speedup over full matrix re-factorization, and non-Gaussian fault detection gap).

3. **Module 3 — `telemetry_horizon.py` (Exact Finite-Bit Safe-Mode & Light-Time-Delay Memory-Horizon Scheduler):**
   - Implement exact zero-float (`int`/`fractions.Fraction`) finite-automaton memory-horizon analyzer for spacecraft safe-mode / thruster-recovery controllers under $H$-step deep-space light-time delay:
     - Exact autonomous minimum state count $|C|_{\min}^{\mathrm{aut}} = |Q/E_H|$ via partition refinement.
     - Exact non-autonomous feedback capacity check ($K^{H+1} \ge \max_{|u|=H}|T_u(Q)|$ plus overlapping-window reachability consistency).
     - Exact idle-constrained binary sequence capacity $N_2(9) = 60 < 64$ showing why a 64-state dihedral attitude-symmetry recovery table ($D_{32}$) requires strictly 3 symbols (impossible in 2 symbols) and exact protected-bit walls for delayed recovery horizons (`H=8`, delays `12/16/25` -> `1/1/2` protected bits, walls at `17` & `26`, digital `13/17/26` vs packed `25/33/50`).
   - Benchmark (`bench3_telemetry_horizon.py`): verify all exact integer/rational walls and generate a deterministic design table of minimum downlink bits vs light-time delay and fault-group size.

4. **Verification, Packaging & Receipt (MANDATORY):**
   - ZERO bare `assert` statements anywhere in package or tests (use explicit `if not ...: raise ValueError(...)` checks so `-I -O -B` executes 100% of assertions!).
   - Build a unified test suite `tests/verify_all.py` covering exact-$\mathbb{Q}$ oracles, C99-vs-Python parity, negative controls / adversarial failure cases, and deterministic benchmark reproducibility.
   - Run `tests/verify_all.py` in ALL THREE isolated Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm 100% pass and byte-identical JSON outputs under `results/`.
   - Include clean `pyproject.toml`, `LICENSE` (Apache-2.0), `README.md` (clear first-principles explanation + exact tables + synthetic non-flight-certified disclaimer), and `SHA256SUMS` (verified `sha256sum -c SHA256SUMS`).
   - Write concise receipt (`<=30L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS17_ORBITSCHUR_FLIGHT_RECEIPT.md` with exact check counts (`3x -I`), benchmark highlights, C99 speedup, `SHA256SUMS` count, and file paths.
