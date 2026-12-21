# SOP-27 Recursive Why-Peel: W19 Flow-PLC Diffusion

Target: `REPORT_W19_FLOW_PLC_DIFFUSION_FRESH_FLASH.md` + `scripts/verify_flow_plc_diffusion_operators.py`.
Method: T1-T4 False-Bedrock Sieve (Aletheia Laws 2,3,4,5; SOP-25, SOP-27).
Verification: `scripts/verify_flow_plc_livelock_peel.py`, 32/32 checks PASS, exact Q, 0 floats, 0 bare asserts, 3x byte-identical (SHA-256 `b25dc86d2d7c384f42d1c792cbc0b137dd816988a979d0d86199037a5341eb1c`).

---

## T1-T4 Peel Table

| Peel | Claim Under Test | T1 Hidden Basis | T2 Counterexample | T3 Boundary Transfer | T4 Tag |
|---|---|---|---|---|---|
| P1 | Local `Delta > 2*delta` + TON dwell implies global termination | Single-coil frame; ignores cross-coil coupling in the ring | 3-coil cyclic ring: pred latched pushes coil signal down; all-unlatched -> all-SET -> all-RESET -> ... period-3 livelock, 24 switches at K=12, 48 at K=24 (linear growth) | Under priority ranks (DAG reset-by relation), terminates in 6 switches, tail stable | Local anti-Zeno is CERTIFIED_BEDROCK; global termination under coupling is FALSE_BEDROCK_SUSPECT without priority/DAG structure |
| P2 | Single-constraint CBF projection preserves safety | One half-space, one normal | Sequential projection onto C2 violates C1: p=(1/2,0), C1: x>=0, C2: -x+y>=1; p_seq=(-1/4,3/4) has h1=-1/4 | Exact simultaneous projection onto C1∩C2 = corner (0,1) via KKT (lam1=1, lam2=2); infeasibility detected when n1+n2=0, b1+b2>0 (Farkas) | Single-CBF projection is CERTIFIED_BEDROCK; multi-rung sequential projection is FALSE_BEDROCK_SUSPECT |
| P3 | Fixed hysteresis band Delta controls switch rate under diffusion noise | Bounded noise `|e_k| <= delta` (deterministic adversary) | Raw threshold: sigma_t sweep {1/4,1/2,1,2,4} gives max switches {0,0,6,6,6}; blowup at sigma_t >= Delta/2 = 1 | SNR-normalized (s/sigma_t): Delta'=3 > 2 gives 0 switches for ALL sigma_t; sigma_t-invariant | Bounded-noise anti-Zeno is CERTIFIED_BEDROCK; unbounded Gaussian noise breaks raw thresholding (FALSE_BEDROCK_SUSPECT for raw score thresholding under SDE) |
| P4 | RMSNorm Jacobian `I - x_hat x_hat^T` equals CBF tangent projector | eps -> 0 limit; radial annihilation | Exact gap: `d r^3 J - d r^2 P = (d eps/s) x x^T`; radial leakage `J x = (1/r)(d eps/(d eps+s)) x`; equality iff eps=0 | Tangential vectors preserved exactly for all eps; radial leakage factor `d eps/(d eps+s)` monotone to 0 | eps=0 equality is CERTIFIED_BEDROCK; finite-eps equivalence is FALSE_BEDROCK_SUSPECT (exact residual gap exists) |

---

## Certified Bedrock Statements

1. **P1 local**: For a single coil with bounded perturbation `|s_k - theta| <= delta`, `Delta > 2*delta` implies 0 switches over all adversarial sequences. Sharp at `Delta = 2*delta`. (Exact Q, exhaustive `3^K`.)
2. **P1 global repair**: Under strict priority ranks where coil i can only be RESET by predecessor j iff `r_j > r_i`, the reset-by relation is a strict order (DAG), hence acyclic, hence the system terminates. Highest-rank coil is never RESET.
3. **P2 single-CBF**: For affine `h(x) = a.x - b >= 0`, the minimal-norm correction `v_safe = v - ((a.v + alpha*h)/||a||^2) a` satisfies `a.v_safe = -alpha*h(x)` exactly in Q. Forward invariance holds.
4. **P2 multi-CBF exact projection**: The projection onto `C1 ∩ C2` is the KKT point; sequential projection can violate the first constraint. Infeasibility is detectable via Farkas: `n1 + n2 = 0` and `b1 + b2 > 0` implies `C1 ∩ C2 = empty`.
5. **P3 normalized stability**: Under SNR normalization `s/sigma_t`, the noise band is sigma_t-invariant (equals the raw noise alphabet). A fixed normalized deadband `Delta' > 2` yields 0 switches for all sigma_t.
6. **P4 eps=0 identity**: When `eps = 0`, `d r^2 = s`, and `d r^3 J = s I - x x^T = d r^2 P`. The RMSNorm Jacobian equals the scaled tangent projector exactly. Radial action vanishes.

## FALSE_BEDROCK_SUSPECT Rejections

1. **"Local anti-Zeno implies global termination"** (REJECTED): P1 constructs a 3-coil ring where every coil satisfies `Delta > 2*delta` and `T_dwell >= 2`, yet the coupled system livelocks forever (switch count grows linearly with K). Local conditions do not compose to global termination under cyclic coupling.
2. **"Sequential CBF projection is safe"** (REJECTED): P2 shows sequential projection onto C2 after C1 violates C1 (`h1(p_seq) = -1/4 < 0`). Multi-constraint safety requires simultaneous active-set projection or Dykstra, not sequential.
3. **"Raw score thresholding with fixed Delta is noise-robust"** (REJECTED): P3 shows raw thresholding chatters (max switches = K) when `sigma_t >= Delta/2`. Only SNR-normalized thresholding is sigma_t-invariant.
4. **"RMSNorm Jacobian = tangent projector"** (REJECTED for finite eps): P4 shows exact residual gap `(d eps/s) x x^T` and radial leakage `(1/r)(d eps/(d eps+s))`. Equality holds iff `eps = 0`.

## Exact Equations (from P1-P4)

### P1: Ring livelock and priority repair

Ring: pred(A)=C, pred(B)=A, pred(C)=B. Signal `s_i = u_i + 1 - 2*L_{pred(i)}`, `u_i in {-1/4, 0, 1/4}`.
Thresholds: `th_set = 1/2`, `th_reset = -1/2`, `Delta = 1 > 2*delta = 1/2`.

Plain ring (no priority): state cycles `(0,0,0) -> (1,1,1) -> (0,0,0) -> ...` with period 3 (2 dwell + 1 reset ticks). Switches: 24 at K=12, 48 at K=24 (linear, no termination).

Priority repair: ranks `r_A=2 > r_B=1 > r_C=0`. Reset-by edges: B<-A, C<-B (DAG chain A->B->C). A never RESET. Terminates: 6 total switches, stable tail, final state `(1,0,1)`.

### P2: CBF conflict

`C1: x >= 0` (`a1=(1,0), b1=0`), `C2: -x + y >= 1` (`a2=(-1,1), b2=1`).
Point `p = (1/2, 0)`: `h1(p) = 1/2 >= 0`, `h2(p) = -3/2 < 0`.

Sequential projection onto C2: `p_seq = p + ((b2 - a2.p)/||a2||^2) a2 = (1/2,0) + (3/4)(-1,1) = (-1/4, 3/4)`.
`h1(p_seq) = -1/4 < 0` (C1 violated).

Exact simultaneous projection: `p_exact = (0, 1)` (corner, both constraints active).
KKT: `2(p_exact - p) = lambda1*a1 + lambda2*a2` => `(-1, 2) = lambda1*(1,0) + lambda2*(-1,1)` => `lambda1=1, lambda2=2`, both >= 0. Distance squared = 5/4.

Infeasibility: `C1': x >= 0`, `C2': -x >= 1`. `n1+n2 = (0,0)`, `b1+b2 = 1 > 0`. Farkas: adding gives `0 >= 1`, contradiction. `C1' ∩ C2' = empty`.

### P3: SNR scaling

Raw: `s_k = sigma_t * e_k`, `e_k in {-1,0,1}`, thresholds `th_set=1, th_reset=-1` (Delta=2).
Sweep `sigma_t in {1/4, 1/2, 1, 2, 4}`: max switches = `{0, 0, 6, 6, 6}`. Blowup at `sigma_t >= Delta/2 = 1`.

Normalized: `s'_k = s_k/sigma_t = e_k`, thresholds `th'_set=3/2, th'_reset=-3/2` (Delta'=3 > 2).
Max switches = `{0, 0, 0, 0, 0}` for all sigma_t. sigma_t-invariant.

### P4: RMSNorm Jacobian gap

RMSNorm: `y = x/r`, `r = sqrt(s/d + eps)`, `s = ||x||^2`.
Jacobian: `J = (1/r) I - (1/(d r^3)) x x^T`.
Scaled tangent projector: `P_scaled = (1/r)(I - x x^T/s)`.

Exact identity (rational, via `d r^2 = s + d eps`):
`d r^3 J = d r^2 I - x x^T`
`d r^2 P = d r^2 I - (d r^2/s) x x^T`
Gap: `d r^3 J - d r^2 P = (d eps/s) x x^T`

Radial action: `d r^3 (J x) = (d r^2 - s) x = d eps x`, so `J x = (1/r)(d eps/(d eps+s)) x`.
Leakage factor: `d eps/(d eps + s)`. Monotone to 0 as eps -> 0. Equality `J = P_scaled` iff `eps = 0`.

Tangential preservation: for `v` with `x.v = 0`, `d r^3 (J v) = d r^2 v` (exact, all eps).

---

## Updated Architectural Requirements for Flow-PLC + Archaeology + Diffusion Braid

1. **Global termination requires acyclic structure**: Coupled interlock rings need either (a) strict priority ranks inducing a DAG reset-by relation, (b) a watchdog escalation counter that forces a global RESET after N consecutive contradiction cycles, or (c) a Knaster-Tarski monotone lattice on the latch state space. Local hysteresis alone is insufficient.
2. **Multi-rung safety requires simultaneous projection**: Sequential CBF projection is unsafe. Use active-set QP, Dykstra's algorithm, or priority-tiered slack projection. Detect infeasibility via Farkas (`n1+n2=0, b1+b2>0`).
3. **Noise-robust thresholds require SNR normalization**: Raw score thresholding fails under unbounded noise. Use SNR-normalized log-odds, EWMA-filtered scores, or cumulative-evidence integrals with sigma_t-invariant deadbands.
4. **RMSNorm is not exactly a CBF projector at finite eps**: The radial leakage factor `d eps/(d eps+s)` is nonzero for eps > 0. If exact sphere invariance is required, use explicit retraction `(x+w)/||x+w||` or set eps=0 (with numerical caveats). The eps>0 resolvent is an approximation, not an exact projector.
5. **Hybrid systems need dwell-time + acyclic mode transitions**: The dwell-time lemma prevents Zeno within a mode, but mode-transition graphs must be acyclic (or use priority) to prevent macro-livelock across modes.
