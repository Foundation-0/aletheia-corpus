# W19 | Laminar-PLC-Hone-Verge Diffusion Synchronous Scan Cycle

LPI-230 through 233, with the LPI-229 INTELLECT-4 bridge. Design freeze for `W19-CPP20-DSSC-STAGE1`. Status **specified, CPU promotion pending**. The executable pair audit below is separate from the proposed benchmark. Use the accompanying `SOP27_WHY_PEEL_W19_GRAND_BRAID.md` for the evidence boundary and successor probes.

**Decision.** Adopt one synchronous transaction and two typed updates. For discrete constraints, protect a verified prefix of a priority order while allowing speculative assignments elsewhere. For continuous flow, separate the wanted transport subspace from nuisance directions before claiming a contraction. Safety, progress, solution quality and compute savings have separate tests. A failed verifier can veto publication even when the dynamics converge.

## 1. Evidence and exact operator matrix

Local references are relative to this directory. Each row pairs `RECEIPT_W19_<key>.md` with the indicated source. Prefixes of SHA-256 identify the stdout reproduced with `python3 -I -B`, adding `-O` and separately `-W error`. All three matched per script. Names below expand to `scripts/verify_<name>.py`.

|Key|Source and anchors|Script, passes, hash prefix|
|---|---|---|
|FLOW_FLASH_FRESH|REPORT_W19_FLOW_PLC_DIFFUSION_FRESH_FLASH.md §§1,3, F1..3|flow_plc_diffusion_operators 31 6a59f6bc9743|
|FLOW_SOP27_PEEL|SOP27_WHY_PEEL_W19_FLOW_PLC_DIFFUSION.md P1..4|flow_plc_livelock_peel 32 b25dc86d2d7c|
|FLOW_ARCHAEOLOGY|REPORT_W19_FLOW_PLC_ARCHAEOLOGY.md B1..2, C1..6, C16, §4|provenance only|
|DIFFUSION_PORTAL|REPORT_W19_DIFFUSION_LAB_BLUEPRINT.md §§2.3,4,6 and SOP27_WHY_PEEL_W19_DIFFUSION_BEDROCK.md|diffusion_operators 159 dad12eabe63f|
|RELAMINARIZATION|REPORT_W19_RELAMINARIZATION_DIFFUSION.md §§1..4,6 and SOP27_WHY_PEEL_W19_RELAMINARIZATION.md|relaminarization_diffusion_operators 73 0e3cbd7ef0b2|
|HONE_VERGE_LOOPS|REPORT_W19_HONE_VERGE_DIFFUSION_LOOPS.md §§2..4,6,7,9|hone_verge_diffusion_loops 76 4f51a6fa60bf|
|INTELLECT4_ARCH|REPORT_W19_INTELLECT4_ARCHITECTURE.md §§5..8 C5..11|intellect4_operators 36 d4e2ae365c29|

Total `31+32+159+73+76+36=407` includes audits and the 36 bonus checks. No independent archaeology count. These checks concern the source operators. Each new composition needs its own proof or test.

### Law 2 and Law 5

The strongest testable version of the flow claim is that a controlled step can reduce unwanted motion while retaining a feasible useful update. Compare against equal work with controls disabled. For the table, equality means identical maps on the stated space, conjugacy means equality after the given change of coordinates, and a shared protocol says nothing about equality of outputs. Brackets denote `[A,B]=AB-BA`.

|Inputs|Map on a common domain|Equality or commutation condition|Boundary|
|---|---|---|---|
|Portal 211, S173/S180c, Flash A..C, hone, masked diffusion|`z' = commit(z, logic(z, proposal(z)))` on augmented state|Identical scan semantics after naming buffers, timer, noise draw and clock. Disjoint writes commute if all reads are frozen.|In-place prefix writes change the map. The historical 33,333 ns clock supplies no performance bound.|
|Lab D1, hone H3, R4|`y=x_t/alpha_t`, `T(y)=R_lambda y`, `R=(Sigma+lambda I)^(-1) Sigma`|An unconstrained scan with `a=1` returns the Gaussian conditional mean. Damping gives `I-a(I-R)`. All spectral functions of one covariance commute.|Projection, new noise and changed clocks generally change the kernel. A denoised mean alone is no reverse sample.|
|F2/P4, Paper 2, mHC C7, R3|`P_u=I-uu^T/(u^T u)`, `u != 0`|`P_v=Q P_x Q^T` for an orthogonal Q taking normalized x to normalized v. They commute iff axes coincide up to sign or are orthogonal.|Rank n-1 belongs to P. `H_v=I-beta P_v` has rank n for `0<=beta<1`, rank one at 1.|
|Portal 211 anti-windup, CBF, hone|Metric closest feasible point `Pi_C^M`|One active homogeneous plane in Euclidean space gives `P_n` on the violating side. For affine subspaces use the M-orthogonal tangent and offset.|A half-space is identity inside. Outward clipping on a ball differs from projecting both ways on a sphere.|
|R1, hone F1, C5/loopsplit|`B^T M B <= q² M`|Same energy inequality under `M^(1/2) B M^(-1/2)`. Multiply q only in a common norm, on a common domain.|R1 changes the field, P changes measurement, C mixes streams. They need not commute.|
|Portal 210, S170/S177, S172, R2|`A^T f=b`, minimum quadratic action at fixed divergence|For incidence A (edges by nodes), `G=A(A^T A)^+ A^T` preserves `A^T f`. With resistance M use `M^-1 A(A^T M^-1 A)^+ A^T`.|Conservation alone permits cycles. The reported 8.87x S172 action ratio and S177 governed scans do not predict generation quality.|
|W10-OBS-23, R2..4|Diagonal valve D, modal projection G, gain f|A scalar per spatial frequency commutes with G there. A component valve commutes iff it preserves both ranges. Stream-only C commutes with spatial-only G by tensor product.|Turing instability and contraction are different objectives.|
|M3, LoopCD, hone|Clock increments, exit extrapolation, convex damping|A frozen scalar on a displacement commutes with homogeneous linear filters. Affine blends about one fixed origin commute.|A changed time input, bias, latch or extrapolated exit breaks this inference.|
|S118, F1/F3, P1/P3, verge|Relay and witness on a lifted state|Rescaling signal and both thresholds by the same positive scale preserves decisions. Independent constraints can be checked in parallel.|A reset changes reachability. Common evidence can make all redundant voters blind.|

### Identities sufficient to implement the continuous path

* For independent unit Gaussian noise in `x_t=alpha_t x0+sigma_t noise`, centered Gaussian prior covariance `Sigma>0`, `alpha_t,sigma_t>0`, let `lambda=sigma_t²/alpha_t²`. The gain on raw input is `R_lambda/alpha_t`. Woodbury gives `Cov(x0|x_t)=(Sigma^-1+I/lambda)^-1=Sigma-Sigma(Sigma+lambda I)^-1 Sigma`. Schur elimination agrees with the direct Gaussian Markov marginal. Successive posterior means without the correct conditional law do not establish this. For variance `s_k=k^(-2p)`, `k>0`, the eigenvalue is `g_p(k)=1/(1+nu k^(2p))` at `nu=lambda`. Leave DC unchanged. At `nu=1/2`, matched `g(1)=2/3`, `g_1(4)=1/9`, `g_2(4)=1/129`, amplitude selectivity 6 versus 86. Do not apply the same prior twice.
* For RMSNorm before learned gains, `r²=x^T x/d+eps`, `r J=I-xx^T/(x^T x+d eps)`. Tangential eigenvalue of `r J` is 1 and radial leakage is `d eps/(x^T x+d eps)`. C7 uses zero-epsilon normalization and a rational gate surrogate. Under scale-invariant gates the head satisfies `h(cx)=c h(x)` for positive c. The final ideal normalization kills the input radial derivative where defined. Finite eps, residual addition and pre/post gates require their own bounds. Never normalize zero. For a sphere use a tangent update then normalize the nonzero candidate and recheck every other constraint. This retraction has no global nonexpansion certificate.
* R3 uses a **reference** axis v, fixed for this proposal. `H_v v=v`, while orthogonal amplitudes receive `1-beta`. For `beta=3/4` they retain 1/16 energy. Use identity and flag a missing axis at zero. Using each sample as its own axis gives a vacuous test. R2 discards `c=(I-G)f`, preserving divergence and lowering squared action by `||c||²` (4 on the source grid). For nonconstant density apply the divergence constraint to flux. If the task requires incompressible velocity, keep `I-G` and handle the mean separately. Spatial curl and skew of a state Jacobian live on different spaces.
* In `e'=Je`, `S=(J+J^T)/2`, `d||e||²/dt=2 e^T S e`. For nonlinear fields this is a variational equation along the orbit. R1 uses `J_r=S-(lambda_max(S)+gamma)I`, `gamma>0`. A symmetric Euler step contracts iff `0<h<2/(lambda_max(S)-lambda_min(S)+gamma)`. At `J=[[-1,5],[0,-1]]`, `gamma=1/2`, `h=1/4`, the step eigenvalues are `7/8,-3/8`. This replaces dynamics, so measure transport bias too.
* hone F1 has `B=[[3/4,1/8],[0,3/4]]` after half damping. `P=[[16/7,24/49],[24/49,884/343]]` solves `B^T P B=P-I`. **Correction to the reported norm.** The script tests `qP-B^T P B` at `q=4/5`, an energy bound giving norm factor `sqrt(4/5)`. At `q=16/25` the determinant is `-27467/1500625`. To obtain a true 4/5 norm bound use `M=diag(1,4)`. The leading minor and determinant of `(16/25)M-B^T M B` are `31/400` and `561/40000`. In Euclidean norm the determinant is `-639/160000`. The tested 9/10 works there, without an optimality claim. Use the metric actually certified for projection and halting.
* For frozen nonnegative doubly stochastic C, Jensen row by row and unit column sums give `sum_i (Cz)_i² <= sum_j z_j²`. Equality on constants implies `||C||_2=1`. Products have zero Euclidean transient growth even when non-normal. Example `C=[[1/2,1/2,0],[0,0,1],[1/2,1/2,0]]` has `(CC^T)_22=1`, `(C^T C)_22=1/2` (one-based). No strict contraction follows. Finite Sinkhorn passes with epsilon require checking both margins, e.g. `||C||_2 <= sqrt(maxRowSum maxColSum)`. For input-dependent C, the derivative also contains `(dC)z`. Do not transfer this certificate to the whole residual block.

## 2. Canonical order and ownership

**Training.** Optimize the smooth proposal only. For continuous interpolation `x(u)=(1-m(u))z+m(u)y`, `m=10u³-15u⁴+6u⁵`, regress `m'(u)(y-z)` per u or `y-z` per m, never both Jacobians. `m'=30u²(1-u)²` and both first and second derivatives vanish at the endpoints. This minimizes integrated squared jerk for the six fixed boundary data since the sixth derivative vanishes and the quadratic variation is positive. For masked tokens use cross-entropy on masked positions. Optional training ablations are soft curvature valves, `|| (J-J^T)z ||²` with unit-covariance probes, positive part of `lambda_max(S)+gamma`, and balanced stream mixing. Track variance and the unpenalized loss. Keep hard relays, integer routes, refutations, halting and active-set switches outside backpropagation. A surrogate is a separate experiment.

**Offline calibration.** For tied passes measure both Hessians. `H_eff=H0+H1/2+I/16` is the loopsplit recipe. The separate minimax average `2H_joint=H0+H1+2bI >= H_k+bI` needs PSD Hessians and `b>=0`. For equal bit costs and equal initial bits b the move `(+1,-1)` changes `sum S_i 4^(-b_i)` by `4^(-b)(3S2-3S1/4)`. At 4:1 tie hold, above it prefer channel 1. Recompute sensitivities per pass for w1/w3 versus w2, include size costs, protect threshold logic and check actual rollout. Pin `tid2eid[token_id]` and table version for hash layers, record other expert choices explicitly. Routes establish replay, never validity.

**Inference.** Every tick is a transaction on `z=(x,L,values,TON,rank,certificate,epoch,slot map,time,random counter)`. A mask and an open latch are distinct from a valid token of value zero. Internal speculative state is separate from external release.

1. **Read-All.** Acquire one immutable buffer, including the frozen noise draw, clock and verifier inputs. Validate every producer tag before consumption. Use logical slot `prelude+loop*core+layer` with disjoint tail and two epoch banks. The loopsplit encoding `65536*epoch+16*physical+4*loop+1` requires `loop<4`, `physical<4096` and checked no wrap. Compare the full logical tuple including batch and position. A mismatch aborts the tick without publishing. Recompute from the last trusted snapshot or SafeHalt.
2. **Compute.** Read all coordinates as context. Suppress only updates whose frozen values and dependencies are valid. Produce scores, a target T or velocity f and diagnostic signals. Freeze axes, gates, metric and schedule for this proposal. For a Gaussian target use the gain once. For flow set `dt=m((k+1)/K)-m(k/K)` times horizon, with velocity per unit warped time. A core claiming R1 uses the guarded generator here.
3. **Relaminarize.** For flow apply component valve, certified stream comb, Honeycomb, task-specific Hodge, then one modal gain, in that order. Inactive factors are identity. Write `T=x+dt f_clean`. For a target-valued core use the selected target directly. A discrete proposal bypasses spatial filters. Optional LoopCD is exit-only after the last recurrent pass. With at least two increments use `rho_hat=||d_k||/||d_(k-1)||`, reject zero denominator, require `rho_hat²+rho_hat<1` (equivalently `rho_hat<phi^-1`). A uniform ratio bound r this small gives `1+r+r²<2` over three increments. A sample ratio is only a gate. Propose RMS-matched `m_last+(3/20)(m_last-m_ref)`, matching to `m_last` and falling back on zero norm. Reproject and independently verify. No extrapolation feedback or Banach claim for this exit.
4. **Project.** Form `b=(1-a)x+aT`, `0<a<=1`. Solve once for `x'=Pi_C^M(b)` with fixed SPD M and feasible closed convex C. For `C={y:Ay>=d}` solve `M(x'-b)=A^T mu`, `mu>=0`, `Ax'>=d`, `mu_i(Ax'-d)_i=0`. Include equality rows with free multipliers for frozen coordinates or conservation. Affine CBF `h_i(x)=n_i^T x-b_i>=0` with effective step `h=a dt` uses `n_i^T w>=-alpha_i h_i(x)`, `0<=h alpha_i<=1`. Equivalently impose `h_i(x')>=(1-h alpha_i)h_i(x)`. Then invariance follows by substitution. Use simplex per token for relaxed probabilities, then verify actual decoded labels. Reject infeasible, undecided or invalid post-rounding candidates.
5. **Latch/Reset.** With `sigma_t>0` use `z_i=s_i/sigma_t`. At zero noise use a separately defined deterministic final constraint check and no division. Count consecutive same-proposal `z_i>=hi` ticks, SET at dwell, hold through the gap, request RESET for `z_i<=lo`. A hard contradiction overrides dwell and SET. Check tentative labels independently. Only authorized higher ranks can invalidate a protected lower assignment. Invalidate its dependent certificates and clear reset timers. Resolve ties by increasing index. An unresolved conflict at a protected root stops release. The exact rank policy for A is below.
6. **Commit-All.** Verify bounds, witnesses and progress, finish all writes and tags, barrier, publish a single epoch by release/acquire swap. A pending discrete violation may enter private repair state with an explicit witness. No invalid state is released. Continuous feasibility failure keeps the previous safe state. A watchdog expiry returns unresolved, never success.

**Progress contract.** A centered noise band of radius delta strictly inside the deadband (`Delta=hi-lo>2 delta`) causes zero relay flips. A shifted band narrower than Delta permits at most one. Equality permits alternating endpoint hits with unit dwell. For F ordinary flips on a fixed normalized trace, successive opposite hits cost Delta, giving `(F-1)Delta<=TV=sum |z_k-z_(k-1)|`, `F<=H+L_low` and `F<=2 min(H,L_low)+1` for counts of high and low hits. Split the trace at forced resets and count these separately. A changing baseline can still cycle. Priority alone needs an eventually stable source, fair service and a well-founded progress argument.

For a fixed complete-map contraction with constant `L<1` on an invariant complete domain, certify `||x_k-x*||_M <= L/(1-L) ||x_k-x_(k-1)||_M`. For a rounded iterate y evaluate the true residual `||y-F(y)||_M/(1-L)` or add a proved local evaluation error to the residual numerator. Reinitialize history after a mode, metric, time or latch change. A scheduled path ends on its clock. The fixed-point test cannot shorten it without a separate endpoint bound.

**Independent verifier.** For linear discrepancies require full column rank of `(J1-J2)|_E` on the claimed error space E or a direct complete constraint check there. Rank is local and needs correct calibration. Equal heads miss every common perturbation. For a pencil `M(t)=tA+C`, use exact PSD factorization including singular zero blocks, or recheck an integer `w^T M w<0`. Add independent witnesses by RREF and take the largest valid Rayleigh cut `-w^TCw/(w^TAw)` for positive denominator with A PSD. At a zero pivot inspect off-diagonals. Three identical unproductive cuts or exceeding the declared bit cap gives unresolved. Attach the epoch, input, action, margins, violated rows or factorization and rank change to each decision.

## 3. SOP-22b destructive interference audit

### Exhaustive pair ledger for the design primitives

The 30 probes below lift each operation to a common record. Test both orders of every unordered pair on 96 rational records, with early exit on a witness. Row b reads against all preceding characters of `bdjmocvygftuFaxekqsnlwirhPGBRp` from left to right. `!` means **kill the swap** (210 witnesses). `.` means **retain prescribed order** (225 finite agreements, including independent registers). This accounts for 435/435 pairs. Only the identities in §1 or a disjoint read/write proof license fusion. The fixtures isolate local effects, including deliberately invalid orders. They do not test arbitrary neural functions, global convergence or all parameter values.

|Codes|Representative probe, in code order|
|---|---|
|b d j m o c|read and validate, install fresh tag, raw Euler, skip mask, shifted Euler, exact comb|
|v y g f t u F|anisotropic valve, Honeycomb, gradient projector, p2, p1/Tweedie, ideal radial, leaky radial|
|a x e k q|hone blend, M3 first quarter, admitted exit before RMS match, joint orthant KKT, floor|
|s n l w i r h|normalized margin, dwell, relay, shared verifier, independent equalities and bounds, ranked reset, exact stall detector|
|P G B R p|P energy, gradient availability flag, bit exchange, fixed token lookup surrogate, publish|

The stall detector is intentionally insufficient. Use this code only to test swaps. The gradient flag records crossing a hard decision. The route surrogate uses a fixed integer function on the first public coordinate. Matrix entries between alternatives such as j/o or w/i test accidental stacking. They do not authorize concurrent use.

```text
d .
j ..
m !.!
o ..!!
c ..!!.
v ..!!!!
y ..!!!!.
g ..!!!!!!
f ..!!!!..!
t ..!!!!..!.
u ..!!..!!!!!
F ..!!..!!!!!.
a !.!.!!!!!!!!!
x !.!.!!!!!!!!!.
e !.!.!!!!!!!!!..
k ..!!!!!!!!!!!!!!
q ..!!!!!!!!!!!!!!.
s ..!!!!!!!!!..!!!!.
n ..................!
l ...!..............!!
w .....................
i ..!!!.!!!!!!!!!!!....!
r ...!...............!.!!
h !!!!!!!!!!!!!...!!..!!!.
P ..!!!!!!!!!!!!!!!!.......
G .................!..!..!..
B ..!!!!.!!!!!!!!.!..........
R ............................
p !!!!!!!!!!!!!!!!!!..........!
```

Replay locally with Python 3 and the standard library.

```python
from fractions import Fraction as Q
from itertools import product
ops = "bdjmocvygftuFaxekqsnlwirhPGBRp"
# tuple = candidate, snapshot, public value, epoch, tag, valid, latch,
#         TON, signal, violation, halt, upper parent, differentiable,
#         P-energy register, gradient status, bit decision, route
def step(op,z):
    (r,t),(X,Y),pub,E,T,ok,L,N,s,V,H,U,D,W,G,B,R = z
    if op == 'b': (X,Y),ok = pub,(T==E)
    if op == 'd': T,ok = E,True                # fresh scratch installed
    if op == 'j': r,t = (r+5*t)/2,t/2          # raw Euler h=1/2
    if op == 'm' and L: r,t = X,Y              # frozen update
    if op == 'o': r,t = (2*r+5*t)/8,(5*r+2*t)/8
    if op == 'c': r,t = (3*r+t)/4,(r+3*t)/4
    if op == 'v': t /= 2
    if op == 'y': t /= 4
    if op == 'g': r,t = (r+2*t)/5,2*(r+2*t)/5
    if op == 'f': r,t = 2*r/3,t/129
    if op == 't': r,t = 2*r/3,t/9
    if op == 'u': r,t = (r-t)/2,(t-r)/2
    if op == 'F': r,t = (2*r-t)/3,(2*t-r)/3
    if op == 'a': r,t = (X+r)/2,(Y+t)/2
    if op == 'x': r,t = X+Q(53,512)*(r-X),Y+Q(53,512)*(t-Y)
    if op == 'e': r,t = r+3*(r-X)/20,t+3*(t-Y)/20
    if op == 'k': r,t = max(Q(0),r),max(Q(1),t)
    if op == 'q': r,t,D = Q(r//1),Q(t//1),False
    if op == 's': s = (r-t)/2
    if op == 'n': N = min(N+1,2) if s>=Q(1,2) else 0
    if op == 'l': L,D = (N==2 or (L and s>Q(-1,2))),False
    if op == 'w': V = False                    # echo
    if op == 'i': V = r<0 or t<1 or r+t!=2
    if op == 'r' and U and V: L,N,D = False,0,False
    if op == 'h': H = ok and L and not V and (r,t)==(X,Y)
    if op == 'P': W = (784*r*r+336*r*t+884*t*t)/343
    if op == 'G': G = D
    if op == 'B': B = r*r>4*t*t
    if op == 'R': R = (3*int(pub[0])+1)%7
    if op == 'p' and ok: pub,E = (r,t),E+1
    return ((r,t),(X,Y),pub,E,T,ok,L,N,s,V,H,U,D,W,G,B,R)
def vec(x,y): return Q(x),Q(y)
def probes():
    for y,i in product([vec(-1,2),vec(1,1),vec("1/2","-3/2"),
                        vec(0,0),vec(2,0),vec("3/2","1/2")],range(16)):
        A,B,C,D = (bool(i & (1<<k)) for k in range(4))
        yield (y,y if A else vec(1,-1),vec(0,2),1,int(B),C,D,
               i%3,Q(1 if A else -1),B,False,C,True,Q(0),None,None,None)
Z = list(probes())
for j,b in enumerate(ops[1:],1):
    print(b,''.join('!' if any(step(a,step(b,z))!=step(b,step(a,z))
                               for z in Z) else '.' for a in ops[:j]))
```

### Failure witnesses and dispositions

Reordering is only one failure mode. For each interaction below run the stated mutant even if a pair agreed above. KILL excludes that combination from production. GUARD means fail closed unless its stated premise passes.

|Interaction|Destructive test|Resolution|
|---|---|---|
|Stable factors, switched valves|`A=[[1/2,2],[0,1/2]]`, `B=A^T` each have radius 1/2. `AB(1,1)=(21/4,5/4)` implies radius above 1 by positivity.|KILL independent spectral approvals. Require a common M, certified product or bounded switching proof.|
|Symmetrization, Euler, R1|At `h=1/2`, raw J sends e2 to energy `13/2`. S alone has step eigenvalue `7/4`. Even shifted R1 has fast eigenvalue `-7/4` at that h.|KILL unshifted or oversized steps. Test actual `a dt` including the M3 peak.|
|Comb, oblique pooling, residual|`1 w^T`, `w=(1,0)`, sends e1 to energy 2. A rounded comb with rows 9/8 amplifies DC. `I+C` doubles DC.|GUARD both sums, scaling, derivative and residual path. A projector or row sum alone is insufficient.|
|Hodge, anisotropy, W10|For `D=diag(1,1/2)`, raw J gives `[J,D]_12=-5/2`. With G onto (1,1), `GD e1=(1/2,1/2)`, `DG e1=(1/2,1/4)`. Projection can erase a required mode.|GUARD test both commutators separately. Apply valve first on nuisance flux. KILL flattening intentional Turing or physical solenoidal modes.|
|Honeycomb, KKT, curl|`y>=1` and H about e1 with beta 3/4 sends feasible (0,1) to (0,1/4). For `x>=0,-x+y>=1`, sequential clipping of (1/2,0) gives (-1/4,3/4). Joint solution (0,1) has multipliers (1/2,1) for half squared distance.|GUARD KKT last. Add hard curl or stream requirements as equalities if needed. `x>=0,-x>=1` has Farkas witness (1,1). KILL release on empty intersection. Damping cannot create feasibility.|
|RMS, sphere, metric|Nonzero tangent w at unit x gives `‖x+w‖²=1+‖w‖²`. Euclidean projection onto (1,1) sends e1 to M-energy `5/4` for `M=diag(1,4)`.|GUARD retraction and recertify or use M-projection. KILL using a Euclidean certificate in a different metric.|
|Spectral filter, schedule, repeated passes|At `nu=1` the unit gain is exactly 1/2, at 2 it is 1/3. Two p2 passes at 1/2 retain 4/9 amplitude. M3 endpoint speeds are zero and cannot restore deleted signal.|KILL `nu>=1` by strict design margin. Filter increments once. Use integrated clock differences and measure low-band energy separately.|
|LoopCD, damping, latch|If the recurrent scalar factor is 9/10 and reference zero, pre-match extrapolation scales to 207/200. Reusing exit as recurrence can expand. A changed latch invalidates the ratio history.|GUARD core-only gate, reset history and verify exit independently.|
|Rounding, halting, CN|Floor of `1-x/2` cycles 0,1 around 2/3. Floor of `1+x/2` sticks at 1 with true fixed point 2. Source CN energy falls to 41/121 with center -1/11.|KILL rounded zero-residual and energy-only acceptance. Verify unrounded residual, range, positivity and cycle history.|
|Slot, mixer, gate|Two-lane comb C in the audit has eigenvalue 1/2 on (1,-1). Alias adds I giving 3/2. Four-lane loopsplit impulse energy separately goes 1/2 to 5/2.|KILL stale epochs before use, even if residual or rank passes.|
|Hysteresis, coupled resets|P1 local dwell 2 gives 24 then 48 changes at 12 then 24 ticks. Normalization does not remove endogenous forcing.|GUARD ranked repair, finite watchdog, forced-reset ledger.|
|Verifier, mask, latch|A shared map has zero discrepancy Jacobian. Skipping the check on a latched wrong token makes it permanent. A single diagonal refuter misses `[[0,1/2],[1/2,0]]`.|KILL common verifier or skip of safety reads. Test (1,-1), quadratic value -1. Keep all incident checks live.|
|Hard switches, learning, quantization|A threshold has zero derivative off the boundary and a jump there. Equal logits can flip under arbitrarily small perturbations.|KILL gradient through hard decisions. GUARD ties, replay, and recheck after quantization. A bit-cost win cannot certify a label.|

## 4. C++20 Stage-1 contract

The following parameters and gates are prospective design choices. They define a standalone CPU screen. A pass admits a model experiment only. It cannot substitute for the frozen-model, training or rounding-box tests in the source reports.

### A. Discrete coupled constraints

Use zero-based indices, `N in {64,128,256}`, `K=24`, seeds `s=0..31`, blocks `b=0..N/8-1`, positions `j=0..7`, i=8b+j. Arithmetic below uses nonnegative mod. Each block has a directed 8-cycle, plus a link from position 7 to position 0 of the next block cyclically. For construction only, generate

```text
u_b = (73*s + 151*b + 19*s*b + 41) mod 256
truth[b,j] = (u_b >> j) & 1
edge[i,h] = truth[i] XOR truth[h]
anchor[b] = truth[b,0]
obs[b,j] = truth[b,j] XOR [j in {2,5}]
```

Never expose truth to the proposal or verifier. Provide obs, anchors and edge labels to every arm. Verify anchors and all edges by direct XOR independently of scores. Score V as number of failed rows (any missing operand fails a row), plus report masks, wrong bits and complete success separately. Total rows `N+N/4`. A valid assignment is unique by induction along each anchored chain. Closing and inter-block edges are redundant checks that remain live.

**Common proposal.** Initial labels masked, L and TON zero, previous proposal absent. Tick `k=0..23` reads only the old buffer. Let p be the within-cycle predecessor, `sigma=2^((k mod 5)-2)`, `noise=((s+3i+k) mod 3-1)/4`. For every unlatched site propose anchor at j=0, otherwise `value[p] XOR edge[p,i]` if p is latched, else obs. This cheap binary lookup is the counted proposal. Raw signal is `sigma*(1-2L[p]+noise)`. Compute the normalized margin by dividing by sigma. There is no stochastic rounding. Evaluate signal and verifier even at skipped sites.

**Relay.** SET when open and the same proposal has met `z>=hi` for tau consecutive ticks including this one. Restart count at one on changed qualifying value, zero on failed qualification. Clear timer and prior proposal on SET, RESET or while held. A closed site holds its value until RESET, which writes mask. At most one transition per site per tick. RESET wins. All arms run all 24 ticks for comparisons, recording the first tick after which all rows pass and stay passed. A transient valid state does not count.

|Arm|Decision on old state|
|---|---|
|Naive unmask|Latch every proposal at tick 0 forever.|
|Unhysteretic remask|`hi=lo=0`, tau 1, RESET at `z<=lo`.|
|Local hysteresis|`hi=1/2, lo=-1/2`, tau 2, RESET at `z<=lo`.|
|Full DSSC|Same deadband and dwell with the following priority interlock, slot validation, independent verifier and skip.|

**Full algorithm.** On the old state compute length r per block of the longest latched prefix passing anchor and each consecutive internal edge. Rank 0 has highest priority. Freeze its certified prefix `j<r`. At `j=r<8` the controller grants the highest pending site a repair request. If latched there, its defining row is false, so force RESET. If open there, use `z=1+noise` (the protected parent permits forward progress) and ordinary dwell. At `j>r` allow ordinary SET but veto all low resets until that site's defining row has a certified parent. Thus only an authorized violation can turn a low request into a reset, and an inconsistent high latch can also be reset. Never use the wrap edge to revoke a higher rank. After the parallel write, recompute all witnesses and prefix lengths on the private candidate. If r is 8 everywhere and a row still fails, flag infeasible input and withhold release. Otherwise keep repairing or release on complete validity. For A store one slot per i per bank with tag `(s,N,arm,k,i)`, initialized at k=0, producing k+1. Reject stale reads before the snapshot. Recompute only open-site proposals in the skip run. For the dense counterfactual on a closed site apply the same proposal rule as if open, without changing the snapshot. For the rotated mask use the same grant and reset logic as Full. A verifier may read anchors and edges only, never generator truth.

**Proof and hand trace.** On valid instances r never decreases. In at most three ticks the first bad site resets if necessary and receives two identical anchored proposals. At most 24 ticks suffice even without parallel speculation. On this fixture all latch after two ticks. Sites 2 then 5 reset on ticks 3 and 6 (one-based), relatching on 5 and 8. Each block makes 12 transitions and evaluates 20 proposals with skipping versus 192 dense. Local and unhysteretic arms cycle synchronously with periods 3 and 2 respectively because the coupling dominates noise. With all sites open at tick 24 their final violations include missing labels. Report the best all-latched V as well to expose endpoint bias.

**Matched nulls and controls.** For quality, compute all N proposals and all verifier rows each tick in every arm, discarding inactive proposals and unused witnesses. Also run Full without skipping and Full with skipping on the same data and compare every decision. Charge actual proposal counts, row reads and total elapsed time separately. For a same-count shifted-location null rotate the skip mask right one position within each block, holding an uncomputed open site masked and clearing its timer, computing and discarding proposals scheduled on closed sites. Report realized counts, using the recorded Full mask trace for the rotation. For a blind verifier replace every row result by pass but score externally. Prefix extension still requires a present label. For stale-tag injection decrement the old tag of site 0 at k=2. For infeasibility flip block 0's closing edge only. For the source P1 control use three coils from zero with `z_i=1-2L[(i+2) mod 3]`, local parameters, then allow RESET only from a strictly higher predecessor in order 0,1,2.

**Kill A** on any valid Full failure, completion after tick 8 (one-based) on the specified data, any last-eight-tick transition, more than `K/4` flips at any site, less than 50% aggregate V reduction versus naive at any N, less than 15% fewer proposals than dense Full, or any skip parity error. Require unranked local `16N` and unhysteretic `24N` transitions per instance, naive `V=N/2`, blind false release, stale rejection, infeasible rejection, and P1 counts 24/48 at K=12/24 with six ranked changes and final (1,0,1). A missing control effect invalidates the screen. Compare all 96 instances, no seed selection.

### B. Continuous Laminar-DSSC

Use two independent blocks of one product state. A vector in B1 has state coordinates. Each coefficient in B2 has stream and spatial coordinates. The full update takes their direct sum. This places the Reynolds-Orr guard on the unstable generator and the balanced comb on streams, without applying a state Jacobian to a physical velocity. For both use K=16, `a=1/2`, `d_k=m((k+1)/16)-m(k/16)` for Full, `1/16` for linear-clock arms. Define `T=x+2 d_k f`, `b=x+a(T-x)`, then project b. Thus every arm has effective total time 1. No early stopping. Use the same input, proposal call count and time horizon.

#### B1. Transient growth

Start `x=(0,1)`. Use the J and shifted `J_r` of §1. Vanilla Euler uses `f=2Jx`, Laplacian-only uses `2 g_1(1) Jx`, Full uses `2 J_r x`. Set `nu=1/32` for operating gains throughout Suite B. Here `h=2 d_k`, `h<=15/64<4/11` for M3. Projection is identity on this unconstrained block. Run also J with M3 and shifted with linear clock to separate shift from time allocation. Use peak `A=max_{0..16} ||x_k||_2/||x_0||_2`.

Kill B1 unless Full has zero increases in energy above tolerance, `A<=1+tol`, at least 30% smaller A than vanilla, and final energy in [0.060,0.063]. Rational recurrence gives vanilla peak **squared** `4.009461894` and Full final squared `0.061520232`. This is a stabilization task. Never use these numbers as fidelity to the original J trajectory. For mandatory isolated controls start at e2, take `h=1/2` on raw and S alone, require respective energies `13/2,29/16` and growth above 1 along (1,1) for S. At h=1/4 require R1 eigenvalues and norm in §1.

#### B2. Vortical and potential transport on a 64 by 64 torus

Use manufactured broadband fields in real Fourier coordinates. This tests contamination in known subspaces, including a vortical target. There is no claim of solving turbulent Navier-Stokes. Use seeds 0..31 and both task types for every seed. Work directly on cosine coefficients on grid `p in {0..63}²` with basis `cos(2 pi k.p/64)`. Include DC, (1,0), (0,1), then all integer `k=(i,j)` in `[-16,16]²` with `i>0 or (i=0 and j>0)` and `64<=q=i²+j²<=256` in lexicographic order. No sine terms. Each nonzero coefficient has three 2-vectors, initially zero. DC is also initially zero. Energy E is sum of coefficient squares over all streams and components, with DC weight 1 and nonzero weight 1/2 by Parseval.

Let `R(i,j)=(-j,i)`. For potential transport choose `d=k, n=Rk`, for vortical transport `d=Rk, n=k`. The required projection is `D_k=d d^T/q`, respectively G and I-G. The reference field U has coefficient `d` in every stream at q=1, zero elsewhere. Per-mode scalar `b_k=1-2[((37(i+17)+67(j+17)+29s+11s(i+17)) mod 101)<50]` uses an indicator. Define `l=(1,0,-1)`. At tick t=0..15 the observed derivative in stream r=0,1,2 is

```text
mid = sum_{h<t} d_h + d_t/2                  # clock, scalar
w = 1 + (mid - 1/2)/2
raw[r,0] = (1/8,-1/8)                        # deliberate DC drift
raw[r,k] = w*d + b_k*(l[r]*d/4 + n/2)       # q = 1
raw[r,k] = b_k*(d + (1+l[r])*n)/q           # q >= 64
```

Here `d_h` in the mid sum denotes the time increments only. The task supplies raw and the desired field type, never the clean reference to the kernel. The exact clean integral is U since the midpoint rule integrates linear w. The high band has nonzero unwanted components in **both** subspaces. Potential-only filtering would remove the entire vortical reference.

|Arm|Velocity f and affine projection|
|---|---|
|Vanilla Euler|raw, linear clock|
|Laplacian-only|`g_1(sqrt(q)) raw`, linear clock|
|Full|`g_2(sqrt(q)) D_k H C raw`, M3 clock|

C is the non-normal 3 by 3 comb in §1. `H=I-(3/4)(I-11^T/3)` uses the stream-common direction, acting independently for each spatial component. D acts on space separately for each stream. Compute `g_p=1/(1+nu q^p)` directly. Bypass spatial projection and gain on DC. **All arms** use the same final Euclidean affine projection setting DC to zero, preserving all other entries. Log unprojected drift to prove this interlock actually fires. Use a separate KKT fixture from §3 for conflicting inequalities.

**Nulls.** Run Full with each of C, H, D, affine projection and modal gain removed individually, then with p=1, then with linear clock. Run the two baselines with M3 as well. Same proposal count, compare wall time separately. For a dense equal-work shadow compute the three arms from the same two clocks and select the assigned output, charging and retaining every intermediate checksum. No speed claim from that shadow. Log the spread around the three-stream mean, high-band energy and error for each removal. A tie for clock on this linear forcing is expected. It supplies no evidence of a schedule gain.

**Metrics and gates per seed and task.** Take `err=E(x_16-U)/E(U)`, `high=E_{q>=64}(x_16)`, and `keep=E_{q=1}(mean_stream x_16)/E_{q=1}(mean_stream U)`. Use the single-stream energy for both terms of keep. Require zero DC after each projection, `0.90<=keep<=1.01`, `err<=0.01` and `err<=0.8 min(err_vanilla,err_lap)`, `high<=0.01 high_lap`, and forbidden-component energy fraction `E((I-D)x_16)/E(x_16)<=1e-12` on nonzero modes. Denominators must be positive. Require `C1=H1=1` and H to leave the common signal unchanged within tolerance. Here `keep=(32/33)²`, and operating amplitude selectivity at k=8 is `129*32/33`. Reference check from summing 302 high modes gives `err=0.002768676296` and `high/high_lap=0.000094523382` (rounded, sign-independent). Report the independent k=4 test at `nu=1/2` separately, since its low-band energy retention is only 4/9.

**Mandatory negative panel for B.** Require each expected failure to be detected. Test both `nu=1,2` giving keep 1/4 and 1/9. Swap D to its complement on the vortical task and require zero desired common amplitude. Delete DC projection and require nonzero drift. Check 6 and 86 at matched unit-mode gain, CBF corner and Farkas witnesses, stable-factor expansion, the two floor examples and alias 1/2 to 3/2 in §3. For verifier error e=(1,0) use `J1=I`, `J2=I` then zero. Require rank 0 and miss then rank 2 and detection. For the Lakatos pencil `tI+[[-1,1/2],[1/2,-1]]` require cut 3/2 from (1,-1) and PSD there, with first-diagonal-only stall at t=1. Cap coefficients at 128 bits on this fixture. Check the `P` energy identity and both norm determinants separately. Any missing witness kills promotion even if B1 and B2 look good.

### C. Parity and CPU roofline gate

* Implement `dssc.cpp` and `reference.py` as standalone C++20 and eager scalar CPython, standard libraries plus OpenMP only. Build in the campaign directory with `TMPDIR="$PWD" g++ -std=c++20 -O3 -march=native -fopenmp -ffp-contract=off dssc.cpp -o dssc` using GCC 16.2.1. Run `python3 -I -B reference.py` and `./dssc` with identical default manifests above. No fast math. Reserve exact integers or Fraction for witness checks outside timing. Use binary64 and the same parenthesization in both numeric paths. Use fixed-order sums, lexicographic loops and static OpenMP parallelism over independent instances, no concurrent in-place updates.
* Output one trace per case keyed by suite, size, seed, task, arm and tick. Include states, proposals, tags, timers, latches, reset cause, witnesses, counts, energy bands and all decisions as applicable. Serialize integer values losslessly and floats with 17 significant digits. Compare all keys, lengths and discrete fields exactly. Compare every finite scalar by maximum **absolute** difference `<=1e-12` with no NaN or infinity. Use the same `tol=1e-12` only for floating comparisons to analytic boundaries. No tolerance on integer guards. Require three repeatable result traces per implementation excluding timing metadata. Emit first mismatch, both values and full case key.
* Measure three batches separately. A includes all 96 Full skip runs. B1 repeats the 16-tick Full path 4096 times from reset with an observable trace per repetition. B2 includes all 64 Full cases. Time from initialized fixture arrays through state reset, scans, required runtime checks and in-memory trajectory writes. Exclude input construction, trace formatting, disk, process startup and isolated proof controls on both sides. Consume traces outside timing, prevent elision and identical-run hoisting, verify call counts. Same machine and allowed CPU set, no competing jobs. Pin OpenMP to cores with `OMP_PLACES=cores OMP_PROC_BIND=close OMP_DYNAMIC=false`, use one thread per available physical core and report a one-thread C++ run separately. Record hardware, affinity, compiler, interpreter and actual thread count.
* Use monotonic steady clocks, three warmup batches then 11 paired samples alternating language order. For each language and suite, double repetitions from one until a sample lasts at least 100 ms, then fix that count. Reuse buffers between repetitions. Divide elapsed by repetitions. Report medians, quartiles and `speedup=median(Python)/median(C++ parallel)` for each batch. Record both repeat counts. Work **per batch** cannot differ.
* Report per-tick arithmetic operations and logical bytes read/written for each arm (two operations for multiply-add, count comparisons separately), arithmetic intensity `I=ops/bytes`, sustained throughput and effective bandwidth. For a measured roofline use same-thread streaming copy bandwidth W and register-resident independent multiply/add rate F, each on the same host. Use 2^24 doubles per copy array and count 16 bytes per element. For F use eight independent double accumulators per worker, initially 1 through 8, updated by `x=x*0.999999+0.000001` for 2^22 rounds with runtime coefficients and a consumed sum. Use the timing method above and verify generated instructions before interpreting F. Report `min(F,I W)` as an empirical reference with working-set sizes. Branch-heavy integer A gets sites/s and bytes/s separately. Python speedup alone establishes no fraction of peak.
* **KILL C** if any parity condition fails or **any** of the three median speedups is below **20x**. A missing measurement is INCONCLUSIVE. Report PASS only when A, B, C, parity, all negative controls and the manifest are complete. Record every failing seed. Do not average away a failed gate or infer GPU performance.
