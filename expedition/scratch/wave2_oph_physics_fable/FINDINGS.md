# W2-2 OPH Physics Audit — FINDINGS (verified)

1. **Finite Jacobson stationarity (#1078): FAILS as exact finite witness.** Kernel exact:
   `int 4pi r^2 (l^2-r^2)/(2l) dr = 4pi l^4/15`, `Lambda*A/pi = 12`, `Lambda_{k+1}/Lambda_k = 1/4`
   (1A). On OPH carriers (FEDERATION_LEVEL{0,1,2}.npz, sha256-pinned; V=20/80/320): witness
   `d(S+K)[e_(0111)-e_(1111)] = ln 5 != 0` at fixed V; law `d(S+K)[e_i-e_j] = (C_i-C_j) ln 5`,
   stationary iff `d<C> = 0` (1D.4–1D.5); openness `K=(N-V)ln 3` cut-blind (1D.6,1D.10);
   microcanonical stationary exactly (Z=775200, 1D.8–1D.9); deficit `A^2=(6-n5)V`, `Lambda A=12 pi` (1D.16–1D.19).
2. **600-cell/H4 cancels B6 exactly.** Icosahedral (exact Q(sqrt5)): `C4=-a^2/20`, `B0=a^4/840`
   orbit-independent (any 4-/6-design), `B6=2a^4/7875` (port) vs `-a^4/12600` (seam), ratio -16/5
   (2A.6–2A.9). B6=0 exactly for port:seam 25:32, port:face 25:27 (McLaren), all-orbits 625:512:243
   (weighted 11-design) (2B). 600-cell: 120 icosians in Z[phi]^4, 11-design (Sidelnikov fails k=6),
   projected 3D stencil `B6=B8=B10=0` (2C). Cross-link: Foundation-0/continuum #35
   `FourDesignIsotropy.lean:221` + `V120Geometry.lean`.
3. **Z6 global form NOT forced by seam-net holonomy.** `H^2(A5;F2)=Z2`, `H^2(A5;F3)=0` (3B).
   Brauer commutator `kappa=(1,-1_2,1)` lies in NO `Gamma<=Z6`, so 2.A5 embeds in all four
   `G_Gamma=(SU3xSU2xU1)/Gamma, Gamma in {1,Z2,Z3,Z6}` (3C.3–3C.4); even-degree constraint gives
   2Z (Z6~Z3) vs 6Z (Z2~1) (3C.8–3C.10). Seam nets L0–L2: pi_1=1 closed, =1 one puncture, =Z two
   antipodal; `H^1={0}/{0}/Z6`; flat 2.A5 cocycles are coboundaries (3D). OPH concedes:
   `Z6Descent.lean:79`, artifact `"passed": false`. Z6 uniqueness needs matter axioms, not monodromy.
4. **Foundation-0 braid + Lean PR readiness.** Exact operators: 4-design isotropy <-> continuum #35;
   600-cell/H4 <-> #35 V120Geometry/sidelnikov.lean; Jacobson chain <-> gravity CLAIMS.md;
   Kähler-Schur-Plucker <-> continuum kahler-schur-ptkrein/#81; Kerr units <-> fractals #68/#70.
   "compact simple dim<=12 = su(2),su(3),so(5)" (OPH `A5OPH.lean:936`, Knapp, NOT in Mathlib v4.29.1
   per ml_*.lean): full classification not PR-sized; PR-feasible only as dimension-exclusion
   arithmetic (11=3+8, 12=3+3+3+3) — complement to A5OPH.lean.
5. **Why-Peel (bedrock):** stationarity failure <- cut count varies at fixed V <- `K` depends only on
   `|R|` and `A^2=(6-n5)V`: a discrete isoperimetric profile with 12 topological pi/3 defects; `w=-1`
   is a continuum (flat-almost-everywhere, fraction 3*4^-k) limit statement, not a finite-screen theorem.

**Script receipt:** `verify_oph_physics.py` 106/106 PASS, RC=0; 3x R4 parity (`-I -B`, `-I -O -B`,
`-I -B -W error`) identical SHA-256 `5d82dac0f1ed8758e1961de8347418b709b5c386bfeb897771413a8f63e6eda5`;
zero `__pycache__`; log `verify_oph_physics.out` (154 lines); notes `HARVESTED_NOTES.md`.
**PR candidates (none opened):** upstream OPH: #1078 witness + `d<C>=0`; SimpleDims complement to A5OPH.lean:936;
kappa-obstruction vs Z6Descent. Foundation-0: continuum #35 cross-cert vs OPH 2A.9/2C; fractals #68/#70; gravity #40.
