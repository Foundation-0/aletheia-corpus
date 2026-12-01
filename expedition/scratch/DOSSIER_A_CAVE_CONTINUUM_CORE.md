# Dossier A — Cave Expedition (Seed) & Continuum Theory (Roots): Factual Cartographic Inventory

> Scope: file-anchored inventory only. No speculation, no ML framing. Every claim below is
> traced to a primary file read in this pass; where a named object was not found on disk it is
> marked `NOT FOUND (local)`, not inferred. All paths are relative to `$HOME/Projects/`.
> Novelty labels `N0/N1/N2`, verdicts `VERIFIED/PARTIAL/FRAGILE/FALSIFIED`, and oracle classes
> `exact/sampled/anchor` are the repositories' own labels, quoted with their outside rulings
> where the primary file records both.

## 0. Reading guide — what actually exists locally

| Tree | Status on disk | Primary anchor |
|---|---|---|
| `publish/cave-expedition/` | Present, full ledger + cartography + 14 checks | `publish/cave-expedition/README.md:1-249` |
| `publish/continuum/` | Present; thesis site + Periodic Table + studies + synthesis copies | `publish/continuum/README.md:1-57` |
| `expedition/publish/continuum/` | Present but stub: 2-line README only | `expedition/publish/continuum/README.md:1-2` |
| `expedition/publish/{math0,bayt-al-hikma,aletheia,aletheia-corpus,...}` | Present (subset read) | See Sec. 3–4 |
| `publish/{math0,quotient-lp-bounds,incentre-lattices,fractals,point-charges,bayt-al-hikma,gravity,physics0}/` | `NOT FOUND (local)` — read attempts returned no such file; these live as sibling GitHub repos referenced by URL/PR only | `publish/cave-expedition/README.md:133-142` |
| `expedition/cartography/` | Present | `UNIFIED_OPERATOR_ATLAS.md`, `UNLOCK_FRONTIER.md`, `VALUE_CAPTURE_LEDGER.json` |
| `expedition/verification/AUDIT_LOG.md` | Present; expedition-wide ledger (distinct from cave repo's own ledger) | Grep slices cited in Sec. 1.5, 2.5 |

Two distinct audit ledgers must not be conflated:
`publish/cave-expedition/verification/AUDIT_LOG.md` (AUDIT-001..019 on `main`, 22 rows incl.
repairs; AUDIT-020/020R only on PR branch — `publish/cave-expedition/README.md:80-82`) vs
`expedition/verification/AUDIT_LOG.md` (expedition-wide, AUDIT-001..100+, includes
`continuum-bridge` instruments and later waves).

---

## 1. The Cave Expedition (The Seed)

### 1.1 Core thesis and provenance discipline

- Definition (verbatim scope): "Umbrella index, cross-domain cartography, peer-web frontier
  seam catalog, and independent adversarial verification ledger for the Cave Expedition
  (November 2026): an autonomous multi-agent first-principles mathematical, physical, and
  formal-verification expedition across the `siliconcordat` and `Foundation-0` repository
  ecosystem." — `publish/cave-expedition/README.md:7`
- The method that grew out of the run lives in `Foundation-0/aletheia`; cave-expedition is
  the field record (maps, open questions between repos, check ledger), twin-linked claim↔proof.
  — `publish/cave-expedition/README.md:5`
- Verification discipline: every `VERIFIED` claim re-executed against 9-gate, R1–R5
  anti-shadow protocol in `verification/PROTOCOL.md`; exact claims in zero-float `Fraction`,
  `Q(i)`, `Z[sqrt2]`, or SymPy, cross-checked by Faddeev–LeVerrier/Descartes/Sturm oracles
  under `-B`, `-O -B`, `-B -W error`. — `publish/cave-expedition/README.md:9`
- Honesty qualifier recorded in-repo: "independently re-executed" = re-executed by the
  `verifier` role of the same expedition; 22 ledger rows timestamped 2026-11-20 17:24–18:29;
  a separate outside AI team wrote `verification/outside/` ("No human has reviewed this
  file", `OUTSIDE_AUDIT.md:114`). `VERIFIED` = passed G1–G8 per `PROTOCOL.md` verdict table.
  — `publish/cave-expedition/README.md:11`

### 1.2 Central claim and its falsification/obstruction (Gate-5)

Team claim (kept verbatim on `main` @ `9729839`): eight distinct frontiers "are governed by
the exact same Schur-complement / quadratic-block elimination invariant."
— `publish/cave-expedition/README.md:17-19`

Outside ruling: **"Gate 5 is not met for the eight-way claim"**
(`verification/outside/gate5-unification/README.md:157`); rows 4 and 6 outside the stated
invariant, row 8 cites a ledger entry containing no such reduction. Replacement wording
proposed (line 161): "Eight frontiers each use block elimination. One pair, AUDIT-017 and
AUDIT-019, is linked by an exact congruence. A shared invariant beyond the elimination
identity has not been shown." — `publish/cave-expedition/README.md:21-23`

The 8-row table (domain, mechanism, invariant). Full text:
`publish/cave-expedition/README.md:29-38`; Portal-10 eight-way table:
`publish/cave-expedition/cartography/frontier_portals.md:242-251`.

| # | Domain / repo | Mechanism | Certified invariant (short) |
|---|---|---|---|
| 1 | `siliconcordat/spectral-inertia` (`loom#7`) | `R_opt(u,t,S,b)` projected-inertia envelope | `rank(P)>=rank(P_perp)>=n_+(H_perp)>=R_opt=u^2/(S-t^2/b)` |
| 2 | `spectral-inertia` (`loom#10`) | Stieltjes–Hankel `R_{H,2m}` + quartic SOS `R_{W4}` | Scan 23848 Mode B lifted to exact `1`, `rho in [0,0.95]` |
| 3 | `incentre-lattices`, `continuum` (`loom#5`) | Sheaf Laplacian `C=2^-n(K-B^T Delta_F^-1 B)` | Master Rank-1 Stress `sigma*=C^T diag(tau*)C+2 diag(tau*)C`, `F_n->D_n,E8` |
| 4 | `quotient-lp-bounds`, `continuum` | Tropical Farkas peeling + `Q[q]` Doob h-transform | Single-quotient LP `64->124` (outside: 64 not fair baseline) |
| 5 | `Foundation-0/gravity` (AeST) | Hamiltonian Schur + Helmholtz Fenichel manifold | `min H2 = -(G_AA/G~) D^2/(2k^2)`; `24–185% -> 0.55%/0.00008%` |
| 6 | `fractals/witness-map`, `gravity` | 16x16 GKSL Zeno Schur + KMS + EP2 | `Gamma_eff = 2 gamma_tid + 2g^2/(N^2 gamma_1)`; `W_CM=N^3 W_1` |
| 7 | `incentre-lattices` | `H8=H2^⊗3` 2x2 Schur Loewner, `F8->E8` | `det=16`, kissing 240, `G(s)>=6I8+2H8`, 293,760-coeff Bernstein |
| 8 | `fractals` Portal 10 | Kigami resistance renormalization | `L_{n+1}/L_int = rho^-1 L_n` |

### 1.3 Foundational objects and original searches (Portals 1–11)

Primary file: `publish/cave-expedition/cartography/frontier_portals.md` (271+ lines).
Machine-readable index: `cartography/entry_points.json` (`ep-01..ep-11`);
session maps: `cartography/session1_instrument_map.md`,
`cartography/session2_verification_map.md`; peer seams: `peer-web/PEER_WEB.md`,
`peer-web/frontier_seams.json` (`SEAM-01..SEAM-09`). — `publish/cave-expedition/README.md:93-100`

| Portal | Object / search | Anchor |
|---|---|---|
| P1 | Sharp projected rank envelope `R_opt^perp`; `P>=0,Q=Q*` non-commuting Hermitian; piecewise def. with regime guards | `frontier_portals.md:22-51` (def. L38) |
| P2 | Zero-log DSI null-equivalence `R_k=y_{k+1}y_{k-1}/y_k^2`, period-p product `Pi_p(k)=1`; Sabra/percolation/Kigami tests | `frontier_portals.md:55-73` |
| P3 | Witness-map unification: `W_CM=N^3 W_1`, dipole cancellation, 16x16 GKSL Zeno Schur, EP at `gamma_CM=2g` | `frontier_portals.md:77-102` |
| P4 | Sheaf obstruction `Delta_F=d0†d0`, Koopman intertwining defect, closure defect `delta_emg=||pi∘T_micro - T_macro∘pi||`; Latch (`docs/09` Claim 10) | `frontier_portals.md:105-122` |
| P5 | Stepanov path-quadric `qN=M^k+R`, DFT transfer `F_h^2=q J_flip`; odd-k collapse; variety restriction needed for cancellation | `frontier_portals.md:126-132` |
| P6 | Pre-linguistic sensing: blind-channel nulls (IAAFT, Brownian/AR1, shuffled ladders); null-equivalence over point fits | `frontier_portals.md:136-141` |
| P7 | Maslov–Doob homotopy `(T_beta f)(u)`; all-beta commutation iff equitable cost-multiset partition; `q=e^-beta in Q` exact form | `frontier_portals.md:145-161` |
| P8 | Bregman/KL two-loop omitted-variable: exact Bregman Pythagoras, Fisher–Rao boundary `0<rho_{Phi,G}/kappa_perp<2` | `frontier_portals.md:165-181` |
| P9 | `C4^nilp` split-Clifford (`C4^2=0`, Hodge `C^T C + C C^T = 4I4`); Sabra period-3 refuted -> period-2; `F8->E8` spinor fold | `frontier_portals.md:185-220` |
| P10 | Eight-way fiber-elimination table; AeST Riccati defect `R[H]=C+FH-Hdot-H(A+BH)`; Hamiltonian Schur theorem | `frontier_portals.md:224-251` |
| P11 | Möbius cross-ratio invariant for `project-asma`: `CR4=9/7`, `CR3=27/19`; corrected standing note (tests model class, does not separate 4 Lean worlds) | `frontier_portals.md:255-268` |

Named searches tied to the brief that appear in the primary files:
`Portal x/pi` — recorded in Atlas as Wave-11 re-entry (`PREREG-W11-XPI-NETWORK`,
`EXP-Q25a..e`, `EXP-Q26a..d`, Portals 127–136, Mellin–Sphere `Lambda(s)=2/omega_{s-1} zeta(s)`),
not in cave-expedition Portals 1–11. — `expedition/cartography/UNIFIED_OPERATOR_ATLAS.md:9`
`f0` — integer-multiplication background repo linked from math0, consolidation incoming.
— `expedition/publish/math0/README.md:7`
`st0a`, `aletheion` (as distinct Cave objects) — `NOT FOUND` in the Cave/Continuum primary
files read in this pass; do not treat as anchored Cave objects without a further bounded grep.

### 1.4 Proven / verified ledger (AUDIT-001..019) — with outside rulings

Source table: `publish/cave-expedition/README.md:42-82`; full rows:
`publish/cave-expedition/verification/AUDIT_LOG.md`; outside index:
`publish/cave-expedition/verification/OUTSIDE_RULINGS_INDEX.md`.
Team `N2` heading kept verbatim for aletheia `twin-check`; outside check kept `N2` for
only one row (AUDIT-017, medium confidence). — `publish/cave-expedition/README.md:48-50`

| Audit | Artifact | Oracle | Outside ruling | Result (1 line) |
|---|---|---|---|---|
| AUDIT-002 | `check_003_seam01_ropt.py` | exact | N1 upper; sharpness no written proof yet | Rank chain `>=R_opt`; `min rank(P)=max(1,ceil(R_opt))` |
| AUDIT-004 | `tropical_quotient_sheaf_bridge.py` | exact | Part A N0; optimality N0 | Farkas peeling `64->124`; linear/tropical separation; sheaf Schur |
| AUDIT-009 | `ALL_N_DN_FOLD_PROOF.md` | exact | strong N1, cand. N2 | All-n>=3 fold `F_n->D_n`; `C4^nilp` (`C4^2=0`, D4, kissing 24) |
| AUDIT-010 | `MULTIPLICATIVE_FARKAS_DSI_NOTE.md` | exact+sampled | Thm A/B N0; C N1 | 4-ray zero-log Farkas; Sabra period-3: no signal detected (repaired wording) |
| AUDIT-011R | `probe1_aest_helmholtz_closure.py` | exact+num | N1 | AeST Fenichel closure; Riccati lift; Hamiltonian Schur; `lambda_s=0` branch |
| AUDIT-014 | `higher_moments.py` | exact | A2 N0 thm/N1 form; A4 N1 | `R_{H,2m}` (A2), quartic SOS (A3), `R_{W4}` (A4); exact 1 on Mode B |
| AUDIT-015R | `box_certifier.py` | exact | not checked beyond statement | Q(i) Bernstein + block-Gershgorin inertia box certifier |
| AUDIT-017 | `E8_SPINOR_FOLD_PROOF.md` | exact | **N2, medium conf.** | `F8->E8` zero-trig fold, det 16, kissing 240, 293,760-coeff cert.; E6/E7 = dimension obstruction (repaired) |
| AUDIT-018 | `probe4_witness_zeno_schur.py` | exact+anchor | N0 math, N1 calibration | 16x16 GKSL Zeno Schur, EP2, KMS, `W_CM=N^3W1`; node match `0.0/6.43e-16` |
| AUDIT-019 | `fold_sheaf_collapse.py` | exact | N1 | Rank-1 elastic collapse `F_n->D_n`, `F8->E8`; `E8 A=1` vs `D8 A=1/3` |
| AUDIT-005 | `two_loop_omitted_variable.py` | exact | N0 identity, N1 appl. | `||r_adapt||^2=||r*||^2+e1^2/||p1||^2`; boundary `0<rho/kappa<2` (tie at 0,2; repaired) |
| AUDIT-006R | `optimal_inertia_rank.py` | exact | Q_stack N0; trace-slack N0 sufficient cond. | `Q_stack(s)`; `Delta t*=w^2/q` (threshold, not exact law); CR3/CR4 not outside-checked |
| AUDIT-007R | `audit_continuum_probes.py` | sampled | not checked | Lag-scanned Koopman–sheaf, `z_mean=+3.39..+5.17` vs 7 nulls |
| AUDIT-008R | `portal78_homotopy_bregman_bridge.py` | exact | Maslov–Doob N0 | Q[q] homotopy; 5-state lumpability iff `q=1/2`; cubic-Bregman Pythagoras |
| AUDIT-012 | `probe2_latch_outside_anchors_and_chirp.py` | sampled+exact | N1 reworded | `wave7` 185 km/s threshold: zero-param model **not falsified** (repaired); Box–Cox chirp `0/15` FP |
| AUDIT-013R | `probe3_nonaffine_inertia_box_certifier.py` | exact | N1 | Bunch–Kaufman + Gershgorin boxes on fibral#5, AeST H2, point-charges C3/C4 |
| AUDIT-016R | `dual_oracle.py`, `exact_qi.py` | exact | N1 (checker) | Q(i) dual-oracle TCB; `41/41` R5 mutants killed; Lean `Basic.lean` tagged `uncompiled_source` |

Checks mapping (script -> audits, deps, layout): `publish/cave-expedition/README.md:192-207`.
Standalone replay: `check_003` only (stdlib, no external files); 19 rows need
`EXPEDITION_ROOT` layout, 2 need private transcripts; 15/22 rows record no byte pin.
— `publish/cave-expedition/README.md:220-228`

### 1.5 Falsifications, fragilities, obstructions (Cave)

| ID | Verdict | Exact obstruction | Anchor |
|---|---|---|---|
| AUDIT-001 | **FALSIFIED** | Missing `P>=0`: `Q=diag(10,0)` certifies `rank>=117` on 2x2 (+5 TCB defects) | `publish/cave-expedition/verification/AUDIT_LOG.md:10` |
| AUDIT-003 | **PARTIAL/FRAGILE** | CKA 10x FP on Brownian (`0.3165` vs `0.0314`); persistence-entropy inversion; `pair_20` slice crash/`0.5006` Welch | `publish/cave-expedition/verification/AUDIT_LOG.md:12` |
| Gate-5 (8-way) | **NOT MET** | Rows 4,6 outside invariant; row 8 no reduction in cited entry | `publish/cave-expedition/README.md:21` |
| AUDIT-020/020R | Pending on main | BW16/Leech24 unjamming rows exist only on PR #1 branch, not `main` AUDIT_LOG; outside reads 020R as N1, "unjamming"->"non-bar contacts strictly open" | `publish/cave-expedition/README.md:80-82` |
| E6/E7 fold | Obstruction (proved) | `det(D6)/det(E6)=4/3`, `det(D7)/det(E7)=2` not perfect squares => `F6-/->E6`, `F7-/->E7`; spinor norm `n/4=2` only at n=8 | `frontier_portals.md:211-215` |
| Sabra period-3 | Refuted/no power | Statistic has no power vs period-3; none detected; period-2 ripple `(−1/2)^n` surfaced | `publish/cave-expedition/README.md:57`; `frontier_portals.md:189` |
| Scan 23848 | Provenance limit | Two-weight synthetic model (`w1=0.6404^2,w2=0.3596^2`), `source claim`, no spectrum file read | `publish/cave-expedition/README.md:32,209` |
| check_007/008 | Stale pins | Hashes predate probe patches; verdicts still reproduce (outside row 94) | `publish/cave-expedition/README.md:46` |

Expedition-wide AUDIT_LOG corroboration (continuum-bridge instruments):
AUDIT-004 `VERIFIED` with Thm-1A tightening (co-reachability hypothesis; 3-state dead-end
counterexample); AUDIT-006 `PARTIAL/FRAGILE` (2 TCB gaps), AUDIT-007 `PARTIAL/FRAGILE`
(uncoupled-Rössler FP `z_mean=+6.03`, lag-12 blindness) — both later repaired as
006R/007R/008R `VERIFIED`. — `expedition/verification/AUDIT_LOG.md:13-17,30-31`

### 1.6 Open questions recorded in primary Cave files

- Leech `Lambda_24`: cross-polytope tiling question open; `[Lambda24/sqrt2 : D24]=2^13`,
  no index obstruction; 97,152 octad + 98,304 heavy-tail norm-sqrt2 families under
  investigation with `Lambda_16` (Barnes–Wall). — `frontier_portals.md:216`
- Branch-sampling obstruction `F16 -/-> E8⊕E8` + BW16/Leech24 unjamming: submitted,
  verdict pending independent audit at time of team note. — `publish/cave-expedition/README.md:80`
- Portal 2 Expt 2A/2B, Portal 4 Expt 4A/4B as stated experiments (not results).
  — `frontier_portals.md:72-73,121-122`
- Protocol status/successor-method note and two forward rules await owner approval.
  — `publish/cave-expedition/README.md:11`
- AUDIT-002 sharpness theorem: "no written proof yet" (outside). — `publish/cave-expedition/README.md:54`

---

## 2. The Continuum Theory (The Roots)

### 2.1 What the local `continuum` repo actually is (critical baseline fact)

- Tagline/thesis: "theory of reality as transformations within a single continuum."
  — `publish/continuum/README.md:1-2`; identical stub in `expedition/publish/continuum/README.md:1-2`
- Contents on `main` (exhaustive per README): (i) `periodic-table-invariants/` verifier,
  (ii) CI `.github/workflows/verify-periodic-table.yml`, (iii) `site/` thesis page.
  Research framework (#1) and anthology (#2) are in open PRs; audited instruments landed
  via #16 (superseded #3). — `publish/continuum/README.md:6-10,55-57`
- Therefore: **there is no `Continuum/` Lean library, no `lakefile.*` at repo root, and no
  TaylorAD module in `publish/continuum/` on disk.** Searches for `TaylorAD|jet algebra`
  in `publish/continuum/` + `expedition/publish/continuum/` returned no TaylorAD; the only
  jet algebra found expedition-wide is `Jet3` in the HoloSphere/LoopCDStrang track
  (transcript-anchored, Sec. 2.4), **not** a Continuum module. Any downstream synthesis
  must treat "Continuum Theory formal Lean architecture" as: Periodic Table exact-Q
  verifier + `expedition-synthesis/` Python instruments + `expedition-double-slit-continuum/`
  + one Lean study (`galactic-shadow-duality`) + site thesis. Nothing more is anchored.

### 2.2 Exact verified core: Periodic Table of Invariants (PT-01..PT-16)

Anchors: `publish/continuum/README.md:12-28`;
`publish/continuum/periodic-table-invariants/README.md:1-64`.

- Verified in-module: **82 exact `int`/`Fraction` checks** = 54 four-class obstruction +
  13 opposing-pair + 15 modular-flow, backing 16 entries `PT-01..PT-16` across 5
  morphological families. No floats/true-division/logs; AST allowlist scan enforces it.
- Verified on disk: `--check` recomputes and requires
  `periodic_table_certificate.json` + `periodic_table_of_invariants.json` byte-for-byte;
  malformed input refused exit 2, single `FAIL` line, no traceback.
- **Not verified by code:** historical attributions; no empirical/physical/power claims.
  — `publish/continuum/README.md:14-16` (scope boundary — slot, see Sec. 2.6)

Four-class finite-net obstruction taxonomy (`aleph0 -> c`), 54/54:
`publish/continuum/periodic-table-invariants/README.md:9-18`

| Class | Signature | Certified witnesses (examples, exact) | Checks |
|---|---|---|---:|
| A Diophantine/prime-lattice | `r^p != 2^k`, Hurwitz gap | 53-TET `12^53 != 2^7*11^53`; `355/113`, earliest beater `52163/16604` (scan q=114..16604); Antikythera `254*223-239*235=477=9*53`; Madhava R1–R3 `49/49` each | 15/15 |
| B Subtractive cancellation / sphere lift | `kappa_sub=x/(1-x)` | Al-Biruni `kappa=215989/11` (14 bits); Al-Kashi `k=25->51b, k=26->53b`; stereographic `Q^2<->S^2(Q)`, Cayley `Q^3<->S^3(Q)` (19/19 poly identities) | 12/12 |
| C Winding / C1P / F2^n / sheaf H1 | gcd cycle, forbidden minor, F2 duality | Sona `loop=gcd` 576/576; Panini 43 pratyaharas, Tucker C3 `0/6`; Pingala 510/510, FWHT256, Hamming [16,11,4] `d_min=4`; Z2 twisted sheaf `0/8 vs 2/8` | 19/19 |
| D Commutation / inertia / coarse-graining | Schur shift, inertia, Kemeny–Snell, Lie–Trotter | 3x3 Schur `det 34/625->688/15625`; inertia `(7,0,1)` non-congruent to `(4,4,0)`; lumpability `0/1 vs 1/2`; SU(2) defect `262144/17850625` | 8/8 |

Opposing-pair conservation 13/13 and modular-flow/minimal-partition 15/15:
`publish/continuum/periodic-table-invariants/README.md:22-33`. Key exact values: non-Abelian
BCH `C3(e1,2e2)=(-1/3,-1/6,0)`, `||C3||^2=5/36`; Panini compression `1806/430=21/5`,
`1806/688=21/8`; CRT exhaustive `37,960/37,960` isomorphism `Z/37960 ~= G_compat`,
1,460x phase compression. Morphism grades per entry (`EXACT_ISOMORPHISM`,
`EXACT_SHARED_OPERATOR`, `SHARED_BLOCK_ELIMINATION_NON_CONGRUENT`,
`PROVABLE_OBSTRUCTION`) derived live from pillar outputs. — ibid. L39

Run: `cd periodic-table-invariants && python3 -I -B verify_periodic_table_invariants.py --check`
(3 modes, byte-identical; SHA pins in workflow catch drift, not a signature).
— `publish/continuum/README.md:22-28`

### 2.3 Continuum-bridge instruments (the discrete-to-continuum operators)

These are the expedition `synthesis/` instruments audited as AUDIT-004..008R,019; public
copies under `publish/continuum/expedition-synthesis/` (e.g. `optimal_inertia_rank.py`,
theorem_violations counter at L1013 — search hit). Originals referenced as
`synthesis/*.py` under `EXPEDITION_ROOT` are **not** in cave-expedition repo.
— `publish/cave-expedition/README.md:190-207`; `frontier_portals.md:267`

| Operator | Exact definition | Status | Anchor |
|---|---|---|---|
| Emergence defect | `delta_emg = ||pi∘T_micro - T_macro∘pi||` (operator/W1/Farkas-dual norm) | Def.; quantitative form proposed Portal 4 | `frontier_portals.md:118` |
| Tropical defect + peeling | `delta_emg^trop` (min,+) vs `delta_emg^lin` (+,x): **bidirectionally inequivalent** (proved exact) | VERIFIED AUDIT-004 (+tightening) | `frontier_portals.md:149`; `expedition/verification/AUDIT_LOG.md:13` |
| Maslov–Doob family | `(T_beta f)(u)=-(1/beta) ln sum exp(-beta(c+f))`; Cole–Hopf `K_beta`; gauge `K'=D_h^-1 K D_h` preserves Spec + cycle holonomy | VERIFIED AUDIT-008R (identity N0 outside) | `frontier_portals.md:150-155` |
| All-beta rigidity | Commutes ∀ beta (or accumulation set) iff outgoing cost multisets equal per block pair (Dirichlet uniqueness) | Stated Portal 7 Thm 2 | `frontier_portals.md:156-159` |
| Exact rational homotopy | `q=e^-beta in Q∩(0,1)`, `(K_q)_{uv}=q^{c(u,v)} in Q`; 5-state lumpability iff `q=1/2`, gap `(1-2q)/(2(2q+1))` | VERIFIED 008R | `frontier_portals.md:160-161`; AUDIT_LOG L31 |
| Two-loop inflation | `\|\|r_adapt\|\|^2=\|\|r*\|\|^2+e1^2/\|\|p1\|\|^2`; boundary `0<rho_Phi/kappa_perp<2` | VERIFIED AUDIT-005 (scope: output-space norm, noiseless) | `expedition/verification/AUDIT_LOG.md:14` |
| Bregman lift | `D_F(p\|\|q_adapt)=D_F(p\|\|q*)+D_F(q*\|\|q_adapt)` (flat e-family); Fisher–Rao `G=Phi^T Sigma Phi` | Portal 8; cubic testbed VERIFIED 008R | `frontier_portals.md:171-181` |
| Sheaf elastic Schur | `C=2^-n(K_ee - B^T Delta_F^-1 B)`; rank-1 collapse stress formula (Sec. 1.2 row 3) | VERIFIED AUDIT-004/019 | `frontier_portals.md:247-248` |
| Sheaf obstruction | `Delta_F=d0†d0`; consistency iff `s in ker Delta_F ~= H^0`; `lambda_min>0` = gluing obstruction | Def. Portal 4 | `frontier_portals.md:116` |
| Koopman defect | `\|\|T_mn K_m - K_n T_mn\|\|_F/(\|\|T_mn K_m\|\|_F+eps)`, 3-cycle holonomy `\|\|Tca Tbc Tab - I\|\|_F` | Instrument AUDIT-007 FRAGILE -> 007R VERIFIED (sampled) | `frontier_portals.md:117` |
| Double-slit continuum | Sorkin `I_ABC=0` identically (symbolic, arbitrary bath Gram G); looped-Schur `I_ABC!=0`; Kerr quartic scaling | VERIFIED AUDIT-054 (N1; DS-N0-01..11 prior art) | `publish/continuum/expedition-double-slit-continuum/DOUBLE_SLIT_CONTINUUM_REPORT.md:38`; `expedition/verification/AUDIT_LOG.md:88` |

### 2.4 Lean 4 modules actually present (with axiom profiles)

| Module | Theorems | Axioms | Anchor |
|---|---|---|---|
| `publish/continuum/studies/galactic-shadow-duality/GalacticShadow.lean` (416 lines) | **12/12** public, pure-Init Lean 4.36.0, 0 sorry, 0 warnings | 4x `[]`, 2x `[propext]`, 6x `[propext, Quot.sound]` | `.../README.md:5,13`; `.../REPORT.md:34,60,68` |
| — theorem names (sample, line-anchored in search) | `crossover_horizon_unique` L16, `affine_crossover_monotone_and_exact` L24, `galactic_vs_terrestrial_dichotomy` L52, `scale_inversion_cs09_galactic_dual` L72, `two_sided_completeness_gate` L111, `mux_cs09_vs_alkashi_exact_witness` L133, `dark_mode_shadow_and_schur_erasure` L171, `pi_inf_asymptotic_erasure_shadow` L193, `finite_fourier_vs_fwht256_crossover` L228, `karatsuba_exact_recurrence_global_crossover` L301, `strassen_holosphere_cs29_real_crossovers` L370, `lipton_demillo_sayward_r5_coupling_witness` L407 | Thm 11 proves numeric inequalities only; integer crossovers computed by Python band scan, **not** by theorem (L369 doc) | `GalacticShadow.lean:16-407` |
| GalacticShadow verifier | R1–R7 oracle 2,935 lines; LDS mutation `12/12 M1, 60/60 M2`; offline cert `live_lean_checked=false` (never fabricates axiom counts) | — | `.../REPORT.md:38,43`; `.../README.md:17-20` |
| Spectral `Basic.lean` (AUDIT-016) | Statements exact; tagged `uncompiled_source`; outside: compiles vs current Mathlib after small edits, no script reruns it | Uncompiled | `publish/cave-expedition/README.md:77`; AUDIT_LOG (cave) AUDIT-016 row |
| `Jet3` jet algebra (NOT Continuum) | `c0+t c1+t^2 c2+t^3 rem` over Z; `Jet3.eval_*` [propext]; LoopCDStrang 38/38 (3x`[]`,29x[propext],6x[propext,Quot.sound]) | As listed | Transcript-anchored only in this pass: `expedition/publish/aletheia-corpus/transcripts/...` (LoopCDStrang catalogue); treat as **secondary** until `lean/loopcd_strang/` primary read |

GalacticShadow key results (study's own claims): crossover portfolio 15/15
(10 GALACTIC_SHADOW, 4 TERRESTRIAL, 1 NO_ADVANTAGE); Portal 220 `m*=590`,
`N*=590^64+1>2^266`; Karatsuba `[257,279]` re-crossing, universal `N*=280`;
`PosRat.unitRecip` involution/order-reversal; dark-mode `dim_dark=1, r_cross=1`,
Schur `[[4/1]]` parity vs `aletheia.calculus`. — `.../galactic-shadow-duality/README.md:24-27`

### 2.5 Atlas / Frontier / Ledger position of Continuum

- **Atlas** (`expedition/cartography/UNIFIED_OPERATOR_ATLAS.md:1-9`): Law-5 contract —
  every unification needs exact Z/Q equation + pinned SHA cert + level N0/N1/N2 + oracle
  class + explicit non-commutativity obstruction. 5 spines, 12 bridges, 13+ obstructions,
  8-glyph legend L33-44 (Schur `M_AA-M_AB M_BB^+ M_BA`, dark-mode, holonomy, equalizer,
  cohomological obstruction `||w_harm||^2/||w||^2 in [0,1]∩Q`, Krein inertia,
  null-equivalence, R5 gate). Continuum-relevant spines: I (Schur/inertia, L50-60),
  II (obstruction/equalizer, L62-73), V (arithmetic dynamics/point-charges, L99-105).
  13-obstruction ledger: L109-127.
- **Unlock Frontier** (`expedition/cartography/UNLOCK_FRONTIER.md:1-8,17,61,114,123`):
  Wave-22 schema `aletheia.sop22.forward_unlock_tree.v1`, 623 paths. Continuum appears as
  target `repo:Foundation-0/continuum` in VERIFIED_BRIDGE chains
  (`S178->S177->continuum` EV/cost `12401019/2200000`; `S177->continuum` `8019/1000`);
  merged PR `continuum#20` (`2958ad1a`, 15/15 GREEN, tracker #21, L114); `EXP-Q98`
  couples `{incentre-lattices,continuum}` `C4^nilp J^2=0 & H8` (kill gate stated, L123).
  These are frontier-graph entries, **not** Continuum theorems.
- **Value Capture Ledger** (`expedition/cartography/VALUE_CAPTURE_LEDGER.json:1-10`):
  terminal states enum only in slice read; `hf_artifacts` dominate the head of file
  (ML releases). Bounded grep for `continuum|cave-expedition` in this file returned
  **no matches in slice** — mark Ledger's Cave/Continuum accounting as **not anchored**
  in this pass; do not quote track counts for Foundation-0 vs ML from it without a
  dedicated JSON-key pass. Atlas L9 instead records ledger v1.2.26 PASS across 136
  tracks / 265 repos (Atlas's claim, secondary).

### 2.6 Open conjectures and sharp bottlenecks ("slots")

Only slots stated in primary files; each is a missing proof/operator, not a prediction.

| Slot | Precise missing piece | Anchor |
|---|---|---|
| SLOT-C1 Shared invariant | Invariant beyond block-elimination identity for 8 frontiers — explicitly "has not been shown" (except 017↔019 congruence) | `publish/cave-expedition/README.md:23` |
| SLOT-C2 Written sharpness proof | AUDIT-002 `R_opt` sharpness theorem has no written proof (outside) | ibid. L54 |
| SLOT-C3 Attribution verification | Periodic Table historical attributions unchecked by verifier (by design) | `publish/continuum/README.md:16` |
| SLOT-C4 Research framework | Continuum framework #1 + anthology #2 still in open PRs, not on main | ibid. L55-57 |
| SLOT-C5 Lean compilation | Spectral `Basic.lean` uncompiled in-repo; degree-4 `nlinarith` note | cave AUDIT-016 row |
| SLOT-C6 Byte provenance | 15/22 cave audits record no byte pin; audited bytes unrecoverable, nothing back-filled | `publish/cave-expedition/README.md:226` |
| SLOT-C7 Quantitative delta_emg bounds | Exact perturbation bounds relating `delta_emg` to quotient-LP gap `d(x)-d_S(pi(x))` — proposed test, not proved | `frontier_portals.md:118` |
| SLOT-C8 Curved Bregman boundary | Finite-step Fisher–Rao `0<ratio<2` is local tangent law only on curved cone | `expedition/verification/AUDIT_LOG.md:17` (AUDIT-008 note 2) |
| SLOT-C9 Single-trial Koopman calibration | Max-over-41-lags null tail `6–13% z>3`; needs rank p-values, `n_surrogates>=200` | ibid. L31 (007R note) |
| SLOT-C10 TaylorAD / jet Continuum module | **Absent locally.** No Taylor-mode AD, no Continuum-owned jet algebra on disk (Jet3 belongs to LoopCDStrang track) | Sec. 2.1, 2.4 |

---

## 3. Adjacent Foundation-0 Mathematical Pillars

Locality key: **L** = primary README read locally this pass; **C** = anchored only inside
Cave/Atlas primary files (sibling repo not on disk under `publish/`); **M** = anchored via
math0 project table (status quoted, not independently verified here).

| Pillar | Loc. | Exact invariants / object (1 line) | Local path / reference | Open problem (as stated) |
|---|---|---|---|---|
| math0 | L | Machine-checkable math consolidation: integer multiplication, CrocSwap, base math (all "Incoming"); codetables census | `expedition/publish/math0/README.md:1-17` | Strands incoming; tracker paused since 11 Oct 2026 (L30) |
| quotient-lp-bounds | C | Tropical Farkas peeling; quotient fibers `pi^-1(y)`; LP bound `64->124` (baseline disputed); 1-cochain peeling `#5` | Cave rows 4 (Sec.1.2); Atlas/Frontier `EXP-Q96` | Fair-baseline bound; quantitative `delta_emg` vs LP gap (SLOT-C7) |
| incentre-lattices | L/M | Join incentres of square's 4 triangles, any dim.; sheaf elasticity; `F_n->D_n/E8` folds | `expedition/publish/math0/README.md:29`; Cave AUDIT-009/017 | Preprint, not peer reviewed; BW16/Leech24 pending |
| fractals | C | DSI `R_k`, Kigami `L_{n+1}/L_int=rho^-1 L_n` (`rho=3/5`, `d_s=2 ln3/ln5` Sierpinski), witness-map `W` | Cave AUDIT-009/010/018; `frontier_portals.md:251` | Leech/BW tiling; Sabra DSI separation Expt 2A |
| point-charges | C | Equilibrium/Hessian inertia certs; `C3/C4` boxes (AUDIT-013R); N=7,8 fronts (Atlas Spine I, `S21d`) | Cave AUDIT-013R; `UNIFIED_OPERATOR_ATLAS.md:60,103` | `S21h` Lean witness compiler paused unlanded (Atlas L176) |
| bayt-al-hikma | L | 4 pure-Q packages, all **N0**: Arabic root-pattern cohesion (9 pinned corpora, B=250, Holm–Bonferroni) + polymath lineage encoding-consistency (23 scholars) | `expedition/publish/bayt-al-hikma/README.md:1-13,18-48` | No N1 without full prior-art audit; retrospective patterns ledger in `PREREGISTERED_HYPOTHESES.md` |
| covering-min-modulus | M | Record covering system min modulus 42; existence at 43? | `expedition/publish/math0/README.md:32` | **Not started** (status quoted) |
| rigid-realizations | M | 880 complex realizations, 10-vertex rigid framework; claimed `r2(10)=c2(10)=880` all real; `r2(12)>=4128` conditional | `expedition/publish/math0/README.md:34` | Pending independent verification; L136/Prism6/L344 certs not in repo |
| gfq-codes | M | Linear codes GF(3)..GF(9); claimed Delsarte cert. excludes [55,10,40] over GF(7) | `expedition/publish/math0/README.md:33` | Human review pending |
| gravity | C | AeST: Hamiltonian Schur `min H2=-(G_AA/G~)D^2/2k^2`, Helmholtz operator, Riccati defect, inertia `[3,0,0]` UV vs `[2,0,1]` IR | Cave AUDIT-011R/012/013R/018; `frontier_portals.md:227-237` | 185 km/s threshold repaired (model not falsified); chirp not outside-checked |
| physics0 | M | Hub from which fractals/gravity spun out (pattern cited by math0) | `expedition/publish/math0/README.md:23` | No local tree read; invariants via spin-offs only |
| f0 | M | Integer-multiplication background/links; audits consolidating into math0 | `expedition/publish/math0/README.md:7` | Which exponent-lowering claims hold / how far checked (L30) |
| aletheion | — | `NOT FOUND` as distinct pillar in primary files read | — | Requires dedicated bounded grep before any claim |
| st0a | — | `NOT FOUND` as distinct pillar in primary files read | — | Requires dedicated bounded grep before any claim |
| aletheia | L | Method + zero-dep CLI v1.4.0 (expedition copy): 9 gates, R1–R5, G_obs tomography; orthogonal to DeepMind's Aletheia (disambiguation in README) | `expedition/publish/aletheia/README.md:1-7,30-39` | Emerged from Cave; Pass1 0 N2 vs Pass2+ 10 N2 (case-study claim, L39) |

Additional sibling named in Cave map but not in brief's table: `project-asma`
(Möbius `q(p;r,c)`, Lean `AsmaIdentifiabilityProofs.lean`, 4 worlds S/C25/C50/C75;
identifiability **not** answered by cross-ratio test) — `frontier_portals.md:255-268`;
`spectral-inertia` (`R_opt`, `R_H4`, `R_W4`, Q(i) TCB) — Cave AUDIT-002/014/015R/016R;
`formal-claims-audit` ("Not started", math0 L31).

### 3.1 Local Publish Directory Map (non-ML, verified present this pass)

Only directories whose README (or stub) was actually read; absence below = not read, not absent.

| Directory | 1-line mathematical object |
|---|---|
| `publish/cave-expedition/` | Expedition ledger: 8-way Schur table + Gate-5 ruling, AUDIT-001..019, Portals 1–11, checks 001–014 |
| `publish/continuum/` | Single-continuum thesis site + PT-01..16 exact-Q verifier (82 checks) + synthesis/double-slit/GalacticShadow study |
| `publish/continuum/periodic-table-invariants/` | 4-class finite-net obstruction taxonomy, byte-pinned JSON certificates |
| `publish/continuum/expedition-synthesis/` | Continuum-bridge Python instruments (inertia rank, two-loop, sheaf, Koopman, Portal 7/8) |
| `publish/continuum/expedition-double-slit-continuum/` | Exact Q/Q(i) double/triple-slit, Sorkin hierarchy, looped-Schur vs Kerr (AUDIT-054) |
| `publish/continuum/studies/galactic-shadow-duality/` | Crossover horizon N*, scale-inversion duality, dark-mode Schur; 12 pure-Init Lean theorems |
| `publish/continuum/site/` | Thesis single page; every claim graded exact/sampled/proposed/falsified in record section (`README:32-38`) |
| `expedition/publish/continuum/` | Stub only: title + tagline (2 lines) — use `publish/continuum/` as canonical local copy |
| `expedition/publish/math0/` | Consolidation hub; `AREAS.md`, codetables census, Round-5 pure-math provenance (AUDIT-058R/060) |
| `expedition/publish/bayt-al-hikma/` | Arabic continuum/lexicon + polymath/veins pure-Q certifiers, all N0, 9-corpus live recount |
| `expedition/publish/aletheia/` | Method/CLI: portal resonance + 9-gate R1–R5 verification; Cave case study in `evidence/` |
| `expedition/publish/aletheia-corpus/` | Transcript corpus (secondary evidence only; e.g. LoopCDStrang catalogue quoted there) |
| `expedition/cartography/` | Unified Operator Atlas (5 spines/12 bridges), Unlock Frontier (SOP-22 tree), Value Capture Ledger |
| `expedition/verification/` | Expedition-wide AUDIT_LOG + numbered clean-room checks (`check_00x..`) |

Not present locally under `publish/` (read attempts failed; GitHub sibling repos only):
`math0, quotient-lp-bounds, incentre-lattices, fractals, point-charges, bayt-al-hikma,
gravity, physics0, f0, covering-min-modulus, rigid-realizations, gfq-codes, st0a,
aletheion` — citations for these must go through Cave/Atlas/math0 anchors above or the
sibling repos themselves, listed at `publish/cave-expedition/README.md:133-142`.

---

## 4. File & Line Jump-Table

All paths relative to `$HOME/Projects/`. Line numbers are as read in this pass.

| # | Target (definition/theorem/obstruction) | File : lines |
|---|---|---|
| J1 | Cave scope, method, provenance, "VERIFIED" meaning | `publish/cave-expedition/README.md:5-11` |
| J2 | 8-way claim verbatim + Gate-5 NOT MET + replacement wording | `publish/cave-expedition/README.md:15-25` |
| J3 | 8-row invariant table | `publish/cave-expedition/README.md:29-38` |
| J4 | N2 ledger table (002,004,009,010,011R,014,015R,017,018,019) | `publish/cave-expedition/README.md:48-63` |
| J5 | N1/repaired table + AUDIT-001/003 summary | `publish/cave-expedition/README.md:65-78` |
| J6 | AUDIT-020/020R pending-on-main disclosure | `publish/cave-expedition/README.md:80-82` |
| J7 | Repo map (cartography/peer-web/verification, checks 001–014) | `publish/cave-expedition/README.md:86-129` |
| J8 | Sibling repos & PRs (gravity#30, fractals#59, etc.) | `publish/cave-expedition/README.md:133-142` |
| J9 | Reproduction: standalone check_003, R5 suites, mutant kills 68/68 etc. | `publish/cave-expedition/README.md:146-186` |
| J10 | Check-script -> audit/deps/layout matrix | `publish/cave-expedition/README.md:188-209` |
| J11 | Byte-pin manifest semantics (OK/OTHER_ROW/MISMATCH/NOT_SHOWN) | `publish/cave-expedition/README.md:220-243` |
| J12 | AUDIT-001 FALSIFIED full row | `publish/cave-expedition/verification/AUDIT_LOG.md:10` |
| J13 | AUDIT-003 PARTIAL/FRAGILE full row | `publish/cave-expedition/verification/AUDIT_LOG.md:12` |
| J14 | Portal 1: R_opt piecewise definition + proof sketch | `publish/cave-expedition/cartography/frontier_portals.md:22-51` |
| J15 | Portal 2: R_k, Pi_p(k)=1 DSI null-equivalence | `publish/cave-expedition/cartography/frontier_portals.md:55-73` |
| J16 | Portal 3: W_CM=N^3W1, Gamma_eff formula, EP boundary | `publish/cave-expedition/cartography/frontier_portals.md:77-102` |
| J17 | Portal 4: Delta_F, Koopman defect, delta_emg defs | `publish/cave-expedition/cartography/frontier_portals.md:105-122` |
| J18 | Portal 5: F_h^2=qJ_flip collapse | `publish/cave-expedition/cartography/frontier_portals.md:126-132` |
| J19 | Portal 7: T_beta, Doob gauge, all-beta rigidity, K_q | `publish/cave-expedition/cartography/frontier_portals.md:145-161` |
| J20 | Portal 8: Bregman Pythagoras + Fisher–Rao boundary | `publish/cave-expedition/cartography/frontier_portals.md:165-181` |
| J21 | Portal 9: C4^nilp Hodge, F8->E8, E6/E7 obstruction, Leech open Q | `publish/cave-expedition/cartography/frontier_portals.md:185-220` |
| J22 | Portal 10: AeST Schur/Riccati + 8-way fiber table | `publish/cave-expedition/cartography/frontier_portals.md:224-251` |
| J23 | Portal 11: CR3/CR4 + 2026-11-24 correction note | `publish/cave-expedition/cartography/frontier_portals.md:255-268` |
| J24 | Continuum contents + scope (verified vs not) + run cmds | `publish/continuum/README.md:4-28` |
| J25 | Continuum site/PR status (#1,#2 open; #16 landed) | `publish/continuum/README.md:30-57` |
| J26 | Periodic Table: AST zero-float discipline | `publish/continuum/periodic-table-invariants/README.md:1-5` |
| J27 | Periodic Table classes A–D (54 checks, witnesses) | `publish/continuum/periodic-table-invariants/README.md:9-18` |
| J28 | Opposing pairs 13/13; modular flow 15/15; CRT 37960 | `publish/continuum/periodic-table-invariants/README.md:22-33` |
| J29 | PT-01..16 morphism grades, byte-check semantics | `publish/continuum/periodic-table-invariants/README.md:37-50` |
| J30 | GalacticShadow scope, 12 Lean thms, contents | `publish/continuum/studies/galactic-shadow-duality/README.md:1-27` |
| J31 | GalacticShadow theorem index + axiom summary 4/2/6 | `publish/continuum/studies/galactic-shadow-duality/REPORT.md:34-68` |
| J32 | GalacticShadow Lean source (theorems L16..L407) | `publish/continuum/studies/galactic-shadow-duality/GalacticShadow.lean:16-407` |
| J33 | Double-slit prior-art quarantine DS-N0-01..11 | `publish/continuum/expedition-double-slit-continuum/DOUBLE_SLIT_CONTINUUM_REPORT.md:38` |
| J34 | AUDIT-004..008 (expedition-wide, w/ tightenings+fragilities) | `expedition/verification/AUDIT_LOG.md:13-17` |
| J35 | AUDIT-019 + 006R/007R/008R VERIFIED rows | `expedition/verification/AUDIT_LOG.md:30-31` |
| J36 | AUDIT-054 double-slit VERIFIED row | `expedition/verification/AUDIT_LOG.md:88` |
| J37 | Atlas Law-5 contract + executive architecture | `expedition/cartography/UNIFIED_OPERATOR_ATLAS.md:1-9` |
| J38 | Atlas witness manifest + reproduction (3 modes) | `expedition/cartography/UNIFIED_OPERATOR_ATLAS.md:11-31` |
| J39 | Atlas 8-glyph operator legend (definitions) | `expedition/cartography/UNIFIED_OPERATOR_ATLAS.md:33-44` |
| J40 | Atlas Spines I–V | `expedition/cartography/UNIFIED_OPERATOR_ATLAS.md:48-105` |
| J41 | Atlas 13-obstruction ledger | `expedition/cartography/UNIFIED_OPERATOR_ATLAS.md:109-127` |
| J42 | Atlas blackout forensics #1305..#1721 (8 signals) | `expedition/cartography/UNIFIED_OPERATOR_ATLAS.md:163-177` |
| J43 | Unlock Frontier header/schema/counts | `expedition/cartography/UNLOCK_FRONTIER.md:1-8` |
| J44 | Unlock chains into `Foundation-0/continuum` | `expedition/cartography/UNLOCK_FRONTIER.md:17,61` |
| J45 | Wave-23 PRs incl. continuum#20, cave#32, bayt#21, point-charges#30 | `expedition/cartography/UNLOCK_FRONTIER.md:111-134` |
| J46 | Value Ledger terminal-state enum (head only anchored) | `expedition/cartography/VALUE_CAPTURE_LEDGER.json:1-10` |
| J47 | math0 strands, spin-off pattern, project table | `expedition/publish/math0/README.md:1-42` |
| J48 | bayt-al-hikma scope/N0/layout | `expedition/publish/bayt-al-hikma/README.md:1-48` |
| J49 | aletheia identity, method, Cave natural experiment | `expedition/publish/aletheia/README.md:1-39` |
| J50 | Continuum stub (expedition copy) | `expedition/publish/continuum/README.md:1-2` |

### Unanchored / requires next bounded pass (do not cite yet)

- `TaylorAD`, Continuum-owned jet/Taylor algebra: not found (Sec. 2.1). Next: grep
  `publish/continuum/expedition-synthesis/` file-by-file + `site/` record section.
- `st0a`, `aletheion`: not found in files read. Next: targeted grep in
  `expedition/cartography/` + `publish/cave-expedition/peer-web/`.
- Value Capture Ledger Foundation-0 vs ML track accounting: needs JSON key-level pass
  (file is large; head is HF-artifact dominated).
- LoopCDStrang `Jet3` primary Lean files: catalogue currently transcript-anchored;
  read `lean/loopcd_strang/` primary tree before quoting axiom counts as primary.
- Sibling-repo theorems (gravity/fractals/incentre/quotient/point-charges primary
  proofs): local anchors are Cave check scripts + audit rows only; primary proof files
  (`E8_SPINOR_FOLD_PROOF.md`, probes) live under `EXPEDITION_ROOT` layout not in
  cave-expedition repo (`publish/cave-expedition/README.md:190`).


