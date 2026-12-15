# Forensic Process Timeline: `ext_astra_track1a_aty_bala.log` (`LPI-86`)

- **Source trace:** `$HOME/Projects/expedition/scratch/ext_astra_track1a_aty_bala.log` (`2,074,891` bytes, `221` JSONL lines, `114` completed items: `11` `agent_message`, `79` `command_execution`, `15` `mcp_tool_call`, `9` `web_search`).
- **Observed window:** `2026-12-15 ~09:15Z – 09:41:07Z` (~26 min wall-clock).
- **Provenance boundary:** Post-run audit artifacts (`verify_bala_audit.py`, `verify_boundary.py`, `verify_lean.sh`, and the Section B `c = 0` exception / `-42/13 -> -112/13` corrections at `09:45–09:46Z`) occurred in the subsequent independent audit pass, NOT inside this trace.

---

## Chronological Phase-by-Phase Reconstruction

### Phase 0 — Portal Discrepancy & Prior-Art Grounding (`L002–L031`)
- **`L004–L012`:** Read `cartography/palomar_portal_state.json` (Portals 655 & 659), `docs/ALETHEIA_POST_COMPACTION_RUNBOOK.md`, and local `point-charges` infrastructure.
- **`L016–L028` (Prior-art & source-code audit):** Fetched `VictorLiwentao/fc-palomar-proofs` (`Challenge.lean`, `README.md`, `FCPalomar/OeisA363985/*`), `tomasztarlowski/atiyah-sutcliffe-counterexamples/Challenge.lean`, and `Govindest/bala-supercongruence/README.md`, plus web searches on OEIS `A363986` / `A363988`.
- **`L031` (Discrepancy catch + First algebraic pivot):** Caught the exact definition boundary: the portal fixes $\binom{2k}{k}$ and moves only $\binom{mn+sk}{sk}$ (decided to test the moving $\binom{sk}{k}$ variant separately). Simultaneously spotted the generating-function gauge transformation that brings the $s=2$ summand ratio near $(j-1)^2/j^2$:
  $$S(1-y)^2 - 4z = (1 - yS)^2 - 4zSy^2 \qquad (S = 1 + 4z).$$

### Phase 1 — Bala $s$-Wall Scan, Rescue Falsification & All-$r$ Proof (`L033–L044`)
- **`L033`:** Verified Granville/Jacobsthal $p$-adic binomial valuation lemma $\nu_p(\binom{ap}{bp}/\binom{a}{b} - 1) \ge 3 + \nu_p(ab(a-b))$.
- **`L035` (`3x -I` mod-$p$ base scan):** Tested $c \in [0, p)$ for $s \in \{1..6\}$, $p \in \{5,7,11,13\}$ on $\Delta(c,1) - \Delta(c,0)$ mod $p^2$ and $p^3$. Immediately surfaced the sharp dichotomy:
  - $s \in \{1, 2\}$: EVERY $c$ passes mod $p^2$, and $c \equiv 0, -4 \pmod p$ pass mod $p^3$ (plus sporadic roots).
  - $s \ge 3$: collapse to `[0]` at $p=5, 7$ even mod $p^2$!
- **`L039` (First concrete witness):** Evaluated $v_{1,s}(5;-4) - v_{1,s}(1;-4)$ for $s=1..6$: `[0, 2250, 18460, 81210, 254880, 646830]` — isolating the minimal counterexample $\Delta = 18460$ ($\nu_5 = 1$) at $(p,m,s,n,r) = (5,1,3,1,1)$.
- **`L042–L044` (Global classification & falsification of rescue bases):** Built `verify_bala_s_wall.py` (`3x -I` byte-identical `verification/bala.{1,2,3}.{csv,log}`, `2,430` rows, `558` reflection/splitting identities, `1,416` half-blocks). Exhaustively scanned $c \in [-64, 64]$ at $p=5$: $s=2$ survivors `[-4, 0]`, $s=3$ survivors `[0]` (falsifying `-27/4` and ALL $c \in \mathbb{Q}^\times$). Assembled the all-$r$ proof architecture:
  1. Negative-integer $p$-adic continuity ($M = -L \in \mathbb{Z}_{<0}$, where $\binom{M+k}{k} = (-1)^k\binom{L-1}{k}$ terminates),
  2. Splitting into $p$-multiples (Jacobsthal lift) and half-blocks $k = jp + i$ ($1 \le i \le (p-1)/2$),
  3. Carry-valuation $2(r-t)$ plus half-block harmonic cancellation $\sum_{j=1}^{(p-1)/2} j^{-2} \equiv 0 \pmod p$ (`+r` $\Rightarrow$ `3r`).

### Phase 2 — Axiom-Free Lean Core & Dual Prior-Art Corrections (`L046–L093`)
- **`L046–L073`:** Serialized `lean` via `LAKE_SERIAL=1 flock /tmp/lean_build.lock`; built `BalaSupercongruence.lean` (1 tactic fix `L069 -> L071`), achieving `0` axioms on `Bala.{gauge, generatingFunction, blockCorrection, secondTower}` (`L073`, `L207`). Kept analytic-vs-Lean boundary explicit (`L076`).
- **`L064–L065` (Prior-art catch #1):** Located Svrtan's 2014 SLC slides containing the hyperbolic 3-point inequality and explicit formula; immediately credited Svrtan and downgraded novelty on $n=3$.
- **`L075–L089` (Prior-art catch #2):** Audited `lefttosolve2/open-math-agents` PR `#343` (`proofs/oeis-a363986.lean`), catching the prior Lean proof for $m=2$ via a 3-binomial sum; scoped novelty strictly to arbitrary $m \in \mathbb{Z}$ and the global $(c,s) \in \mathbb{Q} \times \mathbb{Z}_{\ge 1}$ iff classification.
- **`L081, L085`:** Inspected `Foundation-0/point-charges` PR `#39` (`atiyah.py`) to test cross-track linkage.

### Phase 3 — Leg A Launch: Convex Positive Certificate vs Interior Sign Wall (`L095–L126`)
- **`L095` (Tooling pivot):** `ModuleNotFoundError: sympy` -> immediately wrote pure exact-integer sparse-dict polynomial arithmetic (zero external deps, deterministic `3x -I`).
- **`L097–L100`:** Proved hyperbolic 3-point C3 via single-geodesic gap; verified collinear 4-point expansion has `176` positive terms, `0` negative.
- **`L102` (Convex breakthrough):** `planar.py` enumerated all `16` realizable cyclic endpoint orders for convex coplanar quadruples -> **16/16 strictly positive** (`36,937..56,307` terms, `min = 1`, `0` negative).
- **`L104` (Dead End #1 — Free interior cyclic order):** Tested the unique interior cyclic order (`21 41 31 34 32 42 12 14 13 43 23 24`) and rotations -> **FAILED** (`43,924` terms, `7,672` negatives, `min = -1662`). Logged failure honestly (`L126`) and inverted the mismatch: free cyclic order ignores geodesic concurrence at vertices!
- **`L114–L122` (Dead End #2 — Concurrence linear combinations & Bernstein):** Built `interior.py` (`715` negatives) and $L=1$ probe `reduce.py` enforcing $X-Y = D/W$, $XY = Z/W$. Linear combinations (`1,847` and `7,585` negs at `L120`) and Bernstein lifts `bern(h, k)` for $k=1,2,3$ (`565..1,648` negs at `L122`) all FAILED to eliminate negative coefficients.

### Phase 4 — Dyadic Verifier, Norm-Polynomial Pivot & Angle-Bound Collapse (`L128–L189`)
- **`L128–L152`:** Built & `3x -I` verified `verify_hyp_atiyah_sutcliffe.py` (384-bit dyadic intervals across $\mathbb{H}^3$ $n=3..25$, symplectic ranks $1..17$, Tarłowski `H5` C3 failure & `H26` sign change controls, and `point-charges` 3-charge Hessian `[97 nonpositive, 8 positive]`).
- **`L137, L157` (Breakthrough #1 + Dead End #3):** On the $L=1$ slice (`reduce.py`), eliminated the quadratic root via norm polynomial $P = h_1(Z h_1 + D h_0) - h_0(W h_0)$: `h_1` had `0` negatives (`7,828` terms) and `P` had `138,048` terms with **only `32` negatives**, ALL at extreme $a$-degrees `28..30` (out of `31`). Tested Pólya multipliers $(1+x_i)^j$ ($j=1..7$ at `L157`) -> **FAILED** (no `SUCCESS`).
- **`L154–L172` (Full 5-variable lift + C++ `__int128`):** Built `interior2.py` (`6.5 MB` `poly{1,2,3}.dat`, `3x -I` SHA-256 `2f864107...`) and `conv.cpp`. Hit `rc=134 std::runtime_error: length` at `L156` (truncated `128 B` input read mid-pipeline); verified full file (`373,921` lines) at `L172`, revealing full norm polynomial $Q$: **`2,036,114` terms, `16,295` negatives**, ALL at high $a$-degrees (`21, 22, 23` out of `25`).
- **`L159–L175`:** Formalized 3-point C3 & norm-criterion lemma in `HypAtiyahSutcliffe.lean` (3 tactic fixes `L161, L167, L171` -> `0` axioms at `L175`).
- **`L180` (Dead End #4 — Loose $\lambda$-dependent bound):** Attempted downward $a$-transfer $a^k \le (2 + 3\lambda) a^{k-1}$ (`ans[i-1] += 2*ans[i]; ans[j] += 3*ans[i]`) -> **FAILED** (negative blowup `-3.28e17` at high $\lambda$-degree).
- **`L186` (Breakthrough #2 — Exact Fermat-angle bound):** Recognized that choosing $\gamma = \angle 243$ as the largest angle around interior point $4$ gives $2\alpha + \beta \le 2\pi \implies A = \tan(\alpha/2)\tan(\beta/2) \le 1+\sec(\beta/2) \le 3$, i.e., **`0 < a <= 2` independent of $\lambda$**! One edit `s/ans[j]+=3*ans[i];//` collapsed `16,295` negatives to **`after 2019607 negative 0`**!

### Phase 5 — Production Hardening, Cross-Check & Law-5 Audit (`L191–L221`)
- **`L195–L207`:** Replaced prototype with overflow-checked `verify_interior_c3.py` + `interior_product.cpp` (`3x -I` `factors{1,2,3}.dat` `d5562d57...`, `2,019,607` positive terms, `0` negative, `100,510` $L$-independent positive terms). Re-checked both Lean files (`0` axioms).
- **`L211–L221`:** Audited `Foundation-0/point-charges` `P_min` (explicit `[97, 8]` sign-change obstruction against naive C3 transfer) and cross-checked a rational interior quadruple (`D_4 = 455211/406679`) via two independent coordinate charts.

---

## Causal Attribution: Aletheia Mechanisms vs Incidental Factors

| Mechanism | Causal? | Concrete Evidence in Trace |
|---|---|---|
| **2-Point Portal Differencing (`Law 1`)** | **HIGHLY CAUSAL** | Comparing Portals 655 & 659 + `fc-palomar-proofs` (`L016–L031`) immediately isolated fixed $\binom{2k}{k}$ vs moving $\binom{sk}{k}$, preventing a false negative on Bala. |
| **Expectation-Mismatch Inversion (`SOP-25`)** | **HIGHLY CAUSAL** | Refusing to wave past `7,672` negatives (`min=-1662`, `L104`) forced concurrence (`L114`); refusing to wave past `32` (`L157`) and `16,295` (`L172`) high-$a$-degree negatives exposed the $a \le 2$ angle symmetry (`L186`). |
| **Steelman Before Falsifying (`Law 2`)** | **HIGHLY CAUSAL** | Scanning $c \in [-64, 64]$ (`L035, L042`) to steelman a rescue constant for $s=3$ transformed a numerical $s=3$ counterexample (`18460`) into a global iff theorem over all $(c,s) \in \mathbb{Q} \times \mathbb{Z}_{\ge 1}$. |
| **Zero-Shared-Code Exact Oracles & Negative Controls (`Law 3`)** | **HIGHLY CAUSAL** | `3x -I` parity, Tarłowski `H5`/`H26` controls (`L136, L143`), dual-chart rational witness `455211/406679` (`L221`), and explicit `__int128` overflow bounds (`L196`) caught bugs immediately without false positives. |
| **Full-Text Prior-Art Audit (`Law 4`)** | **HIGHLY CAUSAL** | Fetching Svrtan 2014 (`L064`) and `open-math-agents#343` (`L086`) prevented two overclaimed novelty statements (`n=3` and $m=2$) mid-flight. |
| **Missing `sympy` (`L095`)** | **INCIDENTAL (beneficial)** | Forced lightweight sparse-dict Python + C++ `__int128`, which scaled cleanly to `2.03M` monomials under `~1 GiB` RAM where `sympy` would have OOM'd. |
| **`conv.cpp` `rc=134` (`L156`) & Lean tactic retries (`L069, L161..171`)** | **INCIDENTAL** | Routine execution friction resolved within 1–2 turns without changing mathematical direction. |

---

## Generalizable Discovery Operators for Aletheia (`SOP-21` Kaizen)

1. **`OP-NEG-LOCUS` (Negative-Monomial Exponent-Locus Diagnostic):** Whenever a positivity certificate fails with a small fraction of negative terms (`32/138,048` or `16,295/2,036,114`), immediately print the **exponent bounding box of the negative support**. Concentration at the upper face of one variable (`a ∈ {21..23}` of `25`) is a deterministic fingerprint of an **unused symmetry-breaking compact upper bound** (`S_3` angle sorting $\implies a \le 2$), NOT a need for higher-degree Pólya/Bernstein multipliers.
2. **`OP-SLICE-FIRST` (Codimension-1 Reduced-Slice Prototyping):** Fixing $L=1$ in `reduce.py` (`138K` terms in Python) discovered BOTH the norm-polynomial structure AND the upper-$a$ negative locus `30x` faster before paying the 5-variable C++ convolution cost (`2.03M` terms).
3. **`OP-STEELMAN-DEFORM` (Parameter-Space Rescue Scan $\to$ Global Iff):** On any suspected impossibility wall ($s=3$), systematically scan deformation parameters ($c \bmod p$, $c \in [-64,64]$, rational denominators) *before* stopping at a single counterexample — turning a witness into a global uniqueness/classification theorem.
4. **`OP-DUAL-CONTROL-GATE` (Mandatory Known-Failure Calibration):** Embedding known failure witnesses (`H5` C3 failure, `H26` sign change, `m=1, s=3, \Delta=18460`) inside the same verification harness as positive claims eliminates silent sign/indexing errors at near-zero cost.
5. **`OP-INDEPENDENT-AUDIT-PASS` (Two-Phase Proof + Adversarial Audit):** Separating the discovery sprint (`ext_astra_track1a_aty_bala.log`) from a cold second audit pass (`verify_bala_audit.py` / `verify_boundary.py`) caught the exact `c=0` exception and `-42/13 -> -112/13` slip that the discoverer missed in flow state.
