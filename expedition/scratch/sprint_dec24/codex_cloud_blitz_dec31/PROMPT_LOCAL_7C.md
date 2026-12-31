# Frontier Pure-Mathematics Challenge (Exact Arithmetic ONLY): Conway's 99-Graph Problem (`srg(99, 14, 1, 2)`) New Modular/Chain-Ring/Rook-Grid Obstructions + Fuglede $M=144$ Cyclotomic Obstruction

You are running on Codex Cloud with Python available. Use 100% exact stdlib integer/rational arithmetic (`int`, `fractions.Fraction`) — ZERO floating-point proofs!

## Part 1 (Primary Frontier Target): Conway's 99-Graph Problem `srg(99, 14, 1, 2)`
A Conway 99-graph is a strongly regular graph $\Gamma = \mathrm{srg}(99, 14, 1, 2)$:
- $v = 99$ vertices, degree $k = 14$, every adjacent pair has $\lambda = 1$ common neighbor (so every edge lies in a UNIQUE triangle, and the 14-vertex neighborhood $\Gamma(u)$ is $7 K_2$!), every non-adjacent pair has $\mu = 2$ common neighbors.
- Adjacency matrix $A$ satisfies $A^2 + A - 12 I = 2 J$, spectrum $14^1, 3^{54}, (-4)^{44}$.
- **Known Baseline (DO NOT merely repeat!):**
  - Prime-order automorphisms: only order 3 (with 0, 3, or 9 fixed points — Makhnev–Minakova / Behbahani–Lam) can exist; no involutions, no $p \ge 5$ automorphisms.
  - Over $\mathbb{F}_7$: note $14 \equiv 0$, $3 \equiv 3$, $-4 \equiv 3 \pmod 7$! So $(A - 3I)(A - 14I) \equiv (A - 3I)A \equiv 2J \pmod 7$, and `level-7` rank exclusions over $\mathbb{F}_7$ have been studied (e.g., ranks 28/30/32 exclusions via theta series / self-orthogonal codes / `<= 120` $3\times 3$ rook-grid $K_3 \square K_3$ subgraphs!).
- **YOUR FRONTIER MISSION ON `srg(99, 14, 1, 2)`:**
  Attack `srg(99, 14, 1, 2)` using **exact finite-ring / chain-ring ($\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/9\mathbb{Z}$, $\mathbb{Z}/49\mathbb{Z}$), local-triangle-incidence, and triple-intersection / Krein / root-lattice / rook-grid algebra**:
  1. **Exact Chain-Ring Lift Obstruction over $\mathbb{Z}/49\mathbb{Z}$ & $\mathbb{Z}/4\mathbb{Z}$:**
     Notice that for $p = 7$, the two non-trivial eigenvalues $3$ and $-4$ COLLIDE modulo $7$ ($3 \equiv -4 \pmod 7$) while separating at the **$\mathbb{Z}/49\mathbb{Z}$ Witt-carry level** ($3 - (-4) = 7$)! Similarly, over $p = 2$, $14 \equiv -4 \equiv 0 \pmod 2$ while $3 \equiv 1 \pmod 2$ (and mod 4, $14 \equiv 2$, $-4 \equiv 0$, $3 \equiv 3$)!
     - Derive the EXACT Smith normal form / elementary-divisor bounds of $A$, $A - 3I$, and $A + 4I$ over $\mathbb{Z}_2$, $\mathbb{Z}_3$, and $\mathbb{Z}_7$!
     - Derive EXACT constraints on the binary code $C_2 = \operatorname{row}_{\mathbb{F}_2}(A)$, the $\mathbb{Z}/4\mathbb{Z}$-lift / Witt-carry quadratic form, and the **$\mathbb{F}_7$ self-orthogonal code $C_7 = \operatorname{row}_{\mathbb{F}_7}(A - 3I)$** (exact dimension bounds, minimum weight, weight-enumerator divisibility, MacWilliams / Gleason / theta-series constraints!). Can you prove a **NEW exact rank exclusion** or **tighter upper bound on the number of $3 \times 3$ rook grids (`< 120`!)** or **new forbidden local 2nd-neighborhood / triangle-graph configuration**?!
  2. **Exact Local $7 K_2$ + $84$-Vertex Second-Neighborhood Algebra & Triple-Intersection Equations:**
     For any vertex $u$, $\Gamma(u) \cong 7 K_2$ (7 disjoint edges $e_1, \dots, e_7$) and the 84 vertices in $\Gamma_2(u)$ each have exactly 2 neighbors in $\Gamma(u)$ (forming a multi-graph on 14 vertices of 84 edges, 12 edges incident to each vertex, zero edges inside any $e_i$!).
     - Derive the EXACT integer triple-intersection & triangle-packing equations on the 84 vertices of $\Gamma_2(u)$, the exact relation between the number of $K_3 \square K_3$ rook grids containing $u$ and the triangle graph on $\Gamma_2(u)$, and prove the sharpest possible exact integer upper/lower bounds on local invariants (especially pushing below `<= 120` global rook grids OR proving a new exact modular congruence on the global rook-grid count $R_{99}$!)!

## Part 2 (Secondary Target — Exact Cyclotomic Check): Fuglede Spectral–Tiling Obstruction at $M = 144$
- For $G = \mathbb{Z}/144\mathbb{Z}$ (where $144 = 2^4 \cdot 3^2$, the minimal Coven–Meyerowitz threshold where $\Phi_d$ cyclotomic mask interactions become subtle):
  - Prove an exact algebraic/cyclotomic obstruction theorem in $\mathbb{Q}(\zeta_{144})$ (exact `int` polynomial arithmetic modulo $\Phi_d(x)$ for $d \mid 144$, ZERO floats!) characterizing which subsets $A \subset \mathbb{Z}/144\mathbb{Z}$ satisfy Coven–Meyerowitz (T1)/(T2) vs. fail spectrality/tiling, and identify exact minimal mask witnesses separating (T1) from (T2) or spectral from tiling!

## Strict Output Requirements
- Execute all exact integer linear algebra, Smith normal form, code-weight, local-graph, and cyclotomic polynomial verifications in Python inside your cloud container (100% exact `int`/`Fraction` arithmetic, ZERO floats).
- Be brutally honest on novelty (`N0` known literature vs `N1`/`N2` newly tightened bounds, new congruences, or new obstructions!).
- Return in your final response:
  1. **Executive Verdict Table** of all proved theorems, exact congruences/bounds, and minimal witnesses.
  2. **Complete, rigorous self-contained proofs**.
  3. **A complete, self-contained, zero-dependency Python 3 verification script** (`verify_cloud7_conway99_fuglede.py`) in a single fenced python code block runnable locally in `< 60s` with 100% exact arithmetic!


---
## LOCAL DISK RECOVERY INSTRUCTIONS (WRITE DIRECTLY TO DISK — ZERO STREAM DROP RISK)
Your working directory is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_7c_conway99_fuglede`.
Prior remote runs already uncovered strong exact results before their websocket disconnected. Build directly on the extracted notes below, independently recompute and verify EVERY theorem, counterexample, witness, and bound from scratch, and write your deliverables directly to disk in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_7c_conway99_fuglede`:
1. `LOCAL7C_CONWAY99_FUGLEDE_RESULT.md` — complete rigorous mathematical write-up with explicit exact certificates, honest `N0`/`N1`/`N2` tags, and minimal counterexamples/obstructions.
2. `verify_local7c_conway99_fuglede.py` — 100% standalone stdlib Python verifier (`int`/`fractions.Fraction` ONLY, ZERO floats, ZERO bare `assert` statements — use explicit `if not cond: raise RuntimeError(...)` so `-I -B`, `-I -O -B`, and `-I -B -W error` all pass identically with `0 B` stderr!).
3. Run `verify_local7c_conway99_fuglede.py` yourself under ALL THREE modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verify identical stdout SHA-256 and `0 B` stderr, and record the SHA-256 in a <=12-line `RECEIPT.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_7c_conway99_fuglede`.

### Focus Targets
Certify the Conway-99 local/eigenvalue obstruction and Fuglede M144 67-candidate exact divisibility/spectral pruning certificates.

### Extracted Prior Notes
### Extracted Notes from cloud7_conway99_fuglede.log (8 messages)
- I’ll check the matrix identities first, then work on the local graph and cyclotomic arguments in parallel. I’ll use the cloud runtime skill to check how I can run the exact Python verifier here.

- The first check found two corrections that affect the proof. Modulo 7 the useful identity is \((A-3I)^2=2J\), and the full row code contains the all-ones vector, so it cannot be self-orthogonal. I’ll derive the bounds for its self-orthogonal subcode and keep the two codes separate.

- I found a local obstruction. If three of the four edges needed to complete a rooted rook grid are present, the fourth is forced. A missing edge would produce a short integral \(-4\) eigenvector whose support contradicts the common-neighbor counts. I’ll check how far this extends to other incomplete grids.

- The obstruction extends to every induced nine-vertex set. Such a set has at most 18 edges, equality gives a rook grid, and 17 edges are impossible. I also have a candidate proof that no vertex lies in all 21 possible grids. I’ll check the finite cases and the counting argument separately.

- For \(M=144\), I have a finite proof strategy covering all 16,384 possible cyclotomic zero patterns. It uses exact linear-program certificates and a count of residue classes. I’ll rerun it with the graph checks in the same script and verify the six-element witness separating T1 from T2.

- The combined checks now give two concrete results. The 7-ary code has minimum weight 14 or 15, and the only surviving weight-14 pattern has seven \(+1\) and seven \(-1\) entries up to scaling. For \(M=144\), all 527 non-CM patterns that reached the final residue test were rejected. I’ll verify the proof details and the script’s end-to-end runtime.

- The local calculation rules out all 21 grids through a vertex. I also found a way to rule out 17 through 20 by tracking which pairs of neighborhood triangles fail to form grids. That gives a local upper bound of 16. It doesn’t lower the supplied global bound of 120, so I’ll report those separately.

- The block counts sharpen the local bound again, to at most 15 grids through any vertex. The key is that deviations from the grid counts have zero sum at each of the seven neighborhood triangles. That rules out five missing pairs and most ways to have six. I’ll include the surviving six-pair shape and the limits of the result.

### Extracted Notes from cloud7b_conway99_fuglede.log (8 messages)
- I’ll check the proposed claims from scratch, including which code the weight bound applies to, and build an exact verifier I can run in memory in the read-only container. I’ll use the cloud runtime skill to check the execution constraints.

- The first exact LP pass gives 2,093 patterns that meet both CM conditions at the certified size. Another 4,131 pass the initial size and divisibility tests. I’ll check which of those can support two sets that are spectra of each other, then test the remaining residue constraints.

- The stricter LP leaves 67 non-CM candidates. I checked the six size-12 cases by an exact clique search. Their maximum clique sizes are 8, 10, 10, 8, 8 and 9, so none admits a spectrum of size 12. I’ll also check the other sizes and the graph arguments independently.

- The graph check gives a short proof for 17 edges. A degree count forces a rooted grid with one edge missing, and that configuration produces an impossible integral eigenvector. I’m now checking the code’s small-weight cases and the separate argument needed to rule out 21 grids through a vertex.

- All 102 rejected code cases now have exact separating certificates. The only weight-14 pattern left is seven \(+1\) and seven \(-1\) entries. I also found that either surviving integral eigenvector must have a much more specific support, and I’ll state those necessary conditions separately from any existence claim.

- The verifier is running end to end in memory. Its graph checks include the all-21 case, which needs a separate argument because every deviation vanishes there. The size-six constructions also gave 58 distinct exact cyclotomic patterns.

- An extra weight-15 search sharpened the distinction between the two codes. The shifted row code has weight-15 generators, but the self-orthogonal subcode has no weight-15 word. I’ll include those additional certificates and rerun the combined script.

- The residue arguments and the clique searches agree on all 67 final candidates. I also checked the script’s syntax tree for floating-point literals and exponentiation. The expanded run is still processing the code certificates.
