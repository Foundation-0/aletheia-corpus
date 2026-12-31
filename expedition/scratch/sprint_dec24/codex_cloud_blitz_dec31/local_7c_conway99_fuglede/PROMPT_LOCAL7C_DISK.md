# Local Disk Execution — Conway-99 & Fuglede M=144 Exact Obstructions
Write ALL outputs directly in your current working directory ([REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_7c_conway99_fuglede):
1. `LOCAL7C_CONWAY99_FUGLEDE_RESULT.md` (full rigorous proofs, exact bounds, counterexamples, N0/N1/N2 scope table)
2. `verify_local7c_conway99_fuglede.py` (100% exact stdlib int/Fraction, zero floats, zero bare asserts; verify under -I -B, -I -O -B, -I -B -W error with byte-identical stdout, 0 B stderr, PYCACHE=0)
3. `RECEIPT.md` (<=15 lines: 3-mode SHA-256, check counts, 0 B stderr, PYCACHE=0).

# Frontier Pure-Mathematics Challenge (Exact Arithmetic Only): Conway's 99-Graph (`srg(99,14,1,2)`) Mod-7 Code & Induced 9-Vertex / Rook-Grid Obstructions + Fuglede Spectral-Tiling $M=144$ Complete Cyclotomic Pattern Elimination

You are executing in a read-only cloud container. Deliver a self-contained, publication-grade research report + ONE complete, standalone, zero-float (`int` and `from fractions import Fraction` only, zero `ast.Pow`/`pow`) Python 3 verification script embedded in a single fenced `python` block named `verify_cloud7b_conway99_and_fuglede_m144.py`. Execute the script in your container before answering so every theorem, LP certificate, and combinatorial obstruction is 100% machine-verified!

## Prior Verified Breakthrough Leads (Complete, Rigorously Prove, Sharpen & Machine-Verify!)
A prior session uncovered the following exact structural leads before a network drop — verify EVERY claim independently from scratch, tighten any bound that can go even further, and deliver the COMPLETE proofs + standalone verifier!

### Part 1 — Conway's 99-Graph $G = \operatorname{srg}(99, 14, 1, 2)$
1. **Mod-7 Adjacency Algebra & 7-ary Code Obstruction:**
   - Verify the exact identity over $\mathbb{F}_7$: $(A - 3I)^2 = 2J$ (from $A^2 + A - 12I = 2J$!). Note the full row code contains $\mathbf{1}$, so derive the exact properties of its **self-orthogonal subcode** $C^\perp \cap C$ / $\mathbf{1}^\perp$!
   - Prove the exact minimum weight theorem: the 7-ary code has **minimum weight `14` or `15`**, and the ONLY surviving weight-14 codeword pattern (up to scalar multiple) has **seven `+1` and seven `-1` entries**! Test whether weight `14` can be eliminated or tightened further using exact integral eigenvector / intersection constraints!
2. **Induced 9-Vertex Obstruction (17 Edges Impossible!) & Sharpened Local Rook-Grid Bound ($\le 15$ Grids Per Vertex!):**
   - Prove the **Local Completion Forcing Lemma**: if 3 of the 4 edges needed to complete a rooted $3\times 3$ rook grid ($K_3 \square K_3$, 9 vertices, 18 edges) are present, the 4th is forced — a missing edge yields a short integral `-4` eigenvector whose support contradicts common-neighbor counts ($\lambda=1, \mu=2$)!
   - Extend to EVERY induced 9-vertex subgraph: prove every induced 9-vertex set in $\operatorname{srg}(99,14,1,2)$ has **at most `18` edges**, equality iff it is a $3\times 3$ rook grid, and **`17` edges is STRICTLY IMPOSSIBLE**!
   - Prove the **Sharpened Local Rook-Grid Upper Bound**: through any vertex $v$ (whose neighborhood $N(v)$ consists of 7 disjoint edges = 7 triangles with $v$, giving $\binom{7}{2} = 21$ pairs of neighborhood triangles), deviations from grid counts have zero sum at each of the 7 neighborhood triangles — ruling out `21`, `20`, `19`, `18`, `17`, AND `16` grids through $v$, proving **at most `15` rook grids pass through ANY vertex $v$**! (Check if exact block-counting / ILP / signed-deviation analysis sharpens `15` even further to $\le 14$ or lowers the global rook-grid count below $99 \cdot 15 / 9 = 165$!)

### Part 2 — Fuglede Spectral-Tiling Frontier at $M = 144$ (All 16,384 Cyclotomic Zero Patterns!)
For spectral/tiling subsets of cyclic group $\mathbb{Z}_{144}$ (`144 = 2^4 * 3^2`, 15 divisors, 14 proper divisors $\implies 2^{14} = 16,384$ cyclotomic zero patterns $\Phi_d \mid A(x)$ for $d \mid 144, d > 1$):
1. Implement a **100% exact finite elimination proof** over ALL `16,384` cyclotomic divisor patterns of $144$ using exact rational linear-program / Farkas dual certificates + residue-class divisibility counts (distinguishing Coven–Meyerowitz `(T1)+(T2)` patterns from non-CM patterns, e.g. the `527` non-CM survivors reaching the final residue check!).
2. Verify explicitly whether EVERY non-CM pattern is eliminated (or classify the exact minimal surviving patterns and exact six-element / `BH(6,3)` spectral witnesses at $M=144$!), with 100% exact rational/integer certificates verified by the standalone script!

## Output Format
1. Executive Verdict Table (Result | Verdict | N0/N1/N2 | Exact Witness/Bound)
2. Complete rigorous proofs (exact algebra, zero hand-waving)
3. Exact computational summary
4. Single complete standalone `python` script `verify_cloud7b_conway99_and_fuglede_m144.py` (100% exact `int`/`Fraction`, zero floats, deterministic stdout!).
