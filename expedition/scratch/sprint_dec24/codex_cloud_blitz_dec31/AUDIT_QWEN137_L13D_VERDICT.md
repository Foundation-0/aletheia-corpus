Audit complete. Both files were read in full (REPORT.md: 1028 lines; verify_ski_diff_rings.py: 643 lines), every displayed reduction, bound, and modular identity was hand-checked, and the embedded script was confirmed identical to the standalone file (all 37 top-level definitions align at a constant +384-line offset). No files were modified.

VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 1 | P2: 2

## P0 — none

All headline claims are true and all certificates are structurally sound: the cube counts, the affine step bounds (including sharp `B`-only `n−4`), the 7-leaf divergence census, the 109,824-tree return exclusion, the 9-leaf `ZZZ` cycle, the type-strength classification, polynomial = Taylor for all primes/arities, and the Witt carry classification.

## P1 — one

**P1-1. REPORT.md:137 (§4.2, "N1 — Pure $S$"): the conservation law is false as stated; the proof's potential is not monotone.**
The paragraph claims that under a size-preserving step $S\,x\,y\,S \to x\,S\,(y\,S)$ the sum of right-edge counts over all leaves "increases by $|y|+2$", with "$x$ unchanged" and "each leaf of $y$ gains one right edge". Hand computation in the binary application tree gives the opposite accounting:
- leaves of $x$ **lose** one right edge each (from right child of $(S\,x)$ at right-depth 1 to left child of $(x\,S)$ at right-depth 0);
- leaves of $y$ are **unchanged** (right-depth 1 on both sides: `L,R` vs `R,L`);
- the final atom at right-depth 1 is replaced by atoms at depths 1 and 2 ($+2$), and the leading depth-0 $S$ vanishes.

Net change: $2-|x|$, not $|y|+2$. Explicit counterexamples, both inside the census range:
- $S(SS)SS \to SSS(SS)$ (4 leaves): right-depth sums $0{+}1{+}2{+}1{+}1 = 5 \to 0{+}1{+}1{+}1{+}2 = 5$, i.e. $\Delta = 0$ against the claimed $+3$;
- $S(S(SS)S)SS$ (7 leaves, $|x|=4$): $\Delta = -2 < 0$.

This is load-bearing: REPORT.md:141–148 excludes the 429 pure-$S$ eight-leaf trees solely via this lemma, and verify_ski_diff_rings.py:294–298 merely counts and skips them (no code certificate). The **theorem is nevertheless true**, with a one-line repair: use the sum of *total* leaf depths (path lengths). In $S\,x\,y\,S \to x\,S\,(y\,S)$: $x$-leaves drop $3\to2$ ($-|x|$), $y$-leaves stay at 2, the depth-3 head and depth-1 final atom are removed ($-4$), two new atoms at depth 2 are added ($+4$); net $\Delta = -|x| \le -1$. Size-preserving steps keep the leaf count fixed, so the context contribution is identical on both sides, and no return is possible. (Equivalently, the left-depth sum drops by exactly 2.) All downstream conclusions — the 8-leaf partition, the sharpness of the 9-leaf return minimum, and the "any size" claim — survive unchanged. Replace the potential and the increment; the N1 tag is then justified.

## P2 — two

**P2-1. REPORT.md:258 (§6, independent factorial count): "No multiple of $p^2$ occurs in the factorials" is literally false.** For $p=3$, $\alpha=6 < q=9$ gives $6! = 720 = 9\cdot 80$; for $p=2, n=2$, $4! = 24 \equiv 0 \pmod 4$. The correct statement — correctly implemented by the surrounding formula $\sum_\alpha \max(0, 2-\sum_i\lfloor\alpha_i/p\rfloor)$ and by `factorial_counts`/`matrix_counts` (verify_ski_diff_rings.py:465–497) — is that indices of valuation $\ge 2$ contribute zero, and among the *contributing* indices (valuation $\le 1$) no factorial product is divisible by $p^2$. Wording only; the count $2m+nm$ and all table entries are correct.

**P2-2. REPORT.md:380 (§9): dangling reference to RECEIPT.md.** The execution modes, common stdout digest, and source digest are said to be in `RECEIPT.md`, which is absent from the workspace (only `REPORT.md` and `verify_ski_diff_rings.py` exist). The execution record cannot be audited. Supply the receipt or drop the reference.

## Verification summary (hand-checked, per checklist)

**1. Combinatory logic.**
- Rule words/size deltas (§2 table): all six verified ($W$: $|y|-1$; $K$: $-1-|y|$; $S$: $|z|-1$). Bit characterization $e,d,r$ and subset counts $4,4,4,20,4,4,4,20$ (sum 64) recomputed by hand; matches `cube()`/`vertex()`.
- $W f(ab) \to fabab$ inversion (REPORT.md:44): correct; 4 leaves minimal.
- Affine bounds (§3): $n-1$ with $I$; $(n-2)_+$ / $(n-3)_+$ via the $2k+m \le n-1$ budget and the $\ge 3$-leaf $B/C$ residual; $\lfloor(n-1)/2\rfloor$ for $K$; $BK$ exclusion of $n-2$ (final $K\,a\,b$ vs $f(g\,x)$ shape) and $B$-only exclusion via the size-5 analysis of $BBBB$ predecessors — all correct. All 12 trees of the two backwards paths checked step-by-step (e.g. $B(BB)(BB)BB \to BB(BBB)B \to B(BBBB) \to B(B(BB))$; $B(BBKB)KBB \to BBKB(KB)B$), extension identities and seed heights 2/0 confirmed; edge cases $n=1..5$ match `bound()` (verify_ski_diff_rings.py:148–157). $WWW$ unique 3-leaf loop; $CCC$ correctly unsaturated (arity 3).
- $SK$ census: $2^n\mathrm{Cat}_{n-1}$ gives $2,4,16,80,448,2688,16896,109824$ ✓. The eight head steps $t \to \cdots \to S\,E\,(D\,E)$, the five-step $D\,x \to x\,V\,U$, the three-step $E\,y\,z$ expansion, $u \to t$, and the $\mathcal L$-induction (including the prefix case $(ab)yz$) all verified by hand; they match `infinite_family()` exactly. Head lemma commutation (0/1/2 copies for $K,S$, trailing args) and the return-exclusion induction are sound. The 8-leaf split $429 + 109{,}374 + 21 = 109{,}824$ ✓; the 21 listed residual trees all have 8 leaves and group $18/2/1$ ✓; forced-prefix spot checks (e.g. $S(SS)SSS(SK) \to SSS(SS)S(SK)$) confirm unique redexes. Grammar saturation: root-step closure for arbitrary derived trees (including extra-argument spines via child closure), monotone fixpoint, $|Q|(2+|Q|^2)$ bound, and the over-approximation direction (safe for exclusion) all verified; `excludes()` tests $q_v \ni v$ and $t \notin L(q_v)$ with the correct polarity. $ZZZ \to SZ(KZ)Z \to ZZ(KZZ) \to ZZZ$ ✓; one-step fixed-tree impossibility via the left-child size argument ✓.

**2. $\mathbb Z/p^2\mathbb Z$ differential rings.**
- Counts $p^{2m^2}, p^{m(m+1)}, p^{(n+2)m}$ and all six table rows recomputed ✓; gap equality iff $(p,n)=(2,1)$ via $p^n \ge 2^n \ge n+1$ ✓; non-Taylor congruent examples ($p b_1^2$ odd $p$; $2b_1b_n$ at $p=2,n\ge2$) verified, including why $p=2,n=1$ is exempt.
- Interpolation: $H_a$ is exactly 0 off-fibre (squared factor), $E_a = 1-(1-H_a)^2 = 1$ on-fibre — the $p=2$ edge case is genuinely handled (residue indicator alone can be 3 mod 4); matches `interpolation()` including the slope identity. Falling-factorial/binomial triangularity, unit-triangular basis change, $(2p)!$ divisibility by $p^2$, and the pivot-elimination image argument all correct (but see P2-1).
- Formal derivative counterexample $P = p(X^p-X)$, $P' = -p$ ✓ (including $p=2$); gradient-mod-$p$ descent via unit differences ✓; maximality converse: $\rho(t)=t(1-t^{p-1})^2$ retraction, extensionality on $J^d$, unary affineness via differences/polarization ($2c$ invertible, $p>2$; $p=2$ has no nonlinear unary maps), $t^p$ vs identity contradiction, and the final slope-forcing at $t=p$ — all verified; `differences()` exhausts all $p^p$ tables.
- Witt: $\tau$ well-definedness (binomial), multiplicativity, $\tau(a)^p=\tau(a)$ (Euler), ghost-polynomial addition/multiplication and the carry $\kappa$ with unreduced integer sum ✓; carry-free classification $1+s(p-1)$ and all six table entries ✓; the $x_i \in R$ refutation ($c_1=1, x_1=p$) ✓; duplication/addition separations at $p=2$ ✓.

**3. Code & scope integrity.** Zero floats (no `/`, no float literals), zero imports, zero bare `assert`s; `check()` raises under `-O`. Checks are non-vacuous (census counts, unique-slope, grammar-initial, matrix MP-closure and exact validity sets, covering condition for the 35 failing subsets, fuel exhaustion errors rather than verdicts). `inhabits(t, 0)` is a sound untypability test (failure occurs in occurs-checked inference). Full-strength counts $1,1,1,3,1,2,2,18$ independently recomputed by hand; matrix 1 refutes $T$ at $a=1,b=2$ by hand. Embedded script identical to standalone. N0/N1/N2 tags honest (the N1 tag at REPORT.md:137 is contingent on the P1-1 repair).

**Scope note:** this session has no execution tool, so runtime-only constants (78,654 DAG nodes; max heights 4/7/42; the 109,374 head-length histogram; the 21 individual grammar rejections; exact matrix validity sets) were audited for algorithmic soundness and non-vacuity of their checks, not re-executed. Every displayed identity and bound was hand-verified as requested.
