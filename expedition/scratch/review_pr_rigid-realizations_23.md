All 744 finite certificate boxes, 128 uniform limiting boxes, G160 baseline replications, and stress completions pass independent exact arithmetic; the flaw sits in the written quantifier of §7 (`notes/tetrahedral-chain/PROOF.md:125–135`), which states the uniform $1000T$ rounding envelope over all $0 < s \le T$ without the scheduled lower scale bound $s \ge T^k$.

### What verifies cleanly

- **Static hygiene:** all seven Python files (`audit.py`, `check.py`, `check_baseline.py`, `check_chain.py`, `compare.py`, `family.py`, `generate.py`) contain zero bare `assert` statements and zero floating-point literals.
- **Finite certificate boxes (744/744):** independent BigInt interval evaluation and pairwise disjointness confirm every contraction bound strictly below 1: `certs/plus.json` (64 boxes, max $\le 2.70147\times 10^{-7}$), `certs/minus.json` (64 boxes, $\le 2.70292\times 10^{-7}$), `certs/g160.json` (144 boxes, $\le 9.22749\times 10^{-11}$), `64.json` (64 boxes, $\le 1.89647\times 10^{-7}$), and `408.json` (408 boxes, $\le 3.38378\times 10^{-9}$).
- **Uniform limiting boxes (128/128):** independent centered differences and fraction-free elimination reproduce a minimum center separation of $22104164487903377199/10^{20}$, maximum residual $8.5\times 10^{-19}$, maximum inverse norm $< 59.356$, and worst uniform contraction bound $< 0.000060781 \ll 0.01$.
- **Original G160 baseline and stress completions:** exact interval checks confirm all 132 placements (66 representatives and their reflections; $q_{\max} \le 498770/10^9$, nonedge squared-distance gap $\ge 1071943/10^{12}$, signed quadruple determinant $\ge 392354182/10^{12}$), all 10 stress completions ($\det R = -55440$ with ten nonzero order-four stress minors), and the orientation and $K_4$-free bounds `(2, 4, 16, 64)` and `(2, 4, 16, 48)`.

### Blocking issue: missing lower scale bound in `PROOF.md:125–135`

`notes/tetrahedral-chain/PROOF.md:125–127` asserts $\|F - F_0\|_\infty \le 1000T$ and $\|DF - DF_0\|_\infty \le 1000T$ whenever $|a|, |b|, |c|, |d| \le 2$, $|h|_\infty \le 2T$, and $0 < s \le T$ (and line 135 claims the same constants hold for all allowed $s, h$). That domain omits the lower scale restriction needed to bound the $1200g/s^2$ and $250g/s$ rounding terms on line 129.

Under `0 < s <= T` alone, take $k = 1$ with $T = 10^{-18}$, $z = T^k$, and $g = 10^{-42} z^2 = 10^{-78}$, and choose $s = 10^{-100} \in (0, T]$. The prescribed length $\sqrt{2}\,s$ rounds down to $0$ on the $g$-grid, altering the normalized fifth row $|e|^2 - 2$ by magnitude $2 \gg 1000T = 10^{-15}$.

`notes/tetrahedral-chain/family.py:23,45–54` is unaffected because it only constructs the scheduled scales $s_i = T^{k+1-i} \ge T^k$, which ensure $g/s_i^2 \le 10^{-42}$ as noted in §6 (`PROOF.md:121`); thus every generated chain and the verified lower bound survive unchanged.

**Required fixes:**
1. Quantify §7 (`PROOF.md:125–135`) explicitly over the scheduled scales $s_i = T^{k+1-i}$ (or include $s \ge T^k$ / $g/s^2 \le 10^{-42}$ along with the exact-$g$-multiple conditions on `AH` and `BH` from §6).
2. Fix the stale comment at `notes/tetrahedral-chain/generate.py:119` (`# Multiply every position in the proof by two.`): the moderate-scale `s = 1/1000` demonstration (`L = 1000`, line 120, matching `PROOF.md:137`) multiplies physical coordinates by `2000` (`2*L`), yielding $2a$, $2b$, $a+b+2000ic$, $a+b+2000jd$.
3. Note CI status: no GitHub Actions check run is recorded on this PR, so verification relies on offline runs (`audit.py`, `check_chain.py`, `check.py`, `check_baseline.py`).

### Cross-repository $K_5 - e$ Gram structure

The five-vertex, nine-edge support $\{O, V, Q, U, P\}$ (all pairs except $UP$) pins triangle $(O, V, Q)$ with squared-distance Gram matrix

$$G = \begin{pmatrix} 40000 & 20000 \\ 20000 & 21025 \end{pmatrix}, \qquad \det G = 441000000,$$

giving orthogonal heights $h_U^2 = 36/25$, $h_P^2 = 25$, and $\mu = 29$. Orthogonal decomposition relative to the pinned face yields the exact missing-edge equation

$$(D_{UP} - \mu)^2 = 4 h_U^2 h_P^2 \implies (D_{UP} - 29)^2 = 144,$$

whose two roots $D_{UP} \in \{17, 41\}$ correspond directly to the two support sign branches. That is the exact same pinned-face $K_5 - e$ Gram identity governing the nine-bar edge-split cell in `Foundation-0/incentre-lattices#117`, where the omitted pair obeys $(D_{23} - 1)^2 = 1 \implies D_{23} \in \{0, 2\}$.
