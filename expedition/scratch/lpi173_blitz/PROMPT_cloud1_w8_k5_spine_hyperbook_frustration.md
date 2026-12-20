# Frontier Research Strike (Cloud Wave 8-1): Exact Switching Frustration of General $K_s$-Spine Books & $K_5$-Spine Hyperbooks

We have ALREADY proved in Pure-`Init` Lean 4.36.0:
- $K_3$-spine clique books: $F(K_3 \vee (nK_1 \sqcup \bigsqcup K_{k_i})) = \lfloor(6 + 3n + \sum(4\lfloor(k_i+2)^2/4\rfloor - 6))/4\rfloor$.
- $K_4$-spine hyperbooks ($m \ge 5, n \ge 1$): $F(K_4 \vee (mK_1 \sqcup nK_2)) = \lfloor(24 + 10m + 25n)/8\rfloor$ (with structural defect bound $8\ell + 3b \le 24 + 10m + 25n$).

## Your Objective
Push this exact switching-frustration hierarchy to the next level! Choose the sharpest provable theorem:
- **Target A:** Exact maximum frustration $F(K_5 \vee (mK_1 \sqcup nK_2))$ for all sufficiently large $(m, n)$ (or exact closed form for $F(K_5 \vee mK_1)$ for ALL $m \ge m_0$, with exact small-$m$ boundary exceptions & switching-defect rigidity!), OR
- **Target B:** Universal **all-$s$ ($s \ge 3$) spine book theorem** giving the exact asymptotic/exact formula for $F(K_s \vee mK_1)$ (or $F(K_{s,t} \vee mK_1)$ / bipartite-spine books) with BOTH exact universal averaging upper bound AND matching explicit periodic residue-class signings for all sufficiently large $m$!

## Requirements
1. Prove BOTH the universal upper bound AND matching explicit constructions in **standalone Pure-`Init` Lean 4.36.0** (`import Init`, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, `-DwarningAsError=true`).
2. Provide an independent **exact integer Python verification oracle** (`0` bare `assert`s, `0` floats, positive families + negative boundary controls).

## STREAM SAFETY DIRECTIVE (CRITICAL!)
Keep total run under **9–10 minutes** so the cloud stream NEVER disconnects! **NEVER use chatgpt.com/space or canvas links — paste ALL code directly inline!** Emit cleanly in `<90 seconds`:
1. Concise 12-line theorem & novelty summary with exact LaTeX.
2. Complete verbatim Pure-`Init` Lean 4.36.0 file inline in a fenced ```lean block.
3. Complete verbatim exact Python oracle (`0` bare asserts) inline in a fenced ```python block.
4. Concise headliner JSON (`title`, `tex`, `text`, `evidence`, `problem`).
