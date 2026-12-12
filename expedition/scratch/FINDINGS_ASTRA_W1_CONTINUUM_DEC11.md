# ASTRA W1 • Continuum • 2026-12-11
`https://github.com/Foundation-0/continuum.git` • `feat/astra-w1-causal-gram` • local only
Commit `efb30617093b0facfc80b03941837d366901a429` on main `d02c95b9885e0f3af26aae043f353433c181da2f`
Package `packages/causal-gram/` • no push or PR

**Law 4 / N1** — constructive finite Minkowski inversion and ambiguity certificate. No priority or continuum-limit claim.
Compared continuum #42–43 (Euclidean Caelis, moments and chirality), ground0 fe1284d8 and verge fd48e344.
For dimensionless $X_i=(t_i,x_i)$, $\eta((t,x),(s,y))=ts-x\cdot y$, $Q(v)=\eta(v,v)$ and $D_{ij}=Q(X_j-X_i)$.
For $\sum_i w_i=0$, $P=\sum_i w_i X_i$, $\tau=-w^\top D w=2Q(P)$ and $\Delta_{ij}=(Dw)_i-(Dw)_j=2\eta(P,X_j-X_i)$.
Given $a\prec b$, $\exists k,\ D_{ak}\ne D_{bk}$ iff some balanced probe has $\tau>0$. Put $r=X_b-X_a,\ s=X_k-X_a$.
Use $P=r$ for $D_{ab}>0$. For $D_{ab}=0$ use $c=D_{ak}-D_{bk}\ne0$, $P=(1-D_{ak})r+cs$, $Q(P)=\Delta_{ab}=c^2$.
Then $i\prec j\iff(D_{ij}\ge0\land t_j>t_i)\iff(D_{ij}\ge0\land\Delta_{ij}>0)$, including nonzero null separation.
For $i\notin\{a,b\}$, $i\ne j$, both orders fit the same $D,a\prec b$ iff $D_{ji}\ge0$ and rows $a,b$ agree. Use $X'_i=X_j\pm r$.

Lean 4.36.0 pure Init, integer coordinates, arbitrary d. Locked `lake build` RC=0, 22 jobs, zero warnings.
`#print axioms` 157/157 [] (70 adapted ground0 arithmetic, 87 additional). Live audit 106 Prop hypotheses, 0 unused.
Locked `leanchecker --fresh CausalGram` RC=0. Repository tests 18/18. Clean worktree.
R4/R5 Python 3.14.8 Fraction, independent stdlib, zero bare asserts, floats or true division.
`-I -B`, `-I -O -B`, `-I -B -W error` all RC=0, byte-identical stdout. 1,614 moments, 7,503 directed queries.
1,755 arrow calibrations, 128 synthetic probes, 32 null slides, 16/16 mutants rejected at intended checks.

**SHA-256**
`0709dc44d7e15e5b390ee9bfb065473710b8038e023a2f8f6fa08805fdafc657`  all changed files¹
`1a8f95b5b50f04f6feb9127e5e29ef0d30717fd76dfef768a769550c818d43bc`  CausalGram/Inversion.lean
`669c71f89b8f855ff89a1706f5b419edf38b2efa7ae2f42ffc92b6fab1c49792`  CausalGram/Ambiguity.lean
`52c799cf55a4bf9c6703f0b7f26908a3ed63a91f28750a5c2ea956e12b0af112`  verify_causal_gram.py
`75b79e3eb14915e0b49432a34a4236e8b680cfa1bf6fe74a673bcccb00364694`  oracle stdout
`bd202700d64746532b88ed74d5ac28c8061ada27c5b1c8b4732812eb1e6ac030`  VerifyAxioms.lean stdout
¹ From repo root run `git diff --name-only -z HEAD^ HEAD | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum`.
