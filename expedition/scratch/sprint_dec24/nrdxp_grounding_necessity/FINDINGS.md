# LPI-342 · nrdxp/grounding-necessity

- `main@1e8cddc0` · 21 commits, 25 tracked files, 0 other branches/PRs/issues/tags/releases, 1 identical-head fork. Public author scan 100 repos and 2 orgs. Direct sibling `Cyphrme/factoring-trust@6d4a9286`.
- **PASS** CPU only, pinned Lean 4.29.1 build and kernel replay, 339 declarations and 36 headline theorems, 0 custom axioms/admissions. Exact oracle checked 3,329 grid cases plus witnesses, with byte parity across 3 isolated runs and two strict/optimized runs.
- **N0 · bare operator** `P.prob (x, y, z) * P.margY.prob y = P.margXY.prob (x, y) * P.margYZ.prob (y, z)` ⇔ row-stochastic factorization ⇔ $I(X;Z\mid Y)=0$ (`checkout/Grounding/Defs.lean:214`, `:337`, `checkout/Grounding/InfoTheory.lean:597`).
- **N0 · budget** `I P.margXZ - I P.margX_Y ≤ I_cond P.margXYE`; with $X\to(Y,E)\to Z$, strict gain forces $I(X;E\mid Y)>0$ and incoming budget is $\le\ln|\mathcal E|$ (`checkout/Grounding/GroundingBounds.lean:85`, `:94`, `:101`).
- **N0 · exact saturation** $I(X;E\mid Y)-[I(X;Z)-I(X;Y)]=I(X;(Y,E)\mid Z)$. Equality iff $X\to Z\to(Y,E)$ also holds. `sideBudgetGap`, `sideBudgetEquality` compiled (`Independent.lean:15`, `:24`).
- **N0 · adaptive** $I(X;Z)-I(X;Y)\le\sum_t I(X;O_t\mid Y,T_{t-1},A_t)\le n\ln|\omega|$ under closed actions and full-history output closure (`checkout/Grounding/GroundingBounds.lean:167`, `:230`).
- **N0 · falsifier** Fair $X,S$, $A_1=S$, $O_1=X\oplus S$, $A_2=S$. Full prefix yields $I(X;O_1\mid A_1)=1$ bit, $I(X;A_2\mid A_1,O_1)=0$. Omit $A_1$ and $I(X;A_2\mid O_1)=1$ bit (`verify_exact.py`).
- **N0 · decoder** One-coordinate XOR log loss $\ln2\to0$ at fixed total MI $\ln2$ (`checkout/Grounding/Refinery.lean:184`). Dropping `CoversSupport` makes $q=(1,0)$ appear to beat entropy on a fair label via totalized log zero (`:33`, `:39`).
- **N0 · support** $H(\varphi\mid R)=0\iff\mathrm{DeterminedOnSupport}$. Full support is needed to infer global determination. Positive exact binary floor $c=\sum_r\min(p(0,r),p(1,r))$ when support contains a conflict (`checkout/Grounding/Bridge.lean:128`, `:150`, `:162`).
- **N0 · document fixes** Companion uses certifiability *given context*. Specify full-input Bayes performance at `checkout/docs/paper.qmd:214`, and condition persistence on whether new data entered at `:79`, `:394`. Queued locally, awaiting PI sign-off for any external action.
- **N1 · transfer candidates** Aletheia/oracles and Passive Hardware MCP complete-prefix logs, SiliQuant/Weft and CrystalSpec posterior-preserving fibers, EIM-1 timing/order erasure. Stage-1 kill gates in [inversion](SOP27_INVERSION.md). **N2** unclaimed.
- Turn-0 RAG 1/7 pillar regex matches, 8 archival hits. Link DAG 358 nodes and 457 forward edges. Publisher access gaps and full Quarto rerender unverified. Standalone Figure 1 rebuilt.
- [Detailed receipt](../NRDXP_GROUNDING_NECESSITY_RECEIPT.md) · [Raw interposition](INTERPOSE_RAG.json) · [Public link DAG](LINK_DAG.json) · [Checksums](SHA256SUMS)
