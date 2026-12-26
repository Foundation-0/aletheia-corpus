# ASTRA M1 · Unique Barba completion · Direction B · 11 December 2026
Local commit `8781a397dd4a0f1bd58ff8a72a8e760596997cbb` at `[REDACTED_SECRET:unix_home_path]/Projects/astra-m1-stepanov`. No push or PR.
Let $M(n)$ maximize rows of $X\in\{\pm1\}^{m\times n}$ with $|x_i x_k^T|\le2$ for $i\ne k$.
For $4\mid n$, $n\ge8$, $M(n)\le n+1$. Equality holds iff a Barba matrix of order $n+1$ exists.
For every input with $m=n+1$, put $p_i=\prod_j X_{ij}$, $v_j=\prod_i X_{ij}$, $s=Xv$, $r=\sum_i p_i$.
$Y=[\operatorname{diag}(\operatorname{sgn}s)X\mid p]$, $YY^T=nI+J$, $X^TX=nI+vv^T$, $r^2=2n+1$, $s_i^2=2(n+1)-2p_i r$.
The switches and extra column are each unique up to global sign. A five-row counterexample at $n=4$ is formal.
Key step for $R=X^TX-nI-vv^T$, $T=\sum_{jl}|R_{jl}|$, $S=\sum_{jl}R_{jl}^2$ is $4\|Rx_i^T\|^2\le T^2+2S$.
$M(2^t)=2^t$ for $t\ge3$. $M(n)=n+1$ at $n\in\{12,24,112,264,760\}$. Each has a Lean witness.
Law 4 grades the classical parity estimate and known orders N0. Reverse completion and the dyadic consequence are N1 candidates.
Priority unconfirmed. No N2 claim, no sufficiency from squareness alone, no resolution of P562 at 607. See PROOF.md and README.md.

```text
Lean 4.36.0, Pure Init, CUDA_VISIBLE_DEVICES="". Each Lean command used flock -w 900 /tmp/astra_lean_pool.lock.
lake build RC=0   Build completed successfully (46 jobs).
#print axioms [] 246/246 (Astra 108, CoreInit 138)
environment theorems=401 axioms=[] Prop_binders=379 unused=0
'Astra.Frame.unique_completion' does not depend on any axioms
lake env leanchecker --fresh Astra --verbose RC=0 sampled_peak_KiB=1005724
python3 -I -B | python3 -I -O -B | python3 -I -B -W error   all RC=0, discovery identical, 0 bare asserts
R4 PASS cases=16 explicit=6 explicit_pairs=2909868
R5 PASS leaves=148 encoding=13 geometry=228 killed=389/389   R5 rejected 11 of 11
sha256sum
b263448419197e69a3478fb0214b05c7cd89a64c47bfe8de8a7b031a28a83719  SHA256SUMS
9b02b43f1606101983268bfc6a85af232d639ff8090dffc29cafeaeea97b96c5  Astra/Rigidity.lean
e4fea69398b98c2731dff0a955e1e33c6b996635c32c22e0f9452b5100d0c761  Astra/Uniqueness.lean
4adc751224aa95b1212919be4a4a4503ee9fc4734bf2f400d90471ed124d27d9  Astra/Results.lean
7533c3bd3e53065ab937930e98199f24aff60c1e1b6a54ab5195081a26ce958d  certificate.json
e7330271602d042ce363e5e0c19d1b718044ebfa9272b2d7de553729d0da307b  discover.py
0b35e039a9f7bc9a6cb5e3450b53c4ac3383fd4f5d2cb79eb6163cfe2bfa4edd  verify.py
cae9a9a9463238f53f62f4c9f75618059435ebfe99c549469419de0e287aabe4  rigidity_tests.py
1f49795b2a38c817e54680eda0a1da062a5dbe3a8ebf4577f9401d1ffaec4408  verification/axioms.log
a43359a5fe532f8df51db8336b137830e8cf1ea03e16f6e195f6da6014be3236  verification/fresh.log
```
