from pathlib import Path
d=Path('wt_math0/studies/erdos-open-progress')
p=d/'erdos-361/README.md'
s=p.read_text()
s=s[:s.index('## Open Question Q3')] + r"""## Q3 for even targets

Let $F_{1/2}(n)$ be the largest size of a subset of $\{1,\ldots,n/2\}$ with no subset summing to $n$. Q3 asks whether $F_{1/2}(n)=\lceil n/6\rceil+1$ for every even $n\ge32$.

* **Finite range.** `verify_erdos361_wall.py` confirms the formula for every even $32\le n\le112$. The search checked each witness and never hit its node cap. The largest case took 24,826,014 nodes. Below 32 the exceptions are $2,12,16,18,22,24,30$, with maxima $1,4,5,5,6,6,7$ respectively. For example, $F_{1/2}(42)=8$. The scale is $n/6$ because the interval ends at $n/2$.
* **Large even targets.** [Theorem 1 in solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/28328e8583185b3f38cab3461e26904882330fcc/results/erdos-361-critical/PROOF.md) gives a written proof for all sufficiently large even $n$. Use the inclusive cutoff $N=n/2$ and $k=2$. Since both 1 and 2 divide $n$, the least nondivisor exceeds 2. The second case gives $N-\lfloor(n-3)/3\rfloor=\lceil n/6\rceil+1$.
* **Remaining range.** We need an explicit threshold $n_0$ for the written proof and a proof or exact check for every even $114\le n<n_0$.

The odd-target theorem is separate. For fixed $0<c<1$ and sufficiently large odd $t$, the evens up to $\lfloor ct\rfloor$ form the unique largest set avoiding the sum $t$. The companion Lean proof of `Erdos361OddTarget.matijasevick_conjecture_9_4` discharges the sparse Freiman lemma in `Conjectures.FreimanSparse` using Kneser's theorem. This gives no threshold for the even case.

""" + s[s.index('Honest status:'):]
s=s.replace('Honest status: Q3 is reduced to', 'An alternative route to the upper bound uses').replace('machine-verified only for $N = 24..30$ ($n = 48..60$) and not analytically proved.', 'checked independently by `verify_q3_and_neighbors.py` for $N = 24..30$ ($n = 48..60$).').replace(' The sufficient-chain approach is too lossy — the upper bound is genuinely hard, which is consistent with Q3\'s open status in the source paper.', '')
p.write_text(s)
p=d/'erdos-616-644/README.md'
s=p.read_text()
s=s[:s.index('So $3/16')] + r"""### Comparing the integer bounds

For $r\ge3$, our theorem gives $5t\le r+4$ when $2\le t\le\tau$. Taking $t=\tau$ gives $\tau\le\lfloor(r+4)/5\rfloor$. The bound also holds when $\tau\le1$.

The [linear error proof in solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/28328e8583185b3f38cab3461e26904882330fcc/results/erdos-616-local-transversals/LINEAR-ERRORS.md) gives $\tau\le\lceil(r+2)/(5+10^{-8})\rceil$. The smaller leading coefficient narrows the open interval for the optimal asymptotic constant to $[3/16,1/(5+10^{-8})]$.

Rounding matters. Write $r=5m+j$ with $1\le j\le5$. Our bound is $m+1$. The other bound is smaller exactly when $m\ge(j+2)10^8$. The first such $r$ is $1{,}500{,}000{,}001$, at $j=1$. Before that, ours wins or ties. At $r=10$ the bounds are 2 and 3. At $r=1{,}500{,}000{,}000$ both give $300{,}000{,}000$.

[Exact checks](../verify_bounds_and_identities.py) cover all five residue classes. The same script checks the characteristic polynomials of the cycles $C_5$ and $C_7$, the product of the FCC and scaled BCC Gram matrices, and the Hadamard identity $H_4P=2PF$. These finite identities are independent of the transversal bounds.

### Further restrictions on constructions

""" + s[s.index('- **Universal $s$'):]
s=s.replace('Known bounds on the extremal $\\tau$, both established in this study; what is open is the constant between them:', 'This study gives the following bounds on the largest possible $\\tau$.')
p.write_text(s)
