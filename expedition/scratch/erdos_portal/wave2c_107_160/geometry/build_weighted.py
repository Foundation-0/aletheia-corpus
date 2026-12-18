from pathlib import Path
doc = Path('cutoff.md').read_text().replace('2^{32}', '2^{22}').replace('65536', '2048')
i = doc.index('Put $M=')
j = doc.index('## A single')
doc=doc[:i]+r'''## Averaging the deficit count

Put $M=\lfloor s/2\rfloor$, $q=s-2M$, $u=\lfloor\sqrt s\rfloor$, so $u\ge2048$. Equation (2) of §3 gives for all integers $j,D\ge0$,

$$
N_j(D)=\#\{i:d_i\le D,\ M-l_i\le j\}\le\min(t,2j+20D+12).
$$

Here the distance to $s/2$ in that equation is $j+q/2$. The cost of a large deficit will turn out to decrease geometrically. We can therefore average the bound over all deficit cutoffs. Take $p=17/32$ and give the nonnegative integer $D$ probability $(1-p)p^D$, so $\mathbb E D=17/15$. The averaged count is

$$
W_j=\mathbb E N_j(D)=\sum_{M-l_i\le j}p^{d_i}\le\min(t,2j+35),
$$

since $12+20(17/15)<35$. We use $K=36$, so $K+6<u/48$.

'''+doc[j:]
i = doc.index('Let $S$')
j = doc.index('## When the number')
doc=doc[:i]+r'''Let $S$ be the ordinary mass. Every centre costs at most $R_{M-l_i}$. If $l_i-1\ge15s/32$, the better estimate

$$
\binom{s-2-d_i}{l_i-1}\le p^{d_i}R_{M-l_i}
$$

follows because removing one row at a time multiplies the coefficient by $1-(l_i-1)/n\le p$ at row $n\le s-2$.
The other centres have $j=M-l_i\ge s/32-2\ge s/33$. Throughout the support of the row, $z_v\ge(2v+1)/s$, so $R_j\le Pe^{-j^2/s}\le Pe^{-s/33^2}\le P/s$, the last step by $e^x\ge x^3/6$ and $s^2\ge6\cdot33^6$. Their total mass is at most $P$. Consequently

$$
S\le P+\sum_{j\ge0}W_j(R_j-R_{j+1})
\le KP+2\sum_{0\le j<\lceil t/2\rceil}R_j .
$$

The last step uses $W_j\le35+2\min(j+1,\lceil t/2\rceil)$. Also $2\sum_{j\ge0}R_j\le B/2+P$ by symmetry.

'''+doc[j:]
doc=doc.replace('Here $N_j\\le j+u/4$. To see this, discard at most $2(L+D)+K$ centres counted by $N_{L+D}$.', r'''Here $W_j\le j+u/4$. To see this, fix any $D\ge0$. From the centres counted by $N_j(D)$ discard those counted by $N_{L+D}(D)$, at most $2L+22D+12$ of them.''')
doc=doc.replace('Restoring the discarded centres gives $N_j\\le j+3L+2D+K+2\\le j+u/4$.',r'''Restoring the discarded centres gives $N_j(D)\le j+3L+22D+14$. Averaging yields $W_j\le j+3L+39\le j+u/4$.''')
doc=doc.replace('majorant $2j+K-4$', 'majorant $2j+35$')
Path('weighted.md').write_text(doc)
