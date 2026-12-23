This study gives the following bounds on the largest possible $\tau$.
### Comparing the integer bounds

For $r\ge3$, our theorem gives $5t\le r+4$ when $2\le t\le\tau$. Taking $t=\tau$ gives $\tau\le\lfloor(r+4)/5\rfloor$. The bound also holds when $\tau\le1$.

The [linear error proof in solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/28328e8583185b3f38cab3461e26904882330fcc/results/erdos-616-local-transversals/LINEAR-ERRORS.md) gives $\tau\le\lceil(r+2)/(5+10^{-8})\rceil$. The smaller leading coefficient puts the unknown optimal asymptotic constant in $[3/16,1/(5+10^{-8})]$.

Rounding matters. Write $r=5m+j$ with $1\le j\le5$. Our bound is $m+1$. The other bound is smaller exactly when $m\ge(j+2)10^8$. The first such $r$ is $1{,}500{,}000{,}001$, at $j=1$. Before that, ours wins or ties. At $r=10$ the bounds are 2 and 3. At $r=1{,}500{,}000{,}000$ both give $300{,}000{,}000$.

[Exact checks](../verify_bounds_and_identities.py) cover all five residue classes. The same script checks the characteristic polynomials of the cycles $C_5$ and $C_7$, the product of the FCC and scaled BCC Gram matrices, and the Hadamard identity $H_4P=2PF$. These finite identities are independent of the transversal bounds.

### Further restrictions on constructions
