## Q3 for even targets
Let $F_{1/2}(n)$ be the largest size of a subset of $\{1,\ldots,n/2\}$ with no subset summing to $n$. Q3 asks whether $F_{1/2}(n)=\lceil n/6\rceil+1$ for every even $n\ge32$.
* **Finite range.** `verify_erdos361_wall.py` confirms the formula for every even $32\le n\le112$. The search checked each witness and never hit its node cap. The largest case took 24,826,014 nodes. Below 32 the exceptions are $2,12,16,18,22,24,30$, with maxima $1,4,5,5,6,6,7$ respectively. For example, $F_{1/2}(42)=8$. The scale is $n/6$ because the interval ends at $n/2$.
* **Large even targets.** [Theorem 1 in solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/28328e8583185b3f38cab3461e26904882330fcc/results/erdos-361-critical/PROOF.md) gives a written proof for all sufficiently large even $n$. Use the inclusive cutoff $N=n/2$ and $k=2$. Since both 1 and 2 divide $n$, the least nondivisor exceeds 2. The second case gives $N-\lfloor(n-3)/3\rfloor=\lceil n/6\rceil+1$.
* **Remaining range.** We need an explicit threshold $n_0$ for the written proof and a proof or exact check for every even $114\le n\lt n_0$.

The odd-target theorem is separate. For fixed $0\lt c\lt 1$ and sufficiently large odd $t$, the evens up to $\lfloor ct\rfloor$ form the unique largest set avoiding the sum $t$. The companion Lean proof of `Erdos361OddTarget.matijasevick_conjecture_9_4` discharges the sparse Freiman lemma in `Conjectures.FreimanSparse` using Kneser's theorem. This gives no threshold for the even case.

An alternative route to the upper bound uses the charging lemma $q + r \le h + 1$ (with $h = \lceil N/3 \rceil$, $r = |A \cap [1, \lfloor 2N/3 \rfloor]|$, $q = |A \cap (\lfloor 2N/3 \rfloor, N]|$), checked independently by `verify_q3_and_neighbors.py` for $N = 24..30$ ($n = 48..60$).

The proposed inequalities $q \le h - \lceil (|T|+|U|)/2 \rceil$ and $|T| + |U| \ge 2r - 2$ both fail, and the bound $\max(\lceil |T|/2 \rceil, |U|) \ge r - 1$ fails at $N = 17$ with $A_{\mathrm{lo}} = \{2, 10, 11\}$.
