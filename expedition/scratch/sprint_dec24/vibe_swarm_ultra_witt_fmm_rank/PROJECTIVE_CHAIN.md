## A sublogarithmic bound by projective incidence

For primes \(p\ge5\) and integers \(2\le k\le p-2\), put \(m=\lfloor\log_k p\rfloor\). We prove
\[
 L_p^*\le 5m+20k+17,\qquad
 L_p^*\le 5\lfloor\log_2 p\rfloor+48.
\]
Taking \(k=\lfloor\log p/(\log\log p)^2\rfloor\) for sufficiently large \(p\) gives
\[
 L_p^*\le (5+o(1))\frac{\log p}{\log\log p}.
\]
These are upper bounds even in the plane-diagonal class.

**From incidences to tensors.** Choose a set of projective points \(s\), lines with normal vectors \(u\), and a specified subset \(E\) of their incidences. Suppose no choice of lifts to \(R=\mathbb Z/p^2\) preserves all specified incidences. For arbitrary lifted representatives let \(e_{su}=\hat s\cdot\hat u/p\bmod p\) on \(E\). The map
\[
  (v_s,t_u)\longmapsto (v_s\cdot u+s\cdot t_u)_{(s,u)\in E}
\]
cannot have \(-e\) in its image, since adding \(p\) times such corrections would give lifts. By linear duality there are weights \(w_{su}\) on \(E\) with
\[
 \sum_u w_{su}u=0,\qquad \sum_s w_{su}s=0,\qquad \sum_{(s,u)\in E}w_{su}e_{su}=1.
\]
Extend the weights by zero. For a nonzero row \(w\) with support indicator \(z\) and size \(d\), decompose \(\operatorname{diag}(w)\) into \(wz^t\) and \(w_j e_j(e_j-z)^t\) for the \(d\) supported indices, with \(e_j\) a coordinate vector. Attach first factor \(s\) to each product. The column balances give cancellation. The detector \(\sum_u(x\cdot u)b_uc_u\) is singular termwise because of incidence, the row balances and the zero diagonals of the correction products. Using integer vector lifts preserving zero coordinates, its divided pairing is the last displayed sum. Thus \(L_p^*\le |E|+\#\{s\}\).

**Forcing a radix step.** Use affine notation \(A_x=(x,0,1)\), \(B_x=(x,1,1)\). By a join or intersection we specify the incidences of the defining points or lines with the result. Merge repeated points, lines and incidences over the field. This can only reduce the cost, and any lift must still realize each specified construction. Every join below uses two distinct points modulo \(p\), and every intersection uses two distinct lines modulo \(p\). A unit two-by-two minor therefore determines the result over \(R\) up to a unit scalar.

Use \(A_0,A_1,B_0,B_1\) as frame. In any lift we may restore this exact frame by a projective transformation reducing to the identity. Indeed three frame vectors form a basis and the fourth has three unit coordinates in this basis, so a diagonal rescaling after the basis change suffices. Force
\[
 H=A_0A_1\cap B_0B_1,\qquad J=A_0B_0\cap A_1B_1,\qquad K=A_1B_0\cap HJ.
\]
Their coordinates are \((1,0,0),(0,1,0),(-1,1,0)\). For \(2\le i\le k\) force successively
\[
 A_i=A_0H\cap B_{i-1}K,\qquad B_i=B_0H\cap A_iJ.
\]
Then force the centers
\[
 \begin{aligned}
 D_0&=A_0J\cap A_1B_k,& C_0&=A_0J\cap B_1A_k,\\
 D_d&=D_0H\cap A_0B_d,& C_d&=C_0H\cap B_0A_d\qquad(1\le d<k).
 \end{aligned}
\]
Direct substitution gives \(D_d=(-d,-1,k-1)\), \(C_d=(-d,k,k-1)\) over either ring. In particular the center heights are finite, distinct and different from zero and one, since \(k-1,k,k+1\) are units. Neither of the two directions defining any grid point is parallel to the other, and the two oblique lines defining the initial centers meet the vertical because \(k-1\) is a unit.

Start at \(A_x\) for the leading base-\(k\) digit \(x\) of \(p\). Read the remaining \(m\) digits in order. For digit \(d\), project from \(A_x\) through \(D_d\) onto the other horizontal, or from \(B_x\) through \(C_d\) onto the other horizontal. The target coordinate is \(kx+d\), by the center formulas. Specify the collinear triple and the target's incidence with its horizontal. This construction is transverse because the center has height different from the source. Over the field the last target is the already specified zero point on its horizontal. Over \(R\) its forced coordinate is \(p\ne0\), a contradiction. This argument also covers a prefix already on the forced grid, for instance the first two digits forming \(k\).

**Counting.** Before the digit steps there are at most \(4k+5\) points. The initial six triples cost 18 incidences. Each new grid pair adds at most eight. The two initial centers add eight, their horizontal lines use \(2(k+1)\), and the remaining centers use \(6(k-1)\) more. This gives \(16k+14\) incidences in all. Each step adds at most a triple, and only the first \(m-1\) steps can require a new point and horizontal incidence. The total cost is at most \(4k+5+16k+14+3m+2(m-1)\).

**Binary specialization.** For \(k=2\) omit the extra grid pair and use \(T=A_0B_1\cap HJ\) together with \(H,J,K\). Force
\[
 C_0=A_0J\cap B_1K,\qquad D_0=A_0J\cap A_1T,\qquad
 C_1=C_0H\cap A_1B_0,\qquad D_1=D_0H\cap A_0B_1.
\]
Here \(T=(1,1,0)\), and the four centers have the same coordinates as before. There are twelve points and thirty-eight incidences. The lines \(A_0A_1,B_0B_1,A_0B_0,A_1B_1,HJ,A_1B_0,A_0B_1,B_1K,A_1T,C_0H,D_0H\) have respective specified degrees \(3,3,5,3,4,4,4,3,3,3,3\). Adding the same digit costs gives the second bound.

The certificate program `projective_chain.py` uses radices two, three and five where admissible at primes \(5,7,11,13,31,257,65537\). It merges directions by projective normalization, eliminates the incidence equations while tracking dependencies, verifies both balances and uses the plane row splittings to check actual tensor entries, partials and divided pairing. For example at \(65537\) in radix three it obtains 25 points, 26 lines, 95 specified incidences of derivative rank 94, and a length-102 cancellation of pairing one.
