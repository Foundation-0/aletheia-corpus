# How much additive information would a colouring need?

Write \(p=k+1\). An additive encoding chooses weights \(w_i\) in an abelian group and applies an arbitrary function to \(\sum_{i\in S}w_i\). The decoder may be nonlinear. For binary linear encodings we take the group to be a vector space over \(\mathbb F_2\).

**Results.** For \(k\ge 8\), even membership in a single \(S(k-1,k,2k)\) cannot be recovered from a binary linear encoding of rank less than \(2k-2\). At rank \(2k-2\) the only possible identifications on the middle layer are complementary pairs. The bound is sharp as an information restriction, conditional on existence. For general abelian groups a full colouring requires more than polynomially many sums as \(k\) grows. At \(k=16\) a full colouring would require at least \(4,960\) distinct triple sums, ruling out three or fewer additive measurements in \(\mathbb F_{17}\). The same triple bound holds for recognising just one class at that parameter.

## 1. An autocorrelation identity

Identify subsets with vectors over \(\mathbb F_2\) and addition with symmetric difference. Let \(W\) denote the middle layer, \(u=1_W\), \(X\) the indicator of a single system (extended by zero), and \(h=X-u/p\). Every smaller set has zero sum of \(h\) over its extensions by the design property. The analogous sum under every larger set vanishes by inclusion-exclusion over its complement.

For the unnormalized Walsh transform \(\widehat h(D)=\sum_S(-1)^{|D\cap S|}h(S)\), expand the sign as a sum over subsets of \(D\) with coefficients \((-2)^{|T|}\). The two zero-sum properties show that
\[
 \widehat h=(-2)^k h,\qquad
 h^2=\frac{k}{p^2}u+\frac{k-1}{p}h .
\]
This uses the Walsh idea discussed in [forum post 4769](https://www.erdosproblems.com/forum/thread/835#post-4769). We use it to count collisions at a prescribed difference. In fact
\[
 \sum_S h(S)h(S+D)
 = 2^{-2k}\sum_Z(-1)^{|D\cap Z|}\widehat h(Z)^2
 =\frac{k}{p^2}\widehat u(D)+\frac{k-1}{p}2^k h(D).
\]
The first equality follows on expanding and summing characters, and \(k\) is even. For \(|D|=2d\) put
\[
 P_d=\binom{2d}{d},\qquad M_d=P_d\binom{2k-2d}{k-d},\qquad
 e_d=\frac{(-1)^d}{\binom{k}{d}} .
\]
There are \(M_d\) ordered pairs \(S,S+D\) in \(W\). Also \(\widehat u(D)=M_d e_d\). To see this, sum the defining signs over \(D\) of size \(2d\) first. Each \(S\in W\) contributes the coefficient of \(z^{2d}\) in \((1-z^2)^k\), and \(\binom{2k}{2d} M_d=\binom{2k}{k}\binom{k}{d}^2\).

Let \(J_D=\sum_S h(S)u(S+D)\). The shell identity in [ANCHORS.md](ANCHORS.md) gives zero unless \(2d=k\), in which case \(J_D=(-1)^d\binom{k}{d}h(D)\). In particular, for a full partition the number of ordered pairs with difference \(D\) having the **same colour** is
\[
 \boxed{\quad M_d\,\frac{1+k e_d}{p}.\quad} \tag{1}
\]
Indeed sum the autocorrelation over the \(p\) centred indicators. The terms containing \(h(D)\) cancel, and on a pair in the layer the sum of the centred products equals the equality indicator minus \(1/p\).

## 2. A single class has no proper nonzero binary period on the layer

For a single system consider the number \(m(D)\) of ordered pairs in the layer at difference \(D\) for which membership differs. It equals the sum of squared differences of \(h\) on these pairs. By the preceding identities,
\[
 \frac{p^2}{2}m(D)= k M_d(1-e_d)+(k-1)p\big(J_D-2^k h(D)\big).
 \tag{2}
\]
For \(0<d<k\) and \(2d\ne k\) this is strictly positive. In the middle case put \(C=\binom{k}{k/2}\). Then \(M_d=C^2\), \(|p h(D)|\le k\), so positivity follows if
\[
 C(C-1)>(k-1)(2^k+C).
\]
At \(k=8\) the sides are 4,830 and 2,282. For even \(k\ge10\), \(C\ge 2^k/\sqrt{2k}\) by induction starting at 2, since \((k+1)^2>k(k+2)\) in the two-step comparison. Hence \(C(C-1)\ge 2^{2k}/(4k)>(k-1)2^{k+1}\). The strict inequality \(2^k>8k(k-1)\) starts at 10 and persists on increasing \(k\).

Thus every nonempty even proper difference separates membership somewhere. If \(X\) on \(W\) factors through a binary linear map, the kernel on the even-weight subspace has dimension at most one, and can contain only zero and the all-ones vector. This gives rank at least \((2k-1)-1=2k-2\). Conversely, quotient by the span of the all-ones vector and any odd vector. On \(W\) only complements are identified and they always agree, so a decoder exists for any complement-closed class. This says nothing about finding that class. In particular this theorem does not disallow an arbitrary nonlinear algorithm with no linear compression stage.

## 3. General abelian weights

Suppose two distinct \(t\)-sets have the same sum. Cancelling the intersection gives disjoint \(d\)-sets \(U,V\) of equal sum, \(1\le d\le t\). Put \(D=U\cup V\). For every \((k-d)\)-set \(Z\) outside \(D\), the blocks \(Z\cup U,Z\cup V\) have equal outputs. Counting both orientations in (1) forces
\[
 \boxed{\quad 2p\le \binom{2d}{d}\left(1+\frac{k(-1)^d}{\binom{k}{d}}\right).\quad} \tag{3}
\]
The same inequality holds for a decoder recognising just one class if \(2d<k\). Indeed, by inclusion-exclusion for containing \(U\) and avoiding \(V\), exactly \(\binom{2k-2d}{k-d}/p\) choices of \(Z\) give membership. They must give membership in both orientations. The entire count of ordered pairs both in the class is \(M_d(1+k e_d)/p^2\), by expanding \(X=h+u/p\) and using \(J_D=h(D)=0\).

Thus if (3) fails for every \(d\le t\), all \(\binom{2k}{t}\) sums are distinct. At \(k=16\) the right sides for \(d=1,2,3\) are \(0,34/5,136/7\), all less than 34. Hence the group must have at least \(\binom{32}{3}=4960>17^3\) elements. For all remaining \(k\ge16\) one can take \(t=\lfloor\log_4 k\rfloor\), since for \(1\le d\le t\) the right side is at most \(2\cdot4^d\le2k\) and \(2t<k\). The order is then at least \((2k/t)^t\), superpolynomial in \(k\).

The decoder may distinguish far fewer values than the group size. In particular this lower bound on the group order is not a lower bound on the number of colours.

The small boundary is genuine for the single-class statement about periods. At \(k=6\), taking \(D\) in a system \(S(5,6,12)\) makes the two terms on the right of (2) cancel, because \(20^2+20=5(64+20)\). The exact check in [check_syndromes.py](check_syndromes.py) generates such a system and verifies it by all five-subset extension conditions. For a **full colouring**, (1) by itself excludes all proper nonempty even periods for any \(k>2\), since \(e_d<1\).
