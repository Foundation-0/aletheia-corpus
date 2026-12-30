# Exact definitions and prior art (primary-source verified, 2026-12-29)

## Sources fetched (read-only)
- Frederickson-Yepremyan, arXiv:2610.02177v1, "Generic solutions to symmetric linear equations" (HTML full text).
- Wayne Ge, arXiv:2607.15226v1, "The Kovari-Sos-Turan theorem for GF(q)-representable matroids" (HTML full text).
- Peng-Tesoro-Timmons, arXiv:1311.2985, "Bounds for generalized Sidon sets" (abstract; C_h[g] definition + Thm 2/3 statements).
- GitHub issue 1337isnot1337/solved-conjectures#3204 (body + owner comments 2026-12-27).

## Vec_q[H] and "linear copy" (FY Def 1.13 + surrounding text, verbatim key clauses)
- For bipartite H: `Vec_q[H] := {e_i + e_j : v_i v_j in E(H), i < j} subset F_q^k` (k = #vertices).
  For H = K_{s,t}: `Vec_q[K_{s,t}] = {e_i + e_j : i in [s] left, j in [t] right}`, s*t vectors in F_q^{s+t}.
- "these solutions are F-linearly generic if and only if phi is injective. Thus we can think of
  linearly generic solutions ... as ordered linear copies of this fixed linear configuration F in V."
- "A contains F as a subconfiguration, up to linear isomorphism."
- `ex_q(n,F)` = max size of host A subset F_q^n with no linear copy of F.
- CONSEQUENCE: a linear copy of Vec_2[K_{s,t}] in A is an INJECTIVE linear map
  phi: span(Vec_2[K_{s,t}]) -> F_2^n with phi(e_i+e_j) in A. span has dim s+t-1 (= rank M(K_{s,t})).
  Injectivity = faithful representation of the cycle matroid M(K_{s,t}) = AFFINE INDEPENDENCE of the
  s+t vertex labels. This is exactly Ge's Lemma 2.2.

## Ge Lemma 2.2 (verbatim) and Theorem 1.7
- Lemma 2.2: "if there is a linearly independent subset {p, v_2, ..., v_s, u_2, ..., u_t} of F^n such
  that p + v_i + u_j in B for all 1<=i<=s, 1<=j<=t, where v_1 = u_1 = 0, then M has an M(K_{s,t})-restriction."
  (B = Exp_q(A); for q=2, Exp_2(A) = A.) Edge vectors = p + v_i + u_j = a_i + b_j with a_i = p+v_i, b_j = u_j.
- Theorem 1.7: "For a prime power q and integers s,t with 2<=s<=t, ex_q(M(K_{s,t}); n) = O_{q,s,t}(q^{(1-1/s)n})."
- Simple matroid viewed as vector matroid on A subset F^n; every vector nonzero, no two scalar multiples.

## FY Question 8.4 (verbatim)
"For which values of s and t is the Kovari-Sos-Turan-type bound ex_q(n, Vec_q[K_{s,t}]) = O(N^{1-1/s}) tight?
 ... The simplest open case is when q=2, s=3, and t is sufficiently large, where we want to know if there
 exist F_2-linear configurations A subset F_2^n of size Omega(2^{2n/3}) with no linear copy of Vec_2[K_{3,t}]."
(NOTE: "F_2-linear configuration" = arbitrary subset A of F_2^n, NOT a linear subspace. In v1, Q8.4 sits in
 Section 8.2 "Lower bounds"; Section 8.4 is the rainbow Turan problem. The issue's "Question 8.4" = this Q8.4.)

## Reduction for the graph construction A_m = {(x,y,f(x,y))}, f = x^3 + x y^2 + y^3
- A linear copy of Vec_2[K_{3,t}] (WLOG translate so left vertex a_1 = 0): base points b_1..b_t in A,
  two nonzero shifts a_2=(al2,be2,ga2), a_3=(al3,be3,ga3), with a_i + b_j in A for i=2,3 and all j,
  AND {a_2, a_3, b_1..b_t} F_2-linearly independent in F_2^{3m} (affine independence with a_1=0).
- a_i + b_j in A  <=>  D_{(al_i,be_i)} f(x_j,y_j) = ga_i, where
  D_{(al,be)} f(x,y) = al x^2 + (al+be) y^2 + (al^2+be^2) x + be^2 y + f(al,be).
- So K_{3,t} (faithful) exists iff some pair of distinct nonzero shifts has >= t common solutions
  (x_j,y_j) with {a_2,a_3,b_j} independent. Dimension bound: needs t+2 <= 3m.
- "No-independence" (distinct-only, PTT C_h[g]) threshold: max #common solutions over distinct nonzero shifts.

## Conic degeneracy (exact char-2 computation)
- Projective conic al X^2 + (al+be) Y^2 + (al^2+be^2) XZ + be^2 YZ + c Z^2.
- Singular iff (for be != 0) t=al/be satisfies t^5 + t^4 + 1 = 0; t^5+t^4+1 = (t^2+t+1)(t^3+t+1) over F_2.
  Roots of t^2+t+1 live in F_4 (exist iff 2|m); roots of t^3+t+1 live in F_8 (exist iff 3|m).
- be=0 or al=0 conics are smooth rational curves (irreducible), NOT line pairs.
- Singular conic has nonzero linear terms => cannot be a double line => pair of distinct lines.
- gcd(m,6)=1 => NO singular conics => all irreducible => two distinct shifts meet in <=4 affine points
  (Bezout; common component only if proportional => same shift). Hence K_{3,5}-free (even distinct-only).

## Prior art / novelty baseline
- PTT arXiv:1311.2985: C_h[g]-set = A such that for any |X|=h and any {k_1..k_g}, some translate X+k_i not subset A.
  X,K are sets of DISTINCT elements; NO independence requirement. Thm 3 (projective norm graphs): C_h[h!+1]-sets.
  Norm-one set in F_{Q^h}, size (Q^h-1)/(Q-1). Q=2^m,h=3 => C_3[7] => K_{3,7}-free (distinct-only), size ~2^{2m} in F_2^{3m}.
  => the named Q8.4 case (t large) is NOT new for t>=7 (owner correction 2026-12-27).
- Thm 2 (PTT): C_3[3]-set in F_p^3, odd p, size >= p^2-p (K_{3,3}, odd characteristic only).
- STILL potentially new: explicit binary K_{3,5} (t=5<7) via the cubic graph A_m, gcd(m,6)=1; and the small-t
  boundary K_{3,3}, K_{3,4} over F_2 (open). Full Q8.4 classification open.
