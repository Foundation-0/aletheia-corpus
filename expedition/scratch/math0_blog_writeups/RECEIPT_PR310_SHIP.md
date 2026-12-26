# SHIPPED | PR 310 | Corollary 2

[Commit 433237f5e94cfcf996dc2a7d099ee195a2684ce3](https://github.com/Foundation-0/math0/commit/433237f5e94cfcf996dc2a7d099ee195a2684ce3) on `study/erdos23-girth9-and-why-peels` updates all four sites and Section 7.
[Option 1 reply](https://github.com/Foundation-0/math0/pull/310#issuecomment-7952427021) links to Section 3.3. Both live files matched the gated text. Worktree removed.

Audited `paper.md` lines 390-470 and `V2_FINAL_AUDIT_ASTRA.md` lines 78-160. The written proof gives `ed(G) <= K_n eps^(1/3) N^2` with **K_7 = 864** and **K_9 = 2250**.
For n = 7, 9 respectively use (M,d) = (650,9), (2942,15), h = d eps^(1/3), eps_0 = (2dn^2)^(-3). Equality costs zero. Above eps_0 use N^2/2, covering N < n.

Chebyshev removes at most hN vertices. Bipartization would cost too little if the remainder were bipartite. At most two incidences per vertex force a shortest odd cycle of length n.
At most 2nhN further vertices lack two cycle neighbours. Only consecutive classes can be joined. Completing them costs at most (2n+3)hN^2/2.

Class size error is at most (3n+2)hN/2. Integrality gives hN >= 1 for positive eps. Move at most n(3n+4)hN/2 vertices. Each costs at most N edits.
All nine verifier runs passed, with 57/57 tamper rejections per self-test. Written proof only. Public apros and duplicate checks had zero warnings or failures. Zero hygiene matches.

## Private follow-up outside the pushed proof

A square-root bound follows by using the deletion only to find the cycle. Keep M as above and set h = n sqrt(2M eps). For h > 1/(2n^2) use N^2/2 < n^2 h N^2. Equality is unchanged.
Otherwise for positive eps, Chebyshev at h removes at most N/(2n^2). Steps 1 and 2 still apply since eps < 1/2 and the remaining minimum degree is at least (2/n - 1/n^2)N.

Count in G. Each cycle degree is within hN of 2N/n. Since this n-cycle is shortest in G, at most nhN vertices E lack two cycle neighbours. Partition all of G-E as in step 3.
Each vertex in E costs at most one cycle incidence. Thus sum_i |q_i - 2N/n| <= nhN + |E| <= 2nhN. Step 4 gives size error <= nhN and at most n(n+1)hN moves since sqrt(eps) N >= 1.

For each retained x in A_i, missing degree is q_i - deg_(G-E)(x) <= hN + |deg_G(x) - 2N/n| + |E|. Cauchy-Schwarz bounds the sum of absolute deviations by sqrt(M eps) N^2 <= hN^2.
Halving the missing degree sum and adding moves gives ed(G) <= [n(n+1) + (n+2)/2] h N^2. OPEN means unsettled in the report.
