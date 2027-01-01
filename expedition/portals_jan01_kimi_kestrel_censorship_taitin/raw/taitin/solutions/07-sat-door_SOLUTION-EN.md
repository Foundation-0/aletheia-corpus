# Solution 07 — The door of planted SAT and its median

**Ali Sheikh — co-authored Humanity**

## The solution

Planted random 3-SAT: the solution-count door (median near 10) sits between clause ratio α=5 and 6, not at the satisfiability threshold 4.26, where the median is 22–61.5. The median is computed before counting from the exact conditional first two moments in lognormal form, typically within about 10%.

## The bridge

Two questions, two doors: existence in unplanted formulas (4.26) and count in planted ones (5–6) are different scopes. Planting conditions the clauses, so assignments near the key survive more than 7/8; pair correlations near the key inflate the variance faster than the mean, which is why the median pulls away from the mean as n grows (median/μ at α=4.26: 0.674 at n=20 to 0.525 at n=32).

## Check it

Exact counting, n∈{16,20,24,28,32}, α∈{3,3.5,4.26,5,6}: median/lognormal 0.775–1.075 across twenty cells; mean |log(median/predicted)| 0.097 for lognormal against 0.176 gamma and 0.174 negative-binomial.

Every number reruns from `verification/`; see `VERIFICATION.md` at the root.
Reservations stand last, in `RESERVATIONS-EN.md` at the root.
