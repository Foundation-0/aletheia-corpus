A working proof gives $C_{95}\le 24895/19996$ for every finite sequence of nonnegative real splits satisfying $u_i+v_i\le1$. The improvement over [Jiarui Xu's $249/200$](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7) is exactly $1/999800$.

At $Q=4999/100$ and $T=42$, the two 47-edge cycles and the 48-label winding grid use distinct spacings. Moving the anchors gives continuous comparison coverage. A full-period overrun of at most $1/100$ permits a retained descent in the negative case, and the joint reference deficits provide the junction margins.

The [proof and arithmetic certificate](https://github.com/Foundation-0/math0/tree/2cdaf2961323da375650f5f7c950214650600249/teorth_c95a) are available for review. The Python checker verified 1,656 checks, including three continuous anchor bounds, 99 descent contradictions and 36 antipodal systems. All 22 negative controls failed verification, including the altered long-edge threshold through the descent classification. Three isolated Python runs produced identical output, and all 45 additional linear real arithmetic queries returned `unsat`. The all-length path argument remains a mathematical manuscript pending human review.

A scan of 105 open catalogue pull requests found none touching the 95a page. The proposed catalogue entry retains the existing unstarred bound $19999/16000$ and records the new provisional value with an asterisk.

AI assisted with the mathematical argument, verification code and submission text.
