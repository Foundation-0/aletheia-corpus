A working proof gives $C_{95}\le 24895/19996$ for all finite sequences of nonnegative real pairs with $u_i+v_i\le1$. This improves [Xu's $249/200$](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7) by exactly $1/999800$.

At $Q=4999/100$, moving the anchors gives continuous comparison coverage while preserving the winding grid. A residual full-period overrun of at most $1/100$ produces a retained descent in the negative case. The joint reference deficits provide the remaining junction margins.

The [revised manuscript and certificate](https://github.com/Foundation-0/math0/tree/2cdaf2961323da375650f5f7c950214650600249/teorth_c95a) develop the sequence argument from the strip reduction through both exit cases, building on Jing Qian and Jiarui Xu. All five minor findings of the blinded read-only audit were addressed.

The Python checker verified 1,656 checks, including three exact interval bounds for continuous anchor coverage, 99 descent contradictions and 36 antipodal systems. All 22 negative controls failed verification. The modified long-edge threshold produced a counterexample to the descent classification under its stated advance bounds. Three isolated Python runs produced identical output. Z3 returned `unsat` for all 45 additional linear arithmetic queries.

AI assisted with the mathematics, writing and verification code. The all-length path argument remains a working proof pending human review.
