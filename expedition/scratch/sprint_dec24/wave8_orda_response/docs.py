from pathlib import Path
p=Path("SPEC.md")
s=p.read_text().replace("Cover each cluster", """The default partition uses only the projected keys for one head. Centre the keys in each node, project them onto the leading eigenvector of their scatter matrix and split at the median. Fix the sign by making the largest absolute coordinate positive and use a stable sort for ties. Stop at five entries or fewer. Overwrite penalties enter the score after grouping.

Cover each cluster""")
s=s.replace("For row $r$ of a projection",r"""For FP16 inputs, let $a,b$ be the separate block maxima of the absolute SiLU gate and up vectors. Replace a zero maximum with one. In FP32 form $v=(\mathrm{gate}/a)\odot(\mathrm{up}/b)$ and $s=ab$. Evaluate the normalised product as

$$
\frac{s v}{\sqrt{1+s^2\|v\|_2^2/64}}.
$$

Every component of $v$ has magnitude at most one. For finite half inputs, $s^2\le 65504^4$, within FP32 range. Apply the gain and shrinkage before rounding back to FP16. This protects the product and reduction, assuming the individual operands are already finite.

For row $r$ of a projection""")
s=s.replace(r'and $8g_{\max}\sum_b q_b\le32{,}767$',r'and $\lvert b_r\rvert+8g_{\max}\sum_b q_b\le32{,}767$')
s=s[:s.index('The CPU run certifies')]+r"""The verifier checks all 612 linear rows per checkpoint, including the four biases in the write gate. It also rounds each weight and bias to the nearest Q15.16 integer, with ties to even. Let $S=2^{16}$, $W_b$ be the integer weight blocks and $B$ the integer bias. Rounding a real input block of norm at most 16 increases its scaled norm by at most $\sqrt{64}/2=4$. Cauchy-Schwarz therefore bounds the absolute integer sum, including any partial sum, by

$$
S|B|+(16S+4)\sum_b\left\lceil\sqrt{\sum_i W_{b,i}^2}\right\rceil\le 32767 S^2.
$$

The verifier checks the last inequality with integers for each row. It assumes exact products and accumulation before rescaling. Intermediate rounding or saturation in a device kernel requires its own test. [README.md](README.md) reports the measured results.
"""
p.write_text(s)
p=Path("WHY_PEEL.md")
s=p.read_text()
s=s.replace(s.splitlines()[2], "CDQI keeps individual bindings in an archive because a fixed recurrent state can lose them. The CPU study tests which entries the model can skip and whether low precision preserves the bounds on its activations.")
s=s.replace('In the matched synthetic recall test', 'In the x86-64 reference run')
s=s.replace('All three baselines apply a squared ReLU feed-forward map to this test.', 'All three baselines use a squared ReLU feed-forward map.')
s=s.replace('half the target separation:', 'half the target separation by the triangle inequality.')
s=s.replace('and an identical unit-key overwrite incurs a penalty of six before length scaling.', r'and an identical unit-key overwrite incurs a penalty of $48(1/2)(1-1/2)^2=6$ before length scaling.')
s=s.replace('a common post-normalisation input norm of $54.5\\sqrt{64}$',r'a common post-normalisation input norm of $54.5\sqrt{64}=436$')
s=s.replace('There is a related length-weighting question in training.', r"""The output bound alone leaves the calculation exposed. An FP16 square can overflow before normalisation, making the reciprocal square root zero. Even the product of two finite operands can overflow. Dividing each operand by its own largest absolute component first bounds the product by one. The verifier carries the two scales through the denominator in FP32, as described in [SPEC.md](SPEC.md).

There is a related length-weighting question in training.""")
s=s[:s.index('## Law-4 scope')]+r"""## What the controls change

Grouping entries by key ID and overwrite status gives the screen information about the answer. A rejected singleton counts as much as a rejected full cluster in the old metric. The new partition splits projected keys along their direction of greatest variance. It stops at five entries per leaf or fewer. Each skipped entry now counts once, and the verifier also reports the cluster fraction for comparison.

Plain W4 matches W4-H64 on the nine 45,958-parameter checkpoints from 32 to 1,024 tokens under the paired recall check in [README.md](README.md). With width 64 and feed-forward input norms around 11.8 in the audit, the Hadamard rotation was unnecessary for recall. If spikes exhaust FP16 range or leave too little INT4 resolution for the other components, spreading the spikes could help. These runs establish no benefit in that regime.

## When can skipping entries pay for routing?

The crossover uses a separate bandwidth estimate for one attention layer. Let $N$ count archived entries and $d=128$ be the aggregate key width, with the same width for values. Counting a multiply and add as two FLOPs, the query-key dots and weighted value sum cost $4dN$ FLOPs. Reading both FP16 vectors costs $4dN$ bytes. At one FLOP per byte, a bandwidth limit of $B=300{,}000$ bytes per microsecond gives an effective rate of $B$ FLOPs per microsecond for this work.

Assume a skipped entry fraction $p=1/2$, bandwidth efficiency $\eta=17/20$ for surviving entries and $C=25$ microseconds for selection, metadata, reduction and launch. With no overlap, shared costs cancel. The dense and sparse times in microseconds are

$$
T_d=\frac{4dN}{B},\qquad T_s=C+\frac{4dN(1-p)}{B\eta}.
$$

Each skipped fraction saves a net $4d[1-(1-p)/\eta]=512\cdot7/17$ bytes of dense transfer time per entry. A strict win requires

$$
N>\frac{CB}{4d[1-(1-p)/\eta]}
=\frac{25\cdot300{,}000\cdot17}{512\cdot7}
=\frac{3{,}984{,}375}{112},
\qquad N^*=\left\lfloor\frac{3{,}984{,}375}{112}\right\rfloor+1=35{,}575.
$$

`check_crossover` evaluates $T_d-T_s$ with rational arithmetic. It gives $-29/53125$ microseconds at 35,574 and $1/6375$ at 35,575. The threshold depends on the assumed bandwidth and overhead. The CPU verifier reads all keys to check the bounds, and exact pairwise overwrite scoring still costs $O(T^2d_h)$ per head in prefill. Device throughput and the cost of maintaining the partition remain unmeasured.
"""
s=s.replace("Each skipped fraction saves a net", "The time saved per entry equals the time to transfer").replace("bytes of dense transfer time per entry", "bytes at dense bandwidth")
p.write_text(s)
