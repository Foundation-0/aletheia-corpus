# Current-limited grid synchronisation
The proposed controller uses the outward current drive to reduce its angle command during a fault. The filtered version recovered in 64 of 64 dynamic tests. The unfiltered version recovered in none of those tests.

## Local law
Write $I$ for the limit, $U=(11+60j)/61$, $u=Ui$, $S=5I/6$, $R=1/(5S)$, $\tau=R/377$ and $\eta=1.131/S$. Let $E$ be internal voltage, $v$ terminal voltage, $r_0$ the reference magnitude and $b=p+jq$ the local coefficient.

$$
F=E-v_f-U(v-v_f)-Ru,\quad n=\mathbf1_{|u|=I}\max(0,\Re(\bar u F)/I),\quad \tau\dot u=F-nu/I.
$$
$$
\dot E=\eta\left[\left(p+\frac{jq}{1+\gamma(n-0.1)_+}\right)E-u+10S(1-|E|^2/r_0^2)E\right].
$$

The unfiltered law uses $v_f=v$. The filtered law uses $\dot v_f=300(v-v_f)$. Both use $\gamma=5$ in the comparison.

## What is proved
Feasible currents remain within their disks in the ideal projected model. On a fixed algebraic network with common clocks, the unfiltered law at the exact interior target satisfies $V(t)\le V(0)e^{-\lambda t}$ whenever $V(0)\le c$ and tests P, S and Q hold. Here $V$ measures error up to common phase. The proof applies during active saturation.

Both checkers accepted all 46 certificates from 54 searches. Of these, 23 use retraction and 23 set its gain to zero. Only 24 certify a positive fault duration (2.7 to 78 ms), including eight with retraction. All 196 corresponding fault traces met the sampled envelope. No positive duration was certified for 39 buses.

The certificates use rounded terminal matrices. After trips the exact coefficients can differ from the original ones. With unchanged coefficients the bound on limiting storage is below $9.35\times10^{-10}c$ in these cases. Zero voltage and current form a separate equilibrium.

## Matched fault and trip tests
DAE uses an algebraic network. EMT models dynamic lines, loads and bus capacitors. Recovery tests voltage and frequency. Survival also checks phase excursions and current. Times are medians among survivors.

| Plant | Controller | Survived | Recovered | Settling time |
| --- | --- | ---: | ---: | ---: |
| DAE | Droop | 148/160 | 149/160 | 8 ms |
| DAE | dVOC | 152/160 | 158/160 | 179 ms |
| DAE | Filtered | 159/160 | 159/160 | 28 ms |
| DAE | Unfiltered | 144/160 | 144/160 | 4 ms |
| EMT | Droop | 52/64 | 52/64 | 43 ms |
| EMT | dVOC | 61/64 | 63/64 | 166 ms |
| EMT | Filtered | 64/64 | 64/64 | 32 ms |
| EMT | Unfiltered | 0/64 | 0/64 | No survivors |

On 15 bolted DAE faults, the shortest successful clearing sweep reached 0.5 s for droop, 1 s for dVOC and 2 s for filtered control. The filtered law failed all 18 EMT tests with a 75% constant power share. The proof gives no guarantee for the filter, EMT or hardware.

Lean 4.37.1 and `leanchecker --fresh` passed the rational lemmas without proof gaps or custom axioms. Run `python3 -I -B run_all.py` for the numerical and symbolic checks and add `--lean` for separate kernel replay. `SHA256SUMS` covers 18 files.
