"""Build the narrative and explicit PR manifest from validated local receipts."""
import hashlib
import json
import math
from pathlib import Path
from statistics import mean,stdev
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from analysis import load_runs,seal
from verify_results import main as validate

RES=ROOT/'results'
plan,digest=seal()
protocol=plan['protocol']
seeds=protocol['seeds']
lengths=plan['streams']['test_lengths']
levels=plan['deconvolution']['snr_power']
n=512*len(seeds)
lines=[]


def add(s):
    lines.append(s.strip()+'\n')


def table(head,rows):
    def row(values):
        return '| '+' | '.join(map(str,values))+' |'
    lines.append('\n'.join([row(head),row(['---']*len(head)),*(row(r) for r in rows)])+'\n')


def read(rel):
    return json.loads((ROOT/rel).read_bytes())


def fmt(x,d=6):
    return f'{x:.{d}f}'


def files():
    top=['ASTRA04_REPORT.md','PREREGISTRATION.json','PREREGISTRATION.sha256','R4.json',
         'analysis.py','build_report.py','check_r4.py','deconvolution.py','posthoc_order.py',
         'race.py','run_guarded.sh','streams.py','verify_exact_identities.py','verify_results.py']
    results=['cuda_exit','deconvolution','gpu_verdict','host_exit','posthoc_invalid_gain','posthoc_order_audit']
    results.extend(f'{k}_{s}' for s in seeds for k in ('router',*'ABCD'))
    return sorted(top+['results/'+s+'.json' for s in results])


def introduction():
    add(f"""# ASTRA-4 • Routing, capacity expansion and observer noise

**Registered gates · routing {gpu['verdict1']} · expansion {gpu['verdict2']} · deconvolution {dc['verdict']}**

The four-way router scored {min(r['typed_router'] for r in gpu['exp1'].values()):.3f} at each held-out length on purpose-built, order-identifiable streams. Mean pooling scored 0.500. The stream generator differs from the one in [weft-loom #89](https://github.com/Moissanite-Labs/weft-loom/pull/89). No deterministic or learned router can separate equally likely labels with identical ordered input laws.

Mean statistical validation NLL was {a['A']['nll']:.6f} for scratch, {a['B']['nll']:.6f} for shared-LR expansion, {a['C']['nll']:.6f} for differential LR and {a['D']['nll']:.6f} with routed inference. The worst blind/oracle MSE ratio across the 20 channel, width and SNR settings was {max(r['relative'] for r in dc['cells'].values()):.6f}.

**Limits on the conclusions**

- Routing depends on the stream format. Changing the serialization while preserving the answers drove algorithmic routing accuracy to zero in the post hoc test.
- Differential LR beat shared LR by {a['B']['nll']-a['C']['nll']:.6f} nats on average, with {gpu['paired_wins']['C_below_B']}/3 paired wins. Shared LR beat scratch in every seed. The predicted Trap 5 penalty did not appear.
- Blind shrinkage raised mean language-model NLL in all 20 arm and SNR combinations. The MSE result does not transfer to this front end.

[Preregistration](PREREGISTRATION.json) SHA-256 `{digest}`. The local seal preceded CUDA and empirical scoring. It has no external timestamp. The code was implemented after the protocol was sealed. The SHA-256 of the concatenated files `race.py`, `streams.py` and `analysis.py` in that order was `{gpu['race_sha256']}` for every completed arm.

Each seed receives equal weight. Individual results retain full floating-point precision in JSON. Accuracy denominators are {n:,} per class and length across three seeds. NLL is in nats per predicted symbol. The decisions use unrounded numbers.
""")
    table(['Registered comparison','Observed','Met'],[
        ['C NLL < B',fmt(a['C']['nll']-a['B']['nll'])+' difference',g['C_below_B']],
        ['C NLL ≤ A',fmt(a['C']['nll']-a['A']['nll'])+' difference',g['C_at_most_A']],
        ['D NLL ≤ A',fmt(a['D']['nll']-a['A']['nll'])+' difference',g['D_at_most_A']],
        *[[f'D > A at {l}',fmt(a['D'][l]-a['A'][l])+' accuracy difference',g['D_above_A_'+l]] for l in ('128','256')],
        ['D tok/J > A',f"{100*(a['D']['energy_tok_per_j']/a['A']['energy_tok_per_j']-1):+.2f}%",g['D_above_A_energy_tok_per_j']],
        ['Birth shock < 0.00001',f"{max(r['birth']['shock'] for k in 'BCD' for r in data[k]):.3g} maximum",g['shock']]])


def router_section():
    add(f"""## 1. Typed-order routing and exact computation • {gpu['verdict1']}

Every row has the same fields `(u,v,c,w)` for source, destination, operator and toll. The router sees a single prefix through the terminal answer position. It never receives a task index, target, partner, future token or length feature. At evaluation the four classes are mixed by a random permutation. Each length has 512 rows per class per seed. Training lengths are 12, 14, 16, 18, 20 and 22. All four evaluation lengths are unseen.

**What is identifiable.** In each graph pair, one row lists two directed paths with a forward shortcut per path. The copy/LM partner reorders the identical edges and payloads to have at most one directed join per four transitions. In the group pair both rows contain the same oriented star edges and payloads. The first has local out-and-back excursions, the second all outbound edges followed by returns. Operator codes select elements modulo 48 or 120. The order convention determines which algebra to use. This is a strong synthetic structural cue. The experiment tests dispatch when such conventions exist.

Mean signed incidence distinguishes open paths from balanced stars. Any function of a token bag gets at most one label in each equally weighted pair. The pooled centroid classifier attains that ceiling, including its deterministic tie break. The four-way ceiling of 1/2 follows from these pairs. This is a new benchmark, so 0.500 here and the earlier 0.485 are not directly comparable estimates. For the original indistinguishable copy and DAG laws, an arbitrary probability p of choosing copy gives balanced binary accuracy (p + 1 − p)/2.

**Causal computation.** Each new edge updates net flow, node degree, directed joins, adjacent reversals, reverse-edge two-cycles, source recurrence, orientation/toll bigrams and a noncommuting-neighbor count under the S₅ table. There is a single pass and a constant-size final reduction on a bounded alphabet. This gives O(L) time for the router. The exact topological solver uses a heap and can take O((V+E) log V). The neural branch uses quadratic attention.

Four Euclidean centroids are fitted on 128 examples per class at each training length, without held-out optimization. The primary features are the nonzero-flow flag, join fraction, clipped double reversal fraction and maximum incident share. The last five features each lie in [0,0.1]. These are the scaled reverse-edge rate, source recurrence, normalized bigram entropy, transition asymmetry and noncommuting-neighbor rate. For all L ≥ 12 in this generator, DAG join fraction is (L−4)/(L−1) ≥ 8/11 and copy has ≤ 1/4. Both have maximum incidence ≤ 3/L and zero reversal. Stars have maximum incidence 1. Local returns join throughout, blocked returns join at most once. The exact verifier bounds squared distance to any same-class centroid by the squared box diameter and distance to others by the squared gaps. The conservative margins in class order are {', '.join(exact['squared_margin_lower'])}. They certify separation on this support, even allowing arbitrary auxiliary values in their bounds.

**Answers.** From vertex 0 the graph lane returns reachability of vertex 1 plus the minimum toll to the reachable sink, encoded as 17 × reach + cost. A full lexicographically minimal topological order is checked separately. Independent references enumerate paths and use a separate ready-set implementation. Group scoring requires the entire product, checked against direct composition from the opposite end of the word. The 120-way neural head sees the same input and answer encoding. All variants use the same trained A forward pass with shadow routing and exact computation, so the neural control shares all 184,064 trainable parameters and its entire training budget. This compares decisions at matched backbone compute. D pays for live dispatch during its timed probes.
""")
    table(['L','Typed route','Pooled route','Copy, neural','DAG, neural','S₄ × Z₂, neural','S₅, neural','Neural algo','Pooled algo','Typed algo'],
          [[l,*[fmt(v) for v in (z['typed_router'],z['pooled_router'],*z['neural_acc'],z['neural_algo'],z['pooled_algo'],z['typed_algo'])]]
           for l in lengths for z in [gpu['exp1'][str(l)]]])
    add("""The gate requires typed routing ≥ 0.95 at every length, pooled routing at 0.50, hybrid algorithmic accuracy ≥ 0.95 and neural algorithmic accuracy < 0.25 at both 128 and 256, plus perfect clean solvers and nulls in the bands below. The algorithmic mean weights DAG and the two groups equally. Copy follows the neural lane and is excluded from this mean. Pooled routing can score some answers despite a wrong route because the numeric answer alphabets overlap.""")
    table(['L','Hybrid DAG','Hybrid S₄ × Z₂','Hybrid S₅','Clean DAG / topo / S₄ × Z₂ / S₅ hits','Rewired reach','Scrambled S₄ × Z₂','Scrambled S₅'],
          [[l,*[fmt(v) for v in z['typed_acc'][1:]],
            ' / '.join(str(z[k]) for k in ('dag_hits','topology_hits','s4_clean','s5_clean')),
            *[f"{z[k]}/{n} ({z[k]/n:.5f})" for k in ('reach_hits','s4_null','s5_null')]]
           for l in lengths for z in [gpu['exp1'][str(l)]]])
    bounds=[(max(0,math.ceil(n*p-4*math.sqrt(n*p*(1-p))-1)),math.floor(n*p+4*math.sqrt(n*p*(1-p))+1)) for p in (.5,1/48,1/120)]
    add(f"""For each graph an independent fair switch exchanges terminal destinations, including shortcuts. The comparison is balanced agreement on reachability against the original answer. This randomized intervention leaves about half unchanged by design. Always switching would invert every label. Each group null permutes the right-operand columns once per seed, length and group, holding the inputs fixed. These controls change the solver semantics. They test reliance on terminal wiring and the multiplication law.

The reference probabilities are 1/2, 1/48 and 1/120. The frozen tolerance is four binomial standard errors plus one count, giving inclusive count ranges {', '.join(f'{lo}–{hi}' for lo,hi in bounds)} respectively. These are descriptive acceptance bands. A common scrambled table is shared within a cell. The gate does not establish statistical equivalence to independent guesses.
""")
    audit=read('results/posthoc_order_audit.json')['rows']
    add("""### Post hoc sensitivity to serialization

With fixed fitted centroids, I restricted distances to subsets of features. I also reordered each DAG as its copy partner and exchanged group port schedules while retaining each operator sequence. All original graph answers, topological orders and group products were checked unchanged. These counterfactuals intentionally leave the training convention. The last column is routing accuracy on the three algorithmic classes under those interventions.""")
    table(['L','Primary four only','Join and reversal only','Extra five only','Changed order, all features'],
          [[l,*[fmt(sum(r[k] for r in rows)/(4*n)) for k in ('primary','join_reverse','extra')],
            fmt(sum(sum(r['changed_by_class']) for r in rows)/(3*n))]
           for l in lengths for rows in [[r for r in audit if r['L']==l]]])
    add("""The changed-order test produced zero correct routes across 18,432 algorithmic rows, even though the exact answers remained the same. These classes can be recognized from serialization alone. The benchmark supplies no evidence that the router can infer an intended operation on arbitrary untyped data. This diagnostic has no role in the verdict.""")


def expansion_section():
    verdicts=gpu['paired_wins']
    valid=[r for k in 'ABCD' for r in data[k]]
    births=[r['birth'] for k in 'BCD' for r in data[k]]
    diff=a['C']['nll']-a['B']['nll']
    paired=[c['nll']-b['nll'] for c,b in zip(data['C'],data['B'])]
    observed='reproduced' if a['B']['nll']>a['A']['nll'] else 'did not reproduce'
    pareto=all(v for k,v in g.items() if k.startswith('D_'))
    cure=g['C_below_B'] and g['C_at_most_A']
    add(f"""## 2. Equal-clock expansion race • {gpu['verdict2']}

**The Trap 5 penalty {observed}.** B − A was {a['B']['nll']-a['A']['nll']:+.6f} nats per symbol. C − B was {diff:+.6f} and C − A was {a['C']['nll']-a['A']['nll']:+.6f}. C {'met' if cure else 'missed'} the two NLL conditions. D {'met' if pareto else 'missed'} the registered dominance conditions, with a zero NLL tolerance. The paired NLL win counts were C over B {verdicts['C_below_B']}/3, C over A {verdicts['C_below_A']}/3, D over A {verdicts['D_below_A']}/3 and B over A {verdicts['B_below_A']}/3. The paired C − B deltas were {', '.join(f'{v:+.6f}' for v in paired)} in seed order, with a sample SD of {stdev(paired):.6f}. The difference between means is small relative to that variation. These three paired seeds support descriptive comparisons only.

A trains the final width from scratch. B expands under shared decay. C expands with differential LR and Bessel damping. D uses the C training rule plus routed inference. Arm order was ABCD, BCDA, CDAB on seeds 101, 202, 303 respectively. Each model trained on balanced batches of 256 sequences from seeded banks with replacement. The loss adds terminal answer cross-entropy on all rows and next-token cross-entropy on the 64 copy/Markov rows. The first two symbols are uniform. Later steps use previous + 1 with probability 0.50, penultimate + 3 with probability 0.30, or a fresh uniform symbol otherwise, modulo 16. Validation uses 512 fresh length-24 rows and 23 predictions per row per seed.

Every arm has a 45-second synchronized clock. Each arm stops launching updates 50 ms before each phase boundary to let in-flight work finish. Expansion and the paired loss probe are charged to the second phase. Every 32nd step includes a 64-row live inference probe. D routes each probe online and uses neural inference only on fallback rows. D still learns all supervised tasks. The exact lane has no trainable weights. Final evaluations, router fitting, common disposable warmup and data generation are outside the clock. The per-step draws agree for shared prefixes across arms. Fixed wall time changes the number of draws and the optimizer trajectory.
""")
    table(['Arm','Steps, mean','Val NLL ± sample SD','Algo 128','Algo 256','W','J/tok','tok/J','Wh/run'],
          [[k,fmt(t['steps'],1),f"{t['nll']:.6f} ± {t['nll_sd']:.6f}",fmt(t['128']),fmt(t['256']),
            fmt(t['nvml_avg_power_w'],3),fmt(t['energy_j_per_tok'],9),fmt(t['energy_tok_per_j'],2),fmt(t['energy_wh_run'])]
           for k,t in a.items()])
    def algo(r,l):
        return mean(r['lengths'][str(l)]['typed' if r['arm']=='D' else 'neural'][1:])
    def chronological():
        for j,order in enumerate(protocol['arm_order']):
            for arm in order:
                yield data[arm][j]
    table(['Seed','Arm','Seconds','Steps to 18 s','Total steps','Train tokens','Val NLL','Algo 128','Algo 256','Abs ΔL₀'],
          [[r['seed'],r['arm'],fmt(r['elapsed_s']),r['pre_steps'],r['steps'],r['tokens'],fmt(r['nll'],8),
            fmt(algo(r,128)),fmt(algo(r,256)),f"{r['birth']['shock']:.4g}" if r['birth'] else 'n/a'] for r in chronological()])
    add(f"""### Birth and stability

A starts with two independent 64-channel, two-head branches. Each embeds the four integer fields plus the low symbol derived from c, adds sinusoidal position and unrolls a tied causal attention and feed-forward update twice. A fused AdamW optimizer operates on each branch. B through D start with one branch. Growth doubles the parallel channel count to 128. Existing optimizer moments are retained. The newborn receives full-scale random incoming weights, a fresh optimizer and a zero readout. There is no cross-branch normalization.

For old and fresh activations h and z the logit identity is W h + 0 z = W h. This leaves the supervised loss unchanged at birth. The fresh readout gradient is a sum of error times activation transposes. It can be nonzero even when the initial incoming task gradient vanishes. The observed readout gradient norms ranged from {min(b['readout_grad'] for b in births):.6f} to {max(b['readout_grad'] for b in births):.6f}. Birth began between {min(b['start_s'] for b in births):.6f} and {max(b['start_s'] for b in births):.6f} seconds.

Let g(t,T) = (1 + cos(πt/T))/2. The common peak is 0.002. A and B use peak × g(t,45). C and D reset the new rate to peak × g(t−18,27) and multiply this by 0.35/(1+0.35K) for the old branch. Here K = I₁(E)/I₀(E) uses scaled Bessel functions and E = 100 times the squared norm of the last old gradient. This single branch-level statistic is fixed at birth.

For the same step density the global tail has integrated multiplier 27/2 − 45 sin(2π/5)/(2π) against 27/2 after reset. The reset/global ratio is {13.5/(13.5-45*math.sin(.4*math.pi)/(2*math.pi)):.4f}. The measured sums below include the realized step counts. More cumulative LR cannot guarantee lower held-out loss.
""")
    table(['Seed','Arm','K','Σ LR old¹','Σ LR new¹','First branch NLL','Δ from adding second','FP residual','Kick gain'],
          [[r['seed'],r['arm'],fmt(r['birth']['stiffness']) if r['birth'] else 'n/a',
            *[fmt(v) for v in r['post_lr_sum']],fmt(r['old_only']),f"{r['second_increment']:+.6f}",
            fmt(r['fp_residual']),fmt(r['kick_gain'])] for r in chronological()])
    add(f"""¹ Sums are after the 18-second boundary. A has two original branches. First-branch NLL removes the second logits at the final parameters without retraining. The residual is ‖Fₓ(h₂)−h₂‖/‖h₂‖. Kick gain compares the norm of the state difference after two iterations with an alternating ±0.001 initial perturbation norm. The two stability statistics use 64 length-24 examples and average both branches. Gain above one indicates amplification along this probe. Every measured gain exceeded one. C’s mean residual was {a['C']['fp_residual']:.4f} versus B’s {a['B']['fp_residual']:.4f}, and its mean kick gain was {a['C']['kick_gain']:.4f} versus B’s {a['B']['kick_gain']:.4f}. Both stability measurements favor B over C on this probe. Neither diagnostic establishes global fixed-point convergence.""")
    add(f"""### Interpreting the NLL gap

For a one-hot target y, first logits z and extra logits u, the exact per-target NLL increment is log ∑ᵢ softmax(z)ᵢ exp(uᵢ) − uᵧ. Averaging it gives the incremental column. The identity ΔNLL = Δ(first branch NLL) + Δ(increment) gives the following decomposition in nats per symbol.""")
    table(['Comparison','First branch difference','Increment difference','Total difference'],
          [[f'{x} − {y}',*[f"{a[x][key]-a[y][key]:+.8f}" for key in ('old_only','second_increment','nll')]]
           for x,y in ('BA','CB','CA','DA')])
    add(f"""C received {mean(r['post_lr_sum'][1] for r in data['C'])/mean(r['post_lr_sum'][1] for r in data['B']):.3f}× B’s mean newborn LR sum. Its second branch at evaluation {'lowered' if a['C']['second_increment']<0 else 'raised'} NLL by {abs(a['C']['second_increment']):.6f} on average. {'B matched or beat scratch. This run cannot establish a cure for the proposed late-birth penalty.' if a['B']['nll']<=a['A']['nll'] else 'B finished above scratch, so a scratch-relative deficit was present.'} The decomposition locates the measured gap exactly. The timing, old-rate change and newborn reset jointly affect optimization. These arms cannot identify a unique causal mechanism or attribute any change specifically to Bessel damping. C and D share the training rule but pay different inference costs.

### Power and throughput
""")
    table(['Seed','Arm','NVML samples','Start / peak / end °C','Mean W','J/tok','tok/J','Wh/run'],
          [[r['seed'],r['arm'],r['sample_count'],' / '.join(map(str,r['temperature_C'])),
            fmt(r['nvml_avg_power_w'],4),fmt(r['energy_j_per_tok'],10),fmt(r['energy_tok_per_j'],3),
            fmt(r['energy_wh_run'],7)] for r in chronological()])
    add(f"""NVML device power was sampled via its C API about every 100 ms, with endpoints. The largest gap was {max(r['max_gap_s'] for r in valid):.4f} s. Trapezoidal integration over the training clock gives joules. Each arm JSON contains rounded millisecond, milliwatt and temperature triples plus `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j` and `energy_wh_run`. Energy divides by all training input tokens, excluding probe tokens from the denominator while charging probe time to the run.

**Laptop power caveat.** These numbers describe GPU board power, including any idle intervals. They exclude CPU solver energy, system power, cooling and evaluation. Sensor averaging, thermal history, background load and boost clocks can change the ordering. D’s higher board tok/J than A does not establish a whole-system energy advantage or faster standalone inference.""")


def deconv_section():
    add(fr"""## 3. Observer-noise deconvolution • {dc['verdict']}

**Model and exact scope.** Write $y=Hx+\eta$, with independent centered Gaussian signal and noise having covariances $sI$ and $vI$. Take power SNR $r=s/v$ in the latent coordinates. The observed SNR in mode i is $h_i^2 r$. In singular coordinates, for singular value $h$ and gain $g$,

$$
R(g)=s(gh-1)^2+vg^2
=\frac{{sv}}{{sh^2+v}}+(sh^2+v)\left(g-\frac{{sh}}{{sh^2+v}}\right)^2.
$$

The optimum is $g_*=h/(h^2+v/s)$. Its residual is uncorrelated with y and jointly Gaussian with y, hence independent. This proves conditional-mean optimality. With second moments alone the conclusion applies to linear estimators. Rotating back gives $(H^\top H+(v/s)I)^{{-1}}H^\top y$. For a ridge penalty $a$ the exact excess risk is

$$
R(a)-R_* = \frac{{h^2(sa-v)^2}}{{(sh^2+v)(h^2+a)^2}}.
$$

**Width and SNR.** For whitened coordinates $\mathrm{{df}}=D/(1+\lambda)$. Solving $2D/(1+\lambda')=D/(1+\lambda)$ gives $\lambda'=2\lambda+1$. The fixed base $1/25$ from the earlier readout comparison yields $27/25$ and the same df of {exact['df']} at widths 128 and 256 respectively. For a general channel the trace is $\sum_i h_i^2/(h_i^2+\lambda)$, so this affine rule need not preserve df. The empirical comparison applies all five estimators at each width for a common reference.

For $h=s=1$ the oracle risk is $1/(1+r)$ and the competing risk is $(a^2+1/r)/(1+a)^2$. Their ratio is

$$
\frac{{R(a)}}{{R_*}}=1+\frac{{(ar-1)^2}}{{r(1+a)^2}}
=\frac{{a^2 r+1+a^2+1/r}}{{(1+a)^2}}.
$$

At $a=27/25$ the leading coefficient is {exact['power_slope']}. **The ratio is Θ(r) in power SNR, or Θ(u²) in amplitude SNR $u=\sqrt r$.** O(r²) is a loose upper bound. Absolute affine MSE approaches a positive constant. Even applying the affine transform to the oracle base penalty $1/r$ gives exactly $1+r/4$ times oracle risk. The oracle penalty stays $v/s$ when per-coordinate signal and noise powers stay fixed. If total signal power is fixed and spread over twice as many coordinates, $s$ halves and the oracle penalty doubles.

### Exact per-coordinate risks for H = I""")
    table(['Power SNR','Unregularized','Fixed 1/25','Affine 27/25','Oracle λ','Oracle risk','Affine / oracle'],exact['unit_grid'])
    add(r"""### Blind estimator and empirical scores

For the identity channel use $\hat v$ from independent noise-only blanks and $\hat s=\max(\overline{y_{cal}^2}-\hat v,10^{-12})$. For known nonzero diagonal gains replace the excess second moment by $\operatorname{mean}_i[(y_{cal,i}^2-\hat v)/h_i^2]$. Use $\hat\lambda=\hat v/\hat s$. There is no true SNR, test target or clean calibration signal in this estimator. It does require matched blanks and known gains. With only one Gaussian unit channel, $(s,v)=(1/4,3/4)$ and $(3/4,1/4)$ produce identical observation distributions and distinct optimal gains.

For fixed g and identity H a scalar SURE expression is $(g-1)^2\overline{y^2}+(2g-1)v$. Its minimizing nonnegative gain is the positive part of $1-v/\overline{y^2}$. This motivates the plug-in empirical-Bayes rule with an estimated noise level. With independent calibration the excess-risk square above applies conditionally on the fitted gain. Consistency follows from convergence of second moments at fixed positive s and v above the floor. Finite random calibration has no universal exact optimality guarantee.

The CPU simulation uses float64, five independent seeds 7001 through 7005 and 2,048 rows each of calibration, blank and evaluation data per setting. The second channel alternates diagonal gains 1/2 and 2. Each entry is a seed mean. Ratios divide means. Small sample ratios below one are possible. Full seed scores, fitted penalties, noise estimates and sample standard deviations are in [deconvolution.json](results/deconvolution.json).""")
    for channel in plan['deconvolution']['H']:
        add('#### '+('Identity' if channel=='identity' else 'Alternating diagonal gains'))
        table(['D','SNR','No ridge','Fixed','Affine','Oracle','Blind','Mean λ̂','Blind / oracle','Affine / blind'],
              [[d,r,*[fmt(z['mean'][k],8) for k in plan['deconvolution']['rules']],fmt(z['lambda_mean'],7),
                fmt(z['relative']),fmt(z['improvement'],4)]
               for d in (128,256) for r in levels for z in [dc['cells'][f'{channel}/{d}/{r}']]])
    cells=list(dc['cells'].values())
    old=read('results/posthoc_invalid_gain.json')['cells']
    roundoff=max(abs(z['mean']['blind']-old[k]['mean']['blind']) for k,z in dc['cells'].items() if z['H']=='identity')
    add(f"""The high-SNR requirement is at least a tenfold reduction over affine at 1000. At 0.1, blind must match or beat affine. The maximum blind/oracle ratio was {max(v['relative'] for v in cells):.6f} against the limit of 1.15. Minimum affine/blind ratios were {min(v['improvement'] for v in cells if v['snr']==1000):.3f} at 1000 and {min(v['improvement'] for v in cells if v['snr']==.1):.3f} at 0.1. The affine penalty happens to be close to the oracle at SNR 1.

**Implementation correction.** The first CPU run divided the noise numerator by squared channel gain as well as correcting the excess signal moment. That contradicts the frozen estimator. Its unscored output and erroneous line are retained in [posthoc_invalid_gain.json](results/posthoc_invalid_gain.json). The scored run uses the noise estimate in observation units with the original seeds, sizes and gates. The identity-channel mean blind MSE changed by at most {roundoff:.3g} from floating-point reduction order. No GPU arm or preregistration was changed.
""")
    add("""### Front-end test on frozen sequence models

Independent noisy calibration embeddings and blank noise determine one blind scalar gain per branch. Nominal power SNR refers to unit variance. The gain applies to the summed embedding before positional encoding. Each pair below uses the same noise realization. The router still sees discrete structural tokens. These are LM losses on copy rows, outside the training clock.""")
    def noise(arm,r,name):
        return mean(t['sequence_noise'][str(r)][name] for t in data[arm])
    table(['SNR',*[f'{k} {m}' for k in 'ABCD' for m in ('raw','blind')]],
          [[r,*[fmt(noise(k,r,m)) for k in 'ABCD' for m in ('raw','blind')]] for r in levels])
    better=sum(noise(k,r,'blind')<noise(k,r,'raw') for k in 'ABCD' for r in levels)
    add(f"""The gate reduced mean sequence NLL in {better}/20 arm-by-SNR comparisons. Embedding MSE and downstream cross-entropy are different objectives. Scaling the embedding also changes its strength relative to the unchanged positional signal. The deconvolution verdict is restricted to the registered MSE tests.""")


def reproducibility():
    cuda=read('results/cuda_exit.json')
    host=read('results/host_exit.json')
    receipt=read('R4.json')
    add(f"""## Reproduction and packaging

The guarded run used {gpu['device']}, torch {gpu['torch']}, CUDA {gpu['cuda']}, Python {gpu['python']} and NumPy {gpu['numpy']}. The first 120-second admission window expired without CUDA activity. The next attempt admitted the job with 13,600,776 KiB available and empty lake and leanchecker checks. The launcher held the two pool locks while the resource guard also held its canonical heavy lock. It monitored Lean during execution and imposed a 900-second child timeout. The verdict was flushed before teardown.

Peak CUDA allocation was {cuda['peak_allocated']/2**20:.2f} MiB and peak reservation was {cuda['peak_reserved']/2**20:.2f} MiB. Live allocated bytes at exit were {cuda['allocated_on_exit']}. After process exit nvidia-smi reported {host['nvidia_smi_exit_MiB']} MiB. The guard returned {host['guard_rc']}.

[Exact verifier](verify_exact_identities.py) source SHA-256 `{receipt['source_sha256']}`. The three modes in [R4.json](R4.json) produced exactly {receipt['runs'][0]['stdout_bytes']} bytes each. Common stdout SHA-256 `{receipt['runs'][0]['stdout_sha256']}`.""")
    table(['Mode','Return code','stderr bytes','Byte-identical stdout'],
          [[f"python3 {r['flags']}",r['rc'],r['stderr_bytes'],'yes'] for r in receipt['runs']])
    add("""Check the supplied receipts with these commands from the study directory. They use only the standard library and local files.

```bash
sha256sum -c SHA256SUMS
python3 -I -B verify_results.py
```

For a fresh campaign, copy just the scripts, frozen registration and its hash to an empty directory on a host with the stated guard and GPU environment. The runner resumes completed arms if their input hashes agree. Keep the archival receipts separate. The invalid first CPU run is historical and unnecessary for a fresh experimental run.

```bash
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export OPENBLAS_NUM_THREADS=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
python3 -I -B check_r4.py
"$py" -I -B deconvolution.py
bash run_guarded.sh
"$py" -I -B posthoc_order.py
python3 -I -B verify_results.py
```

### PR file list

Stage exactly the following files under `studies/astra04-hybrid-graph-difflr-deconv-gpu/`. WEIGHTS=0. The live session log, caches and temporary files are excluded. SHA256SUMS covers every listed file except itself. No repository changes were pushed.
""")
    add('```text\n'+'\n'.join(sorted(files()+['SHA256SUMS']))+'\n```')


if __name__=='__main__':
    validate()
    gpu=read('results/gpu_verdict.json')
    a,g=gpu['arms'],gpu['gates2']
    dc=read('results/deconvolution.json')
    exact=json.loads(read('R4.json')['stdout'])
    data=load_runs(RES)
    introduction()
    router_section()
    expansion_section()
    deconv_section()
    reproducibility()
    (ROOT/'ASTRA04_REPORT.md').write_text('\n'.join(lines))
    (ROOT/'SHA256SUMS').write_text(''.join(hashlib.sha256((ROOT/f).read_bytes()).hexdigest()+'  '+f+'\n' for f in files()))
    print(len(files())+1,'files including SHA256SUMS')
