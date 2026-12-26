import hashlib
import json
from pathlib import Path
R=Path('scratch/lpi206_ml_campaign')
W=R/'w16a_work'
x=json.loads((R/'w16a_results.json').read_text())
M=x['models']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
hashes={k:sha(W/f'r4_{k}.json') for k in ('norm','opt','werr')}
if len(set(hashes.values()))!=1 or hashes['norm']!=sha(R/'w16a_results.json'):
    raise RuntimeError('R4 parity failed')

def row(m,k):
    a=M[m]['controls'][k]
    return f"{a['word_sub']}/{a['digit_hijack']}/{a['orig_add']} ; {a['margin_word']:+.3f}"
def il(m,k): return M[m]['controls'][k]['interaction_word']
def tab_line(k): return f'| `{k}` | {row("B",k)} | {row("I",k)} |'

def overlap(m):
    z=M[m]; t=z['swaps']['target']; word=z['basis']['word'][:10]
    c=z['controls']; A={i for i in range(len(t)) if c['full']['top'][i]==word[t[i]]}; B={i for i in range(len(t)) if c['par_energy_matched']['top'][i]==word[t[i]]}
    return len(A&B),len(A-B),len(B-A)

out=[]
def add(s):out.append(s)
add('# SOP-27 W16-A · Superadditivity at h23\n')
add('## Result and scope\n')
add('At the original coefficients, the full edit reproduces W14-A: 30/150 and 48/150 target-word wins, with zero for either component alone. The word-target versus source-word interaction is +2.818/+3.988 logits (B/I). However, the energy-matched parallel component alone produces 70/93 wins, respectively. Therefore, the aggregate win count does not require two simultaneous channels at equal total edit energy. The original-amplitude interaction remains real: this control does not make the model linear or establish that energy alone explains individual outcomes.\n')
add('The apparent sample size is 150 ordered source-to-target swaps on 25 eligible subtraction prompts, not 150 independent prompts. The input-side donors are ADD centroids; recipients are spoken-word subtraction prompts. Prefix keys and values remain native; interventions change the final-token state at h23. All layers are zero-indexed. The exact W14-A basis is 30 raw unembedding rows: 10 digits, 10 spaced words and 10 bare words. This resolves the question’s 20-token description in favor of exact replay. Source tokens, model hashes, answer IDs, swaps and per-case output IDs are in the JSON.\n')
add('W14-A parity is checked for the full, parallel and perpendicular edits against every original unrestricted-vocabulary argmax, for each model. The mean margin is target-word minus original-word, measured at final logits; the separate target-word minus original-digit contrast is also in the JSON. A digit hijack below means the target digit, matching W14-A; the original-answer count means the original word, not the original digit.\n')
add('## T1 and T2 · Scaling and directional controls\n')
add('Cells give target-word wins / target-digit hijacks / original-word outputs, followed by mean target-minus-original-word logit. `energy_matched` uses each swap’s full-vector norm. The two random controls match the norm of the replaced component separately for each swap. One fixed-seed random draw is tested; it is not a distributional estimate.\n')
add('| Edit | Base | Instruct |\n|---|---:|---:|')
for k in ['clean','full','par','perp','par_0.5','par_1.0','par_1.5','par_2.0','par_3.0','par_energy_matched','perp_0.5','perp_1.0','perp_1.5','perp_2.0','perp_3.0','perp_energy_matched','par_random_perp','random_par_perp']:
    add(tab_line(k))
add('\nEnergy in the parallel component: '+ ' / '.join(f"{100*M[m]['energy_parallel']:.3f}%" for m in 'BI')+' (B/I). The full and energy-matched parallel win sets overlap in '+ ' / '.join(str(overlap(m)[0]) for m in 'BI')+' cases; full-only wins are '+ ' / '.join(str(overlap(m)[1]) for m in 'BI')+', and matched-parallel-only wins are '+ ' / '.join(str(overlap(m)[2]) for m in 'BI')+'. Thus the matched count does not reproduce the same cases. The energy-matched perpendicular component yields no wins, and the random controls differ from the matched parallel edit: norm alone is not a complete explanation.\n')
add('## T2 · Layer and sublayer trajectories\n')
add('The four trajectories are clean, full, parallel, perpendicular. The interaction is full − parallel − perpendicular + clean, evaluated per swap and then averaged. Each intermediate lens applies the model’s final RMS normalization and the target-minus-original-word readout to that intermediate state. These are diagnostic lens scores, not actual intermediate output logits. The final_ln row instead reads the normalized final state directly. The raw residual projection and target-word-versus-original-digit lens are also recorded in the JSON. A change between adjacent rows includes propagation of earlier interaction, so it is not by itself a unique attribution of where the interaction was created.\n')
add('| Stage | B interaction | I interaction |\n|---|---:|---:|')
for s in [f'{kind}_{i}' for i in range(24,28) for kind in ['attn','mlp']]+['final_ln']:
    add(f"| {s} | {M['B']['traces'][s]['lens_word']['interaction']:+.3f} | {M['I']['traces'][s]['lens_word']['interaction']:+.3f} |")
add('\nThe largest positive adjacent lens increment is at MLP26 in both models, while MLP27 reduces the interaction. Lens increments do not isolate causal contributions; the clean-output interventions below provide the complementary causal test.\n')
add('## T3 · Output, gate and value freezes\n')
add('For each schedule, outputs at the final token in the indicated layers are replaced with the corresponding clean-trajectory outputs while the remaining computation stays live. Gate freezes use SiLU(gate projection); value freezes use the up projection. For every schedule all four input edits are rerun under the same freeze, so its interaction is a valid four-point contrast within that altered system. The clean trajectory is native for these freezes. Cells show wins / target-digit hijacks / original-word outputs; final column is the altered-system word-margin interaction.\n')
add('| Freeze | Base counts ; interaction | Instruct counts ; interaction |\n|---|---:|---:|')
for mode in ('attn','mlp','gate','value'):
    for s in ('all','24','25','26','27'):
        k=f'freeze_{mode}_{s}_full'
        add(f'| {mode} {s} | {row("B",k)} ; {il("B",k):+.3f} | {row("I",k)} ; {il("I",k):+.3f} |')
add('\nFreezing all MLP outputs nearly eliminates interaction and all target-word wins; freezing all attention outputs does not. Freezing MLP26 alone leaves '+ ' / '.join(f"{il(m,'freeze_mlp_26_full'):+.3f}" for m in 'BI')+' of '+ ' / '.join(f"{il(m,'full'):+.3f}" for m in 'BI')+' interaction, removing the majority in both models. This is an intervention on a distributed computation, not an additive causal percentage: interventions can alter downstream interactions. Gate and value freezes differ, but a gate freeze also changes the input to subsequent layers; it does not prove a single local bilinear term is necessary in the natural computation.\n')
add('For the synthetic splits, the full, parallel, perpendicular and clean input states are each rerun with gate and value activations forcibly taken from separately computed single-component trajectories, at each of layers 24–27. The full-input result and the resulting altered-system four-point interaction are below. These external trajectories are held fixed as sources for all four split runs, so the split clean run is not the original native clean run. The residual path remains live; this is a cross-routing sufficiency probe, not a proof of exclusive routing.\n')
add('| Split | Base counts ; interaction | Instruct counts ; interaction |\n|---|---:|---:|')
for mode in ('cross_perp_gate','cross_par_gate'):
    k=mode+'_full';add(f'| {mode} | {row("B",k)} ; {il("B",k):+.3f} | {row("I",k)} ; {il("I",k):+.3f} |')
add('\n## T2/T3 · Local off-diagonal transport\n')
add('The directional derivative at the clean h23 state is approximated by centered differences, (F(h + εv) − F(h − εv))/(2ε), with native prefix KV fixed. It is not an exact autodifferentiated Jacobian. The raw residual output is projected into the original 30-row unembedding span; the readout below is after the actual final RMS normalization. A positive target-minus-original-word readout agrees in sign with constructive transport, but the local derivative is not a decomposition of the finite full edit.\n')
add('| Model | ε | Parallel word readout | Perpendicular word readout | Perpendicular raw-output energy in span |\n|---|---:|---:|---:|---:|')
for m in 'BI':
 for e in ('0.01','0.005'):
    j=M[m]['jvp'][e];add(f"| {m} | {e} | {j['par']['word_readout']:+.4f} | {j['perp']['word_readout']:+.4f} | {100*j['perp']['raw_residual_in_span_energy_fraction']:.3f}% |")
add('\nThe two step sizes provide a numerical stability check, not a proof of exact derivative accuracy. The JSON also records digit readouts and post-normalization projected fractions. Since both readout directions lie in the answer-row span, this readout receives only the corresponding projected part of the normalized derivative.\n')
add('## T2/T3 · Interaction dimension\n')
add('SVD rows are uncentered swap-by-feature matrices. Interaction residual is full − parallel − perpendicular + clean; the product matrix uses the elementwise SwiGLU gate × value at the indicated layer. Numerical rank counts singular values above 10⁻⁹ of the maximum; inputs arise from FP32 forwards, so the reported rank is tolerance-dependent and small singular values can reflect numerical noise. Effective rank is exp(entropy of squared-singular-value shares). The first and first-three energy shares are sums of squared singular values, not causal shares.\n')
add('| Model | Matrix | Rank | Effective rank | Top 1 | Top 3 |\n|---|---|---:|---:|---:|---:|')
for m in 'BI':
 for label,s in [('MLP26 residual',M[m]['traces']['mlp_26']['interaction_svd']),('MLP26 gate × value',M[m]['product_svd']['26'])]:
    add(f"| {m} | {label} | {s['rank']} | {s['effective_rank']:.3f} | {100*s['top1']:.2f}% | {100*s['top3']:.2f}% |")
add('\n## T4 · False-bedrock certificate ledger\n')
add('| Hypothesis | T1 identity/baseline | T2 metric/variation | T3 intervention | T4 verdict |\n|---|---|---|---|---|')
add('| H1: two simultaneous directions are necessary to obtain the aggregate win counts at matched total norm | W14 replay, 150 swaps/model | Same per-swap full norm | Parallel-only yields 70/93 versus 30/48 full | FALSE_BEDROCK_SUSPECT |')
add('| H1: norm alone fully explains which swaps win | Same swaps and norm | Perpendicular and random controls; overlap sets | Matched perpendicular has 0/0 wins; four full-only wins per model | FALSE_BEDROCK_SUSPECT |')
add('| H2: MLP26 plays a substantial causal role in this finite interaction | Exact W14 four trajectories | Lens and per-layer freezes | MLP26 freeze removes a majority of word-margin interaction in both | CERTIFIED_BEDROCK, scoped to this intervention |')
add('| H2: a unique natural gate × value or attention × MLP circuit explains the effect | Fixed native prefix; split trajectories are synthetic | Gate, value, attention and product tests | Freezes and splits alter downstream trajectories and are not unique mediation | OPEN_BOUNDARY |')
add('| H3: perpendicular perturbation has constructive local downstream word readout | Same span and clean h23 | Two centered-difference step sizes | Signed response and output projection are positive in both | SUPPORTED, numerical approximation; exact Jacobian OPEN_BOUNDARY |')
add('| H4: the measured qualitative pattern holds for B and I | Two pinned checkpoints, same swaps | Counts, traces and all freezes | Both show matched-parallel wins and strong MLP26 dependence | CERTIFIED_BEDROCK for these checkpoints; general invariance OPEN_BOUNDARY |')
add('\n## Reproducibility and limitations\n')
add(f"The result SHA-256 is `{hashes['norm']}` in all three independently guarded CPU runs: `-I -B`, `-I -O -B`, and `-I -B -W error`. The three snapshots are in `w16a_work/`. The script uses deterministic PyTorch algorithms, fixed seeds, six PyTorch threads, one interop thread, MKL COMPATIBLE branch with dynamic threading disabled, offline local pinned checkpoints and FP32 model forwards; geometry/SVD and summary reductions use FP64 where shown. The script checks its own AST for bare asserts and verifies W14-A source and checkpoint hashes. Each run used the 12-GiB host guard with the 420-second timeout and no GPU-idle check.\n")
add('This study does not supply an exact autodifferentiated Jacobian, independent prompt sampling, a distribution of random controls, or a unique mediation decomposition. SVD numerical rank is not an exact algebraic rank. Per-layer lens increments and knockouts cannot be summed as independent causal contributions. The comparisons support specific observed behavior, not a general claim about arithmetic, all prompts, or all Qwen checkpoints.\n')
(R/'SOP27_WHY_PEEL_W16A_SUPERADDITIVE_SYNERGY_PEEL8.md').write_text('\n'.join(out))
counts=lambda k: '/'.join(str(M[m]['controls'][k]['word_sub']) for m in 'BI')
receipt=['# W16-A receipt',
 'Scope: 150 ordered swaps from 25 prompts per model; all counts B/I target-word wins; native prefix KV, final-token h23 intervention.',
 f"E1: clean {counts('clean')}; full {counts('full')}; parallel {counts('par')}; perpendicular {counts('perp')}; matched parallel {counts('par_energy_matched')}; matched perpendicular {counts('perp_energy_matched')}; parallel + random perpendicular {counts('par_random_perp')}; random parallel + perpendicular {counts('random_par_perp')}.",
 *['E1 '+part+' scaling (0.5, 1, 1.5, 2, 3): '+', '.join(counts(part+'_'+str(a)) for a in (0.5,1.,1.5,2.,3.))+'.' for part in ('par','perp')],
 f"E2: lens and JVP are diagnostics, not flip interventions; underlying full {counts('full')}, parallel {counts('par')}, perpendicular {counts('perp')}.",
 'E3 full-edit freezes all layers (attention / MLP / gate / value): '+ '; '.join(f"{mode} {counts('freeze_'+mode+'_all_full')}" for mode in ('attn','mlp','gate','value'))+'.',
 *['E3 '+mode+' full-edit freeze layers 24/25/26/27: '+', '.join(counts('freeze_'+mode+'_'+str(i)+'_full') for i in range(24,28))+'.' for mode in ('attn','mlp','gate','value')],
 f"E3 MLP26 freeze {counts('freeze_mlp_26_full')}; cross perp-gate {counts('cross_perp_gate_full')}; cross par-gate {counts('cross_par_gate_full')}.",
 f"E4 SVD is a diagnostic, not a flip intervention; full {counts('full')}; MLP26 freeze {counts('freeze_mlp_26_full')}.",
 f"Exact interaction, target-word vs source-word log odds (nats), B/I: {il('B','full')!r} / {il('I','full')!r}; MLP26 freeze: {il('B','freeze_mlp_26_full')!r} / {il('I','freeze_mlp_26_full')!r}.",
 f"R4 3/3 byte-identical SHA-256 (-I -B, -I -O -B, -I -B -W error): {hashes['norm']}; bare asserts: 0.",
 'T4 H1: simultaneous directions necessary at matched energy FALSE_BEDROCK_SUSPECT; norm-only explanation FALSE_BEDROCK_SUSPECT.',
 'T4 H2: MLP26 knockout effect CERTIFIED_BEDROCK (scoped); unique bilinear circuit OPEN_BOUNDARY.',
 'T4 H3: constructive transport supported by finite differences; exact Jacobian OPEN_BOUNDARY.',
 'T4 H4: pattern CERTIFIED_BEDROCK for B/I tested; general invariance OPEN_BOUNDARY.',
 'See the companion technical analysis for definitions, complete counts, controls, ranks, and limitations.']
if len(receipt)>20:raise RuntimeError('receipt exceeds line limit')
(R/'RECEIPT_W16A_PEEL8.md').write_text('\n'.join(receipt)+'\n')
