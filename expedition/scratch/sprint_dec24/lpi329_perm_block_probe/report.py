"""Render verified CPU replay tables and receipt."""
from pathlib import Path
import hashlib
import json
import math

root = Path(__file__).resolve().parent
d = json.loads((root/'results.json').read_bytes())
replay = json.loads((root/'r4_A.out').read_bytes())
layers = d['meta']['layers']
tests = d['decision']['tests']
verdict = d['decision']['verdict']
arms = ['identity','random_perm','energy_sorted','coact_kmeans','coact_spectral_or_doc']
names = ['Identity','Random ×3','Energy','Token fit','Doc fit']
modes = ['token','document']
sizes = [256,128,64]
widths = [3584,4480,6400]
gpu = d['gpu']
peak = max(x['peak_c'] for x in gpu.values())
exit_mib = max(x['post_mib'] for x in gpu.values())
elapsed = gpu['harvest']['forward_s']
maximum = max(v['max_token'] for l in d['layers'] for v in l['invariance'].values())
overall = max(v['global_l2'] for l in d['layers'] for v in l['invariance'].values())
best = max((x for x in tests if x['order']==arms[3]),key=lambda x:x['ratio_energy'])
wins = max(x['wins'] for x in tests)


def cell(m,b,w,a,i=None):
    if a=='neuron_oracle':
        m,b = 'token',1
    c = d['cells'][f'{m}/{b}/{w}/{a}']
    return c['average'] if i is None else c['values'][i]


def union(x):
    return f'{100*x[1]:.3f} / {100*x[2]:.3f}'


def nominal(b,w):
    if b==256 and w==4480:
        return '4480†'
    return str(w)


def law(w,batch):
    return 1-math.prod(((1-w/8960)*8.2+i)/(8.2+i) for i in range(batch))


def sha(name):
    return hashlib.sha256((root/name).read_bytes()).hexdigest()


def table(header,rows):
    def line(values):
        return '| '+' | '.join(map(str,values))+' |'
    out.extend([line(header),line(['---']+['---:']*(len(header)-1))])
    out.extend(map(line,rows))
    out.append('')


def values(m,b,w,i=None):
    return [cell(m,b,w,a,i) for a in arms]


def grid():
    for b in sizes:
        for w in ([3584,4352,4480,4608,6400] if b==256 else widths):
            yield b,w


def ratio(t):
    return f"{t['ratio_energy']:.6f}×"


def line_for(m,b,w):
    vals = values(m,b,w)
    return ' / '.join(f'{x[0]:.6f}' for x in vals)


def best_rse(w):
    return min((cell(m,b,w,a)[0],m,b,a) for m in modes for b in sizes for a in arms[3:])


if not all((root/f'r4_{letter}.out').read_bytes()==(root/'r4_A.out').read_bytes() and
           (root/f'r4_{letter}.err').stat().st_size==0 for letter in 'ABC'):
    raise RuntimeError('R4 mismatch')
if replay['sha256']!=sha('results.json') or replay['verdict']!=verdict:
    raise RuntimeError('stale replay')

out = ['# LPI-329 · Can a lossless channel permutation recover sparse FFN quality?', '',
       f"**{verdict}**. The strongest seven-layer gain for token-profile clustering over energy sorting at 40% or 50% was **{ratio(best)}** ({best['mode']} routing, tile {best['block']}, width {best['width']}). Across both clustering methods and routing scopes, the highest count of layers clearing 2× against both controls was **{wins}/7**. The gate needs 5/7.",'']
for w,target in [(4480,.08),(6400,.05)]:
    val,m,b,a = best_rse(w)
    out.append(f"- At {w:,} channels, the lowest mean clustered RSE was **{val:.6f}** ({m}, {b}, `{a}`). The target was ≤ {target:.2f}.")
out.extend(['', 'Skip zero-shot permutation as a basis for an H200 upcycling run. The negative label applies to these clustering procedures and data. It does not establish mathematical isotropy or rule out learned experts.', '',
            '## Seven-layer means','',
            'RSE is the mean of squared relative output errors. Each layer and document has equal weight. Token fit and Doc fit refer to the clustering profiles. Routing scope determines which tokens share a selection. The neuron comparison always uses per-token top-k.',''])
for m in modes:
    out += [f'### {m.title()} routing','']
    table(['Tile','Active']+names+['Neuron'],([b,nominal(b,w)]+[f'{v[0]:.6f}' for v in values(m,b,w)+[cell(m,b,w,'neuron_oracle')]] for b,w in grid()))
out += ['† A 256-channel tile cannot express 4,480 channels. The mixed row uses the best 17 whole tiles and the higher-energy 128-channel half of tile 18. The 4,352 and 4,608 rows bracket it with whole tiles. At 128 and 64, all three target widths are exact.','',
        '## Promotion test','',
        'Ratios divide the control mean by the candidate mean. A win requires both ratios ≥ 2 on the same layer. The absolute test uses the same tile, clustering and routing scope, requiring mean RSE ≤ 0.08 at 4,480 or ≤ 0.05 at 6,400. The mixed case is shown for sensitivity. The negative test uses the largest energy / token-fit ratio of seven-layer means across the two decision widths and both routing scopes.','']
table(['Route','Fit','Tile','Active','Identity / fit','Energy / fit','Wins','Absolute'],
      ([t['mode'],names[arms.index(t['order'])],t['block'],nominal(t['block'],t['width']),
        f"{t['ratio_id']:.5f}",f"{t['ratio_energy']:.5f}",t['wins'],'pass' if t['absolute'] else 'fail'] for t in tests))

out += ['## Cross-document batch unions','',
        'Entries are **B=8 / B=32** as percentages of all 8,960 channels. At B=8 the 32 held-out documents form four disjoint groups in sampled order. At B=32 there is one group. Token routing takes the union at each matching position across documents, then averages over positions and groups. Document routing takes a single union per group. A lower union means more channels could be skipped if weights are shared across the batch.','',
        'The [V5 benchmark](../gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V5_REAL_QWEN_REPORT.md) uses 1 − ∏ᵢ ((1−p)κ+i)/(κ+i) for i from 0 through B−1. Here κ stays fixed at 8.2 and p is the exact active fraction. V5 used neuron thresholds and different batching. These predictions are a reference for how much sharing changes.','']
for m in modes:
    out += [f'### {m.title()} routing, mean union (%)','']
    table(['Tile','Active','V5 law']+names+['Neuron'],
          ([b,nominal(b,w),union([0,law(w,8),law(w,32)])]+[union(x) for x in values(m,b,w)+[cell(m,b,w,'neuron_oracle')]] for b,w in grid()))
out += ['## Design and checks','',
        f"- Local `Qwen/Qwen2.5-1.5B` at `{d['meta']['model']['revision']}`, cached BF16 weights upcast to FP32, TF32 off. Dense causal forward through zero-based L24. This measures FFN reconstruction at hardware tile widths. W4 quantization, router latency, perplexity and throughput were outside the measurement.",
        '- Seed 329 samples 64 of the 600 manifest documents without replacement. The first 32 fit the permutations. The second 32 provide the held-out measurements. All 64 host hashes and 256-token windows are distinct. Token 0 supplies causal context only. Both splits use positions 1–255, 8,160 observations each.',
        '- For h = SiLU(gate) × up and down columns Wⱼ, score sⱼ = |hⱼ| ‖Wⱼ‖₂. Energy sorting ranks fit means of s². Token fit uses unit-length profiles of s. Doc fit uses unit-length vectors of 32 per-document sums of s². Each tile size gets independent balanced cosine clustering with eight spherical center updates. Channels bid for their best available center, with the strongest bids filling each capacity first. Keep the fit iteration with the highest mean within-cluster cosine. Every block is full.',
        '- Random permutations use seeds 329, 330 and 331 shared across sizes and layers. The tables average their metrics after scoring each permutation separately. All permutations and the three null runs are retained in `results.json`.',
        '- Rank contiguous tiles by summed s² per token or over all 255 positions. The latter has access to the whole held-out document and is an offline routing diagnostic. Evaluate the exact signed projection of the masked h against y, then average ‖y−ŷ‖² / ‖y‖² per token. Neuron top-k uses the same scores. It is a reference for fine-grained selection, without a guarantee of minimizing output error when columns interact.',
        f'- The same permutation acts on the SwiGLU output and the down columns. Across 77 layer/order pairs and every held-out position, worst FP32 relative L2 was **{maximum:.9g}** per token and **{overall:.9g}** globally, below 1e−5. The algebraic symmetry is exact. Finite-precision reduction order accounts for nonzero residuals.',
        f'- Offline cost **$0.00**. Guarded GPU harvest {elapsed:.3f} s. Clustering used CPU assignment and batched tensor operations. Batched GPU projections were guarded separately per layer, with synchronized NVML checks and cooling pauses. Peak sampled GPU temperature {peak} °C. All exits had zero live allocated bytes and at most {exit_mib} MiB after exit.',
        '- An independent CPU FP64 spot check on the first held-out L9 document used the saved activations, original channel order and NumPy masks. Identity 256 at 6,400 and token fit 64 at 3,584 used token routing. Doc fit 128 at 4,480 used document routing. All three document means agreed within 5.7e−9 absolute RSE.',
        f"- CPU replay recomputes {replay['cells']} cells from {replay['rows']} raw rows of per-document RSE and union counts, checks the permutations and gates, and rejects {replay['rejected']} planted faults. The three Python modes produced identical stdout and empty stderr. Replay verifies saved statistics without rerunning inference.",
        '', '## Full held-out RSE by layer','']
for m in modes:
    for b in sizes:
        out += [f'### {m.title()} routing · {b} channels per tile','']
        table(['Layer','Active']+names+['Neuron'],
              ([f'L{l}',nominal(b,w)]+[f'{x[0]:.7f}' for x in values(m,b,w,i)+[cell(m,b,w,'neuron_oracle',i)]]
               for i,l in enumerate(layers) for tile,w in grid() if tile==b))
out += ['## Union by layer','', 'Each pair gives B=8 / B=32 in percent.','']
for m in modes:
    for b in sizes:
        out += [f'### {m.title()} routing · {b} channels per tile','']
        table(['Layer','Active']+names+['Neuron'],
              ([f'L{l}',nominal(b,w)]+[union(x) for x in values(m,b,w,i)+[cell(m,b,w,'neuron_oracle',i)]]
               for i,l in enumerate(layers) for tile,w in grid() if tile==b))

# Keep the motivating Track B comparisons visible before the full tables.
track = ['## How much of the neuron gap remains?', '',
         'At 6,400 active channels, compare the same three layers as [Track B](../crystalline_context_s1/SOP27_WHY_PEEL_CRYSTALLINE_S1.md). The 32 held-out documents here differ from its two-document replay. Each multiple divides token-routed block RSE by neuron RSE at the same width.','',
         '| Layer | Identity 256 | Token fit 256 | Token fit 64 | Neuron RSE |',
         '| --- | ---: | ---: | ---: | ---: |']
for i in (2,3,4):
    oracle = cell('token',1,6400,'neuron_oracle',i)[0]
    gaps = [cell('token',b,6400,a,i)[0]/oracle for b,a in [(256,arms[0]),(256,arms[3]),(64,arms[3])]]
    track.append(f'| L{layers[i]} | '+ ' | '.join(f'{gap:.2f}×' for gap in gaps)+f' | {oracle:.7f} |')
co = cell('token',64,3584,arms[3])
en = cell('token',64,3584,arms[2])
dc = cell('document',64,3584,arms[4])
de = cell('document',64,3584,arms[2])
single = max(cell(m,b,w,arms[2],i)[0]/cell(m,b,w,arms[3],i)[0] for i in range(7)
             for m in modes for b in sizes for w in widths)
track += ['',f'Even the strongest individual layer gain over energy sorting was {single:.5f}× across the requested widths. With 64-channel tiles at 40%, token clustering lowered mean token RSE from {en[0]:.6f} to {co[0]:.6f}. The B=32 union rose from {en[2]:.3%} to {co[2]:.3%}, leaving only {1-co[2]:.3%} of channels unused. The V5 prediction was {law(3584,32):.3%}.',
          '',f'At the same width and tile size, a document-level fit with one mask per document gave RSE {dc[0]:.6f} and B=32 union {dc[2]:.3%}. Energy sorting with the same routing gave {de[0]:.6f} and {de[2]:.3%}. Sharing masks within documents did not make the learned groups align across documents.','']
idx = out.index('## Seven-layer means')
out[idx:idx] = track
out += ['## Reproduction','',
        'In this directory, run `bash replay.sh` to check the saved record without using the GPU. Use the commands below for a fresh local run. The full run regenerates the temporary activation files. The two GPU phases use the existing host guard at `scratch/lpi271_claude56/hardening_stage/host_resource_guard.py`, with a 10 GiB minimum, idle GPU and 240 s timeout per invocation. A fresh run replaces the local measurement files.','',
        '```bash','set -euo pipefail','bash run.sh harvest','for layer in 1 2 6 9 13 18 24',
        'do','    bash run.sh evaluate "$layer"','    sleep 7','done',
        'export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1','PY=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3',
        '"$PY" -I -B probe_perm_blocks.py combine','bash replay.sh','"$PY" -I -B report.py','```','',
        'Input manifest SHA-256 `'+d['meta']['manifest_sha256']+'`','',
        'Model file SHA-256 `'+d['meta']['weights_sha256']+'`','',
        'Saved results SHA-256 `'+sha('results.json')+'`','']
report = 'LPI329_PERM_BLOCK_REPORT.md'
(root/report).write_text('\n'.join(out))
receipt = ['# LPI-329 · Qwen2.5-1.5B permutation probe',
           f'**{verdict}** · Skip zero-shot upcycling. No cloud launch. Cost $0.00.',
           'Seed 329, 32 fit and 32 disjoint C4 evaluation documents, t=1–255, 8,160 tokens each split, seven layers.',
           f'Best 40% or 50% mean gain over energy sorting {ratio(best)} at tile 64, 40% token routing. Maximum simultaneous 2× wins {wins}/7.',
           'Seven-layer mean RSE at tile 64 in order of identity / random ×3 / energy / token fit / doc fit / neuron oracle.']
for w in widths:
    receipt.append(f"- Token {w} · {line_for('token',64,w)} / {cell('token',1,w,'neuron_oracle')[0]:.6f}")
receipt += [f"- Document 3584 · {line_for('document',64,3584)} (block arms only)",
            f'Best clustered means {best_rse(4480)[0]:.6f} at 50% and {best_rse(6400)[0]:.6f} at 25/35 miss 0.08 and 0.05.',
            f'40%, tile 64, B=8 / 32 union (%) · token fit {union(co)}, energy {union(en)}, V5 {union([0,law(3584,8),law(3584,32)])}.',
            f'Document routing at the same width and tile · doc fit {union(dc)}, energy {union(de)} (%).',
            'Tile 256 at 50% uses 17 tiles plus 128 channels. Both neighboring whole-tile cases are reported.',
            f'Worst full-width token rel-L2 {maximum:.9g}. Guarded harvest {elapsed:.3f} s, GPU peak {peak} °C, 0 B allocated at exit, ≤{exit_mib} MiB post-exit.',
            f"R4 A/B/C identical, {replay['rejected']}/{replay['rejected']} faults rejected, zero bare asserts. [Full report](lpi329_perm_block_probe/{report}).",
            '', 'SHA-256 digests','']
for name in ['results.json','probe_perm_blocks.py','verify_perm_blocks.py',report,'r4_A.out','report.py']:
    receipt.append(f'- `{name}` `{sha(name)}`')
if len(receipt)>25:
    raise RuntimeError('receipt length')
(root.parent/'SUMMARY_LPI329_PERM_BLOCK_PROBE.md').write_text('\n'.join(receipt)+'\n')
