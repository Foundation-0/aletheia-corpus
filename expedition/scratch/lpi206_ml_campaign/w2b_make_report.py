#!/usr/bin/env python3
import hashlib,json,math
from pathlib import Path
import numpy as np
R=Path(__file__).resolve().parent
read=lambda p:json.loads((R/p).read_text())
sha=lambda p:hashlib.sha256((R/p).read_bytes()).hexdigest()
s=read('w2b_summary.json'); g=s['group_metrics']; comp=s['comparisons']; geo=read('w2b_expert_geometry.json'); bf=read('w2b_bf16_spectra.json'); t=read('w2b_tangent_alignment.json'); full=read('w2b_inkling2_full24.json'); r4=[read('w2b_r4_'+m+'.json') for m in ('normal','optimized','warning')]
if not all(x==r4[0] for x in r4) or [x for x in full['rows'] if x['layer'] in r4[0]['layers']]!=r4[0]['rows']: raise ValueError('R4 or full subset mismatch')
cross=geo['cross_expert']; mat=np.array(cross['matrix']); obs=np.diag(mat).mean(); rng=np.random.default_rng(207); n=mat.shape[0]; ex=0; draws=50000
for _ in range(draws): ex+=mat[np.arange(n),rng.permutation(n)].mean()>=obs
p=(1+ex)/(draws+1)
table='| group | pooled relative shift | norm ratio | cosine | angle ° | flip rate | mean tensor expert Gini |\n|---|---:|---:|---:|---:|---:|---:|\n'
labels={'pre':'Pre L0–5','core':'Core L6–17','post_nvfp4':'Post NVFP4 L18–19','exit_mxfp8':'Exit MXFP8 L20–23'}
for k,label in labels.items():
 m=g[k]; table+=f"| {label} | {m['relative_frobenius']:.6f} | {m['norm_ratio']:.6f} | {m['cosine']:.6f} | {m['angle_degrees']:.4f} | {m['code_flip_rate']:.6f} | {m['mean_tensor_expert_gini']:.6f} |\n"
pt='\n'.join(f"- {k}: Δ={v['difference']:+.6f}, p={v['p_two_sided']:.6g} ({v['unit']})." for k,v in comp.items())
sp='\n'.join(f"- L{z['layer']} expert 0 w13: effective rank {z['effective_rank_energy']:.3f}, participation ratio {z['participation_ratio']:.3f}, top-32 energy {z['top32_energy']:.4%}." for z in geo['sample_experts'])
bsp='\n'.join(f"- `{z['name']}`: effective rank {z['effective_rank_energy']:.3f}, participation ratio {z['participation_ratio']:.3f}, top-32 energy {z['top32_energy']:.4%}." for z in bf if 'effective_rank_energy' in z)
report=f'''# W2-B Inkling-2 expert anatomy: measured geometry, bounded interpretation

The guarded CPU scan completed all 24 layers and 48 expert tensors. Three-mode R4 parity passed for layers 0, 6, 12, 20 and 23, and these rows equal the corresponding full-scan rows. The experiment establishes weight-space changes under the specified decode; it does not establish a causal training mechanism or functional exit gate. **MXFP8 is provisional** pending validation against the original model runtime. P-values are exploratory, with no multiplicity correction.

## Full layer groups

{table}
All rows pool squared norms and dots over both matrices and all experts; Gini is the mean of each tensor's 128-expert delta-energy Gini. Flip rates count nibbles for NVFP4 and bytes for MXFP8, so they are not directly comparable. Individual tensor results and 128 per-expert sums are in `w2b_inkling2_full24.json`. Float64 reductions cover every encoded weight but are not exact real arithmetic. Ordered scale/code/interaction fractions in the JSON obey Δ=q₀(s₁−s₀)+(q₁−q₀)s₁; squared contributions require the interaction and depend on decomposition order.

L0 w13 has θ={full['rows'][0]['metrics']['angle_degrees']:.6f}°, norm ratio {full['rows'][0]['metrics']['norm_ratio']:.6f}, and relative shift {full['rows'][0]['metrics']['relative_frobenius']:.6f}. Equal norms and a nonzero angle do not mean Δ is wholly tangent: with r=||Wf||/||Wb||, c=cos θ, the parallel and perpendicular squared fractions of Δ are (rc−1)² and r²(1−c²), normalized by their sum. The L0 fractions are {full['rows'][0]['metrics']['radial_projection_delta_energy_fraction']:.4%} parallel and {full['rows'][0]['metrics']['orthogonal_delta_energy_fraction']:.4%} perpendicular. This is different from comparing r−1 with sin θ.

## T1: layout and verification

The checkpoint `hf_quant_config.json` declares 40 NVFP4 tensors, blocks [1,16], amax_denominator, and eight MXFP8 tensors, blocks [32,32]. NVFP4 checkpoint shapes use U8 packed codes, E4M3 scales per 16 values, per-expert F32 `_amax` and F32 scalar `_outer_scale_denominator`; there is no `weight_scale_2` for these expert tensors. The E2M1 values are 0, 0.5, 1, 1.5, 2, 3, 4, 6 with sign bit. Safetensors header and F32 bytes are little-endian; nibble order is a distinct question. The local reference `scratch/track2b_v2/converged_v2_packer.py` uses low then high. On L0 w13 expert 0, both orders give exactly identical aggregate sums: swapping both checkpoints permutes corresponding coordinates, so this test cannot validate the true order. Nor does a locally written reference establish the original runtime's layout. No original checkpoint `modeling_*.py` is cached in its snapshot.

For MXFP8 the header has F8_E4M3 codes and U8 scales shaped for one exponent per row of 32; `scratch/silinkling3_work/modeling_siliquant_inkling2.py` independently implements row-32 UE8M0, 2^(code−127). The checkpoint config's [32,32] is unresolved relative to this storage convention. Finite/shape checks and agreement with a local implementation are not an original-runtime validation. In particular, do not promote the MXFP8 numerical comparison to a proven layout or interpret bytes flipped across formats as directly comparable.

## Direction, indexing and spectra

The L0 w13 cross-expert cosine matrix was estimated on 8,192 evenly spaced coordinates per expert: mean diagonal {cross['mean_diagonal_cosine']:.6f}, maximum off-diagonal {cross['max_off_diagonal_cosine']:.6f}, diagonal is the largest entry in {cross['diagonal_argmax_count']}/128 rows. A label-permutation null on this sample (50,000 column permutations, seed 207) gives one-sided p={p:.6g}; sampled coordinates and label exchangeability limit the claim. This argues against a simple re-indexing but is not the exact full-coordinate cosine matrix.

A distinct sample-based test uses each expert's normalized tangent at its base vector. Mean off-diagonal tangent cosine is {t['mean_tangent_pair_cosine']:.7f}; independent expert sign flips give one-sided p={t['null_p_one_sided']:.6g} over {t['draws']} draws. This detects a common additive tangent direction under that null, not all possible shared rotations; a common orthogonal transformation can produce weakly aligned tangents for different inputs. Consequently shared rotation versus independent diffusion is **not identified**.

Energy effective rank is exp(−Σpᵢ log pᵢ), participation ratio 1/Σpᵢ², with pᵢ=σᵢ²/Σσ². Full SVDs of expert 0 w13 delta matrices, dequantized and solved in float32, give:
{sp}

Full float64 SVDs of the four requested BF16 matrices give:
{bsp}

`model.llm.attn_res.attn_queries.5` is an F32 vector, shape [2304], relative shift {bf[2]['relative']:.6f}, not a BF16 matrix. An SVD after arbitrary reshape would be coordinate dependent. Broad spectra in these selected matrices do not exclude structured low-rank components or establish the full model's rank profile.

A determinant from independently oriented SVD bases is not a well-defined chirality measurement: flipping one singular vector's sign changes the reported orientation without changing the represented matrix. When an orthogonal map is constrained only on a proper subspace, its orthogonal-complement extension can have either determinant. Thus no intrinsic SO(d) vs O(d) conclusion is warranted without a physically fixed orientation and a uniquely specified full-space map; no such claim is made here.

## Exploratory matched nulls

The following are 50,000 random permutations or paired sign flips, seed 207, two-sided with plus-one correction. Layer is the sampling unit; w13 and w2 relative shifts are averaged within a layer, while BF16 categories use pooled per-layer norms. Controllers exist on 12 layers. Exchangeability/sign-symmetry and independent layer interpretation are assumptions, not established by a single model pair; adjacent layers, depth and bit format are confounded. Significance is not a causal claim or adjusted for multiple comparisons.
{pt}

The mean expert relative shift changes by {s['adjacent_mean_relative_difference']['5-6']:+.6f} from L5 to L6, {s['adjacent_mean_relative_difference']['17-18']:+.6f} from L17 to L18, and {s['adjacent_mean_relative_difference']['19-20']:+.6f} from L19 to L20. L19–20 is not the largest adjacent discontinuity, and the decline already begins in the NVFP4 layers. The MXFP8 group is lower under the provisional decoder but storage format is confounded with depth; this does not prove Track 3's functional “Two-Gate Cathedral” exit gate.

## SOP-25 / SOP-27: recursive why-peeling

**T1 — what is observed?** The checkpoint stores different codes and scales; decoded, the early expert differences are broadly distributed, the L5–L6 boundary rises and later shifts decline. Selected BF16 controller changes are large. The quantization boundary is explicitly declared and the sampled expert matching is diagonal. These are descriptive results, not runtime tests.

**T2 — why can this pattern arise without the proposed story?** Fine-tuning, independent or shared parameter changes, expert coupling, scale evolution, quantization, and architecture-dependent constraints can each alter the same metrics. A high flip rate is not a large real-valued update, norm preservation is not a unique rotation, low Gini is not identical update direction, and an SVD basis does not supply an orientation. The exact identity is ||f−b||²/||b||²=1+r²−2r cos θ, not a causal explanation.

**T3 — what would discriminate?** First compare both checkpoint decoders with the original runtime on known fixed inputs, especially MXFP8. Then use held-out activations, routing frequencies, token/layer-matched interventions and expert swaps, and compare alternative same-format checkpoints. Test depth-conditioned versus format-conditioned discontinuity with controls and use prespecified permutation families and multiplicity correction. Probe an explicitly specified common rotation against independent diffusion with out-of-sample experts; fix a reference orientation before chirality testing.

**T4 — stopping point.** No weights-only comparison identifies why training caused the changes, factual storage, loop behavior or an exit gate. These causal interpretations remain hypotheses; precise provenance and training controls are absent. The available evidence does not satisfy formal-proof/ablation promotion under SOP-25/27.

## Reproducibility and limits

The required root `scripts/host_resource_guard.py` does not exist. Runs used `python3 -I -B publish/aletheia-corpus/expedition/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B scratch/lpi206_ml_campaign/decode_inkling2_full24.py` with `CUDA_VISIBLE_DEVICES=''`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`. The full-run output file was created less than 86.8 seconds after the log file's creation, which preceded the successful launch; this bounds elapsed wall time but is not a dedicated timer measurement. A mid-run `/proc` reading showed VmHWM 48,608 KiB; final peak RSS was not recorded, so the 2.5 GiB bound is not certified. Geometry and SVDs ran separately and are excluded from the full-scan timing.

The first eight tensor aggregates match the earlier W2-A implementation within 1.7e−14 relative error. The three R4 output files have identical SHA-256 `{sha('w2b_r4_normal.json')}`. This verifies identity only for the five-layer subset, not three independent full runs; those subset rows also exactly equal the full-run rows. No unmeasured results are inferred from the R4 check.
'''
(R/'REPORT_W2B_INKLING2_24LAYER_ANATOMY.md').write_text(report)
lines=['# W2-B receipt — full scan complete; MXFP8 interpretation provisional', 'Group | pooled shift | norm ratio | cosine | angle | flip | mean expert Gini']
for k,label in labels.items():
 m=g[k]; lines.append(f"{label} | {m['relative_frobenius']:.6f} | {m['norm_ratio']:.6f} | {m['cosine']:.6f} | {m['angle_degrees']:.4f} | {m['code_flip_rate']:.6f} | {m['mean_tensor_expert_gini']:.6f}")
lines += ['T1: low/high nibble L0 expert 0 sums equal by symmetry; order not independently validated.', 'NVFP4: E2M1 + E4M3 scale + amax/denominator; no weight_scale_2. MXFP8: row-32 UE8M0 provisional; config says [32,32].',f"Cross expert L0 sampled 8192 coords: diagonal {cross['mean_diagonal_cosine']:.6f}, max off-diagonal {cross['max_off_diagonal_cosine']:.6f}, {cross['diagonal_argmax_count']}/128 row maxima; permutation p={p:.6g}.",f"Expert 0 w13 Δ effective ranks L0/6/12/20/23: "+'/'.join(f"{z['effective_rank_energy']:.2f}" for z in geo['sample_experts'])+'.',f"BF16 Δ effective ranks L6 controller/L5 attn/L6 attn/L8 controller: "+'/'.join(f"{z['effective_rank_energy']:.2f}" for z in bf if 'effective_rank_energy' in z)+'.',f"p core/pre={comp['core_vs_pre']['p_two_sided']:.6g}; core/post-NV={comp['core_vs_post_nvfp4']['p_two_sided']:.6g}; MX/NV={comp['exit_mxfp8_vs_nvfp4']['p_two_sided']:.6g}.",f"p controller/expert={comp['controller_vs_experts']['p_two_sided']:.6g}; controller/router={comp['controller_vs_router']['p_two_sided']:.6g}; router/expert={comp['moe_router_vs_experts']['p_two_sided']:.6g}.",f"L0 sampled tangent mean pair cosine {t['mean_tangent_pair_cosine']:.7f}, sign-flip p={t['null_p_one_sided']:.6g}; shared rotations not identified.", 'Nulls exploratory; layer exchangeability assumed; depth/format confounded; no causal exit-gate claim.', 'R4 PASS: byte-identical three modes on L0/6/12/20/23 and identical to full-run selected rows.', 'Full output created <86.8 s after pre-launch log creation; observed mid-run HWM 48,608 KiB, final peak unmeasured.']
for label,file in [('decoder','decode_inkling2_full24.py'),('full JSON','w2b_inkling2_full24.json'),('summary','w2b_summary.json'),('geometry','w2b_expert_geometry.json'),('R4 each','w2b_r4_normal.json'),('report','REPORT_W2B_INKLING2_24LAYER_ANATOMY.md')]: lines.append('SHA-256 '+label+' '+sha(file))
if len(lines)>25: raise ValueError('receipt too long')
(R/'RECEIPT_W2B.md').write_text('\n'.join(lines)+'\n')
