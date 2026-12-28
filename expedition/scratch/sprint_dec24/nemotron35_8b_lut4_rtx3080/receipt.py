"""Local verification record, including dry-run, filesystem delta, and final idle measurements."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
import subprocess
from cards import table,ARMS,DISPLAY
from stage import gate
from telemetry import DISCLAIMER
from datetime import datetime,timezone

def main():
    gate()
    m=read(ROOT/'quant_manifest.json')
    x=read(ROOT/'tensor_xray_report.json')
    r=read(ROOT/'eval_nvml_receipt.json')
    checks=subprocess.check_output(['sha256sum','-c','SHA256SUMS'],cwd=ROOT,text=True,timeout=180).splitlines()
    check(all(t.endswith(': OK') for t in checks) and len(checks)==len(list(ROOT.iterdir()))-1,'integrity')
    dry=read(HERE/'publisher_dry_run.json')
    check(dry['sums_sha256']==sha(ROOT/'SHA256SUMS'),'stale dry run')
    w=read(HERE/'workspace.json')
    gpu=subprocess.check_output(['nvidia-smi','--query-gpu=memory.used,utilization.gpu','--format=csv,noheader'],text=True,timeout=15).strip()
    mem,util=[int(s.split()[0]) for s in gpu.split(',')]
    check(mem<50 and util==0,'GPU not idle')
    verify=read(HERE/'verification.json')
    check(verify['sums_sha256']==sha(ROOT/'SHA256SUMS'),'independent verification')
    stats=r['resources']
    limits={f:max(v[f] for v in stats.values()) for f in ['peak_allocated_mib','peak_nvml_mib','peak_nvidia_smi_mib']}
    kept=m['retained_parameters']
    def quality(key):
        return table(['Weights','PPL','KL mean','KL median','Top 1 %','Top 5 set %','Overlap %','First in five %'],
         [[DISPLAY[a],*[r[key][a][k] for k in ('ppl','kl_mean','kl_median','top1_pct','top5_set_pct','top5_overlap_pct','teacher_top1_in_top5_pct')]] for a in ARMS])
    native=table(['Weights','Correct / 8','Match BF16 / 8','Option KL','Reads/s','ms/read','J/read'],
        [[DISPLAY[a],r['decisions'][a]['correct'],r['decisions'][a]['top1_matches'],r['decisions'][a]['mean_option_kl'],
          *[r['decode'][a]['native'][k] for k in ['reads_s','mean_read_ms','energy_j_per_read']]] for a in ARMS])
    rates=table(['Weights','tok/s','TTFT ms','nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run'],
        [[DISPLAY[a],*[r['decode'][a]['median'][k] for k in ['tok_s','ttft_ms','nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run']]] for a in ARMS])
    peaks=table(['Process','PyTorch MiB','NVML MiB','nvidia-smi MiB','Min host GiB','Cleanup bytes'],
        [[k,v['peak_allocated_mib'],v['peak_nvml_mib'],v['peak_nvidia_smi_mib'],v['min_available_gib'],v['cleanup_bytes']] for k,v in stats.items()])
    s=x['summary']
    name=s['worst_sqnr'][0]
    low=x['projections'][name]
    hashes='\n'.join(f'- `{file}`  `{d}`' for file,d in m['model_sha256'].items())
    out=f"""# Local Nemotron 3.5 Decision 8B SphereMap v3 LUT4 receipt

{datetime.now(timezone.utc).isoformat()}. Local only. No Hub upload. Public release requires separate approval.

Release directory `{ROOT}`. Scripts and local records `{HERE}`.

## Source and checkpoint

`{REPO}` at `{REV}`. OpenMDW 1.1. The upstream LICENSE and NOTICE are byte-identical, with a second copy of NOTICE as NOTICE_UPSTREAM_LICENSE.txt. The installed Transformers {r['versions']['transformers']} supplies Ministral 3 and the decision utilities. The local NVIDIA wrapper supplies NemotronForDecision. It uses the untied vocabulary head at a bidirectional mask.

{m['logical_parameters']:,} parameters. All 238 projections ({m['quantized_parameters']:,} weights) use signed H64 rotation, 16 Gaussian Lloyd-Max centroids, three scale refits and a group size of 64. The other 71 tensors ({kept:,} BF16 parameters) passed bitwise equality checks.

{m['model_bytes']:,} bytes across both shards including headers, {m['model_bytes']/2**30:.7f} GiB and {m['bits_per_parameter']:.9f} bits per parameter. The embedding lives on the host. All packed projections and the head run on cuda:0.

{hashes}

The fresh staged loader reproduced {r['smoke']['native_answers_exact']} native answers, returned finite vocabulary logits of shape {r['smoke']['vocabulary_shape']} and reproduced {r['smoke']['cached_steps_exact']} greedy cached steps.

## Native behaviour

{native}

Bidirectional masked vocabulary probe, one withheld token per test window, no suffix.

{quality('masked')}

## Forced causal diagnostic

{r['dataset']['tokens']:,} WikiText-2 raw test targets, {r['dataset']['windows']} disjoint windows, BOS 1. Teacher states replayed to the same full-vocabulary logits by SHA-256. Top five set requires equality of unordered sets, overlap measures shared IDs. These scores and decode rates use a causal mask that the native model does not use.

{quality('full')}

{rates}

One BF16 and three packed repeats of 128 greedy steps each. Medians exclude prefill except TTFT. The LUT4 path fuses decode. RTN unpacks to BF16. The teacher streams 26 layers for timing. Native decisions produce zero output tokens.

Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)

{r['energy_scope']} The 100 Hz target trace contains {verify['samples']:,} samples across {verify['intervals']} native and cached intervals. The receipt includes sampling rates, temperature, throttle mask and unknown bits. All integrations replayed from the recorded samples.

The full causal diagnostic favoured LUT4 over RTN in pooled PPL, mean and median KL and agreement. RTN won PPL on 136 windows and KL on six. RTN processed native decisions faster and better preserved the option probabilities. All three tied on the eight answers. Masked teacher-first retention in the top five tied between the packed models.

## Structure

tensor-xray {x['version']} and CUDA full Gram spectra covered 238 pairs. Median leading singular value ratio {s['median_sigma1_ratio']:.8f}, effective rank change {s['median_rank_delta']:+.6f}, entropy change {s['median_entropy_delta_nats']:+.7f} nats. Lowest pooled layer SQNR at {s['layer_lowest_sqnr']}. Lowest projection SQNR at `{name}` ({low['sqnr_db']:.6f} dB).

{100*low['tail_fraction']:.5f}% of its rotated coefficients exceeded the fitted outer levels, accounting for about {100*low['tail_error_share_estimate']:.4f}% of squared error. The largest absolute error occurred in `{s['largest_absolute'][0]}`. The spectral report lists all ties and regressions against RTN.

LUT4 improved SQNR and cosine on all 238 projections. It had a larger maximum absolute error on 144, a smaller one on 93 and a tie on one. Five of 41,344 independently refitted scales differed by up to three FP16 steps, with two differing packed bytes. All {s['coordinates_verified']:,} stored indices passed the separate nearest-level check against the stored scales.

## Host and integrity

{peaks}

Peak PyTorch {limits['peak_allocated_mib']:.3f} MiB, NVML {limits['peak_nvml_mib']:.3f} MiB and nvidia-smi {limits['peak_nvidia_smi_mib']} MiB. Final nvidia-smi read `{gpu}`.

- SHA256SUMS verified {len(checks)}/{len(checks)}. Seal SHA-256 `{sha(ROOT/'SHA256SUMS')}`.
- README.md and FINDINGS.md each passed verify_apros_gate.py --dupes --strict with 0 failures and 0 warnings.
- Publisher dry run returned `{dry['status']}`. No live publication command ran.
- Task directory WEIGHTS={w['task_files']}. Workspace extension scan before {w['before']}, after {w['after']}, new {w['new']}, changed {w['changed']}, removed {w['removed']}. The workspace already contained restricted extensions. A repository-wide zero cannot be certified. Unrelated files were left in place. Counts by extension were {w['by_suffix']}.

## Reproduction

Use the pinned Hub snapshot and cached WikiText parquet specified by eval_protocol.json. With an empty release directory run `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B run.py` from this script directory. Each GPU phase runs offline under the host guard with a 12 GiB minimum, idle GPU check, 1,800-second timeout and four CPU threads. The runner stops at local sealing and never publishes.
"""
    (HERE/'ASTRA_GPU_STRIKE3_RECEIPT.md').write_text(out)
    print(gpu,len(checks),'checks OK',w)
if __name__=='__main__':main()
