"""Publish the measured values at JSON precision, with verification results."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyse import SCOPE, read, require
from stage import root

NAMES=dict(bf16='BF16',ih4='Tier 2 IH-4',fused='Fused IH-4',lut='Gaussian LUT4',
           protected='LUT4 + W8 Protected',raw='Reference LUT, unrotated down',
           metal='Reference LUT, signed H64, three refits',rms='Gaussian LUT4, RMS only',
           loop='LUT4 + W8, three shared layers')
ORDER=('bf16','ih4','fused','lut','protected')
def vals(series,digits=4):
    return ' / '.join(f'{x:.{digits}f}' for x in series)
def triple(d,digits=3):
    return vals([d[k] for k in ('mean','min','p10')],digits)
def verify_prose(path):
    gate=Path.home()/'Projects/expedition/scripts/verify_apros_gate.py'
    cmd=['python3','-I','-B',str(gate),str(path),'--dupes','--strict','--json']
    report=json.loads(subprocess.check_output(cmd,text=True))
    require(report['ok'] and not report['summary']['warnings'],str(report['files']))
    print(path.name,'verify_apros_gate.py --dupes --strict 0/0 PASS')
def main():
    data=read(root/'eval_nvml_receipt.json')
    winner=data['decision']['winner']
    meta=data['weights'][winner]
    verify_prose(root/'README.md')
    subprocess.run(['bash','audit.sh'],check=True)
    smoke=data['staged_check']
    require(smoke['perplexity']['match'] and smoke['chat_match'] and smoke['decode']['match'],'smoke')
    worker=data['workers']['smoke-sealed']
    require(worker['cleanup_bytes']==0 and worker['exit_mib']<50,'smoke cleanup')
    mem=int(subprocess.check_output(['nvidia-smi','--id=0','--query-gpu=memory.used','--format=csv,noheader,nounits']))
    require(mem<50,'GPU busy')
    lines=['# Dory 2.0 4B on the RTX 3080 Laptop GPU (8 GiB)','',
        f"**{NAMES[winner]}** won with the lowest KL among eligible models. Six down projections use W8. `model.safetensors` is {meta['file_bytes']} bytes. SHA-256 `{meta['sha256']}`.",
        '',
        'WikiText-2 raw test used 301,616 targets and four loops. The controls use the first 16,384 targets. Each row compares with BF16 on matching targets. Fused IH-4 shares the Tier 2 score because only single-token decode changes. Each decode series reports medians and memory maxima over three 128-token repeats after warmup. Wh covers one repeat.',
        '',
        '| Model | Windows | PPL | ΔPPL | KL from BF16 (nats/token) | Top-1 agreement (%) |',
        '|---|---:|---:|---:|---:|---:|']
    def quality_row(k,n,values):
        v=values['ih4' if k=='fused' else k]
        label=NAMES[k]+(' (shared)' if k=='fused' else '')
        return f"| {label} | {n} | {v['ppl']} | {v['delta_ppl']:+} | {v['kl']} | {v['top1_pct']} |"
    lines.extend(quality_row(k,590,data['quality']) for k in ORDER)
    lines.extend(quality_row(k,32,data['controls_first_16384']) for k in ('bf16','raw','metal','rms','loop'))
    lines+=['',
            '| Series | Model | tok/s | PyTorch peak MiB | NVML peak MiB | W (`nvml_avg_power_w`) | J/tok (`energy_j_per_tok`) | tok/J (`energy_tok_per_j`) | Wh/run (`energy_wh_run`) |',
            '|---|---|---:|---:|---:|---:|---:|---:|---:|']
    for series,label in [('decode','Primary'),('interleaved','Interleaved')]:
        for k in ORDER:
            s=data[series][k]['summary']
            cells=[str(s[key]) for key in ('tok_s','peak_allocated_mib','used_mib','nvml_avg_power_w',
                                            'energy_j_per_tok','energy_tok_per_j','energy_wh_run')]
            lines.append('| '+' | '.join([label,NAMES[k],*cells])+' |')
    lines+=['',f"Uncontrolled laptop measurements at 100 Hz. {SCOPE.split('. ')[0]}. {data['disclaimer']}",'',
            f"Reload matched chat, losses on {smoke['perplexity']['tokens']:,} targets and 128 decode tokens. CUDA allocations after cleanup were 0 bytes. Post-exit `nvidia-smi` read {worker['exit_mib']} MiB. README `verify_apros_gate.py --dupes --strict` 0/0 PASS. `audit.sh` WEIGHTS=0 added."]
    require(len(lines)<=35,'line limit')
    result='\n'.join(lines)+'\n'
    Path('FINDINGS.md').write_text(result)
    verify_prose(Path('FINDINGS.md'))
    (root/'FINDINGS.md').write_text(result)
if __name__=='__main__': main()
