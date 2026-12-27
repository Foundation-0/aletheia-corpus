from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from evidence import *
def findings(r):
    win=r['decision']['winner']
    sel=r['decision']['arms']
    desc=[]
    for a in ('A','B'):
        failures=[title for k,title in [('lower_ppl','PPL'),('lower_kl','KL'),('rate','throughput'),('energy','energy'),('memory','memory')] if not sel[a]['criteria'][k]]
        if failures:
            desc.append(f"{names[a]} failed the "+' and '.join(failures)+' check')
    verdict=f"Selected {names[win]} for `google/gemma-4-E4B-it`." if win else 'Neither candidate qualified. No release staged.'
    lines=['# Gemma 4 E4B IT on the RTX 3080 Laptop GPU (8 GiB)','',' '.join([verdict]+[text+'.' for text in desc]),
           'Selection requires lower full-test PPL and KL than IH-4, at least 97% of its median rate, at most 103% of its median J/token and at most 5.8 GiB peak NVML during decode.',
           '','| Model | Targets | PPL | ΔPPL vs BF16 | KL from BF16 (nats/token) | Top-1 (%) |',
           '|---|---:|---:|---:|---:|---:|']
    for field in ('full','first_16384','dialogue'):
        for a,d in r[field].items():
            lines.append(f"| {names[a]} | {d['tokens']} | {d['ppl']} | {d['delta_ppl']:+} | {d['kl']} | {d['top1_pct']} |")
    lines+=['','| Model | tok/s | PyTorch peak MiB | NVML peak MiB | W | J/token | tokens/J | Wh/run |',
            '|---|---:|---:|---:|---:|---:|---:|---:|']
    for a,d in r['decode']['runs'].items():
        lines.append('| '+names[a]+' | '+' | '.join(str(d['summary'][k]) for k in ['tok_s','peak_allocated_mib','peak_nvml_mib','nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run'])+' |')
    lines+=['','WikiText-2 raw test uses 571 windows with BOS 2. The 16,384-target rows cover the first 32 windows. The 255-target rows replay the v2 dialogue. Decode shows medians across three interleaved runs of 128 steps and the highest memory use. The per-layer lookup table stays in pinned host memory.',
            '','Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)',
            'NVML samples GPU board power at 100 Hz. Wall-plug system energy was outside the measurement. '+disclaimer,'']
    for a in ('A','B'):
        lines.append(f"- {names[a]} SHA-256 `{r['weights'][a]['sha256']}`")
    lines+=['- Receipt SHA-256 `'+sha('eval_nvml_receipt.json')+'`']
    check(len(lines)<=35,len(lines))
    Path('FINDINGS.md').write_text('\n'.join(lines)+'\n')

def markdown(rows,keys):
    return '\n'.join('| '+names[a]+' | '+' | '.join(fmt.format(d[key]) for key,fmt in keys)+' |' for a,d in rows.items())
def card(r):
    win=r['decision']['winner']
    check(win is not None,'gate')
    m=read('quant_manifest.json')
    fmt=[('ppl','{:.6f}'),('delta_ppl','{:+.6f}'),('kl','{:.6f}'),('top1_pct','{:.4f}')]
    perf={a:e['summary'] for a,e in r['decode']['runs'].items()}
    rates=markdown(perf,[('tok_s','{:.4f}'),('peak_allocated_mib','{:.3f}'),('peak_nvml_mib','{:.3f}')])
    energy=markdown(perf,[('nvml_avg_power_w','{:.4f}'),('energy_j_per_tok','{:.6f}'),('energy_tok_per_j','{:.6f}'),('energy_wh_run','{:.6f}'),('gpu_temp_c','{}')])
    gate=r['decision']['arms'][win]
    quality=r['full'][win]
    ci=r['delta_ci95'][win]
    k=r['numerical_checks'][win]
    sanity={a:dict(legacy=sum(x['passed'] for x in chats['original'].values()),
                  screen=sum(x['screen'] for x in chats['sanity'].values()),
                  stopped=sum(x['stopped'] for x in chats['sanity'].values()),
                  repeats=sum(x['triple_repeat'] for x in chats['sanity'].values())) for a,chats in r['chats'].items()}
    prompt=markdown(sanity,[('legacy','{}/5'),('screen','{}/4'),('stopped','{}/4'),('repeats','{}/4')])
    protected=sum(r['validation']['rows'][p]['parameters'] for p in m['recipe']['w8'])
    source='google/gemma-4-E4B-it'
    repo='ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4'
    numeric=max(k['ordered'].values())
    template=Path('model_card.template.md').read_text()
    import string
    vals=dict(name=names[win],source=source,repo=repo,revision=m['revision'],model_sha=m['model_sha256'],
              file_size=f"{m['model_bytes']:,}",params=f"{m['text_parameters']:,}",bpw=f"{m['bits_per_parameter']:.5f}",
              win_ppl=f"{quality['ppl']:.4f}",win_kl=f"{quality['kl']:.5f}",win_rate=f"{perf[win]['tok_s']:.3f}",
              win_mem=f"{perf[win]['peak_nvml_mib']/1024:.3f}",speedup=f"{gate['speedup']:.3f}",
              kl_drop=f"{-gate['kl_change_pct']:.2f}",ppl_drop=f"{-gate['ppl_change']:.4f}",
              kl_interval=f"{ci['kl'][0]:.5f}, {ci['kl'][1]:.5f}",ppl_interval=f"{ci['ppl'][0]:.4f}, {ci['ppl'][1]:.4f}",
              protected=f'{protected:,}',protected_pct=f'{100*protected/3972792320:.2f}',lut_count=len(m['recipe']['diagonal_seeds']),
              w8_count=len(m['recipe']['w8']),qfull=markdown(r['full'],fmt),qfirst=markdown(r['first_16384'],fmt),
              dialogue=markdown(r['dialogue'],fmt),rates=rates,energy=energy,prompt=prompt,
              threshold=f'{numeric:.9f}',dataset_sha=r['dataset']['ids_json_sha256'],rev=r['dataset']['revision'],
              disclaimer=disclaimer,energy_status=status,ih4=r['ih4_sha256'],upstream=m['source_sha256'],
              receipt=sha('eval_nvml_receipt.json'),loader=m['loader_sha256'],original=r['dataset']['first_512_sha256'],
              versions=', '.join(k+' '+v for k,v in r['versions'].items()))
    out=string.Template(template).substitute(vals)
    (root/'README.md').write_text(out)
    for fn in ['FINDINGS.md','eval_nvml_receipt.json']:
        shutil.copyfile(fn,root/fn)
if __name__=='__main__':
    result=read('eval_nvml_receipt.json')
    findings(result)
    if 'card' in sys.argv: card(result)
