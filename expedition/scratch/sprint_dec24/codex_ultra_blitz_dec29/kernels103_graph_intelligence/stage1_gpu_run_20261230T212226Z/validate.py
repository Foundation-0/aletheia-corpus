"""Cross-check the final report, peer table, completeness and the public text rules."""
from pathlib import Path
import sys, re, csv, json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from tables import D, energy, summed, units, arms, gates, seeds, read, pair

def require(ok, description):
    if not ok: raise ValueError(description)

def table_check(markdown):
    columns=0
    for line in markdown.splitlines():
        if not line.startswith('|'):
            columns=0
            continue
        if columns==0: columns=line.count('|')
        require(line.endswith('|') and line.count('|')==columns,line)
report=(D.parent/'ASTRA61_GPU_KERNELS103_REPORT.md').read_text()
peer=(D.parent/'KERNELS_103_RESPONSE_WITH_GPU.md').read_text()
table_check(report)
table_check(peer)
for target in re.findall(r'\]\(([^)]+)\)',report):
    if not target.startswith('#'): require((D.parent/target).exists(),target)
require(len(list(D.glob('24*-*.jsonl.gz')))==24,'run files')
require(len(list(D.glob('24*-*.json')))==24,'arm summaries')
for file,n in [('gate_matrix',96),('replays',84),('branches',768),('paired_negatives',1512)]:
    with (D/(file+'.csv')).open() as f:
        require(len(list(csv.DictReader(f)))==n,file)
for ext in ['.pt','.pth','.bin','.ckpt','.safetensors']:
    require(not any(p.suffix.lower()==ext for p in D.parent.rglob('*') if p.is_file()),ext)
require(not re.search(r'(?i)\b(?:ASTRA|LPI|SOP|EXP)[- _]|@|[–—]|/(?:home|root|mnt|tmp|usr|var|opt)/|[a-z]:\\|\b(?:RTX|3080|NVIDIA|AMD|Intel|OpenAI|Google|Gemini|Anthropic|Claude|GPT|Llama|Qwen|Torch|PyTorch|Codex|CUDA|NVML|HuggingFace)\b',peer),'public text')
perf=[l.strip('|').split('|') for l in peer.splitlines() if l.startswith('| ') and l.count('|')==7 and re.match(r'\| (?:0 |1 |2 |3a |3b |A |B |Whole-word)',l)]
require(len(perf)==8,'peer table size')
for a,row in zip(arms,perf):
    e=energy(summed(a))
    expected=[pair(summed(a,us)['metrics']) for us in (units[:3],units[3:])]
    expected += [f"{e['wall_ns']/energy(summed('0'))['wall_ns']:.2f}x",f"{e['peak_bytes']/2**20:.2f}",f"{e['energy_j_per_correct']:.2f}" if e['correct'] else 'NA']
    require([x.strip() for x in row[1:]]==expected,(a,row,expected))
for a in arms:
    nums=[sum(gates(a,s,u)[k] for s in seeds for u in units if gates(a,s,u)[k] is not None) for k in ('actual','reject','unsafe','retract','abstain','latency','board_efficiency')]
    vals=list(map(str,nums))
    if a=='0': vals[0]='NA'
    if a=='B': vals[:5]=['NA']*5
    require('| '+' | '.join(['Pool' if a=='pool' else a]+vals)+' |' in peer,(a,vals))
require((D/'appendix.md').read_text().strip() in report,'complete appendix')
require('PARTIAL_DIAGNOSTIC_WIN' in report and not any(x['advance'] for x in read(D/'results.json')['gates'].values()),'verdict')
print('PASS public hygiene, all peer performance and gate rows, links, table widths, 24 raw logs, 24 summaries, 96 group rows, 84 replay rows, 768 branch rows, 1512 pairs, no weights')
