"""Convert raw integer PMU results into exact median speed ratios and tables."""
import csv
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from statistics import median
import sys

prefix = sys.argv[1] if len(sys.argv)>1 else "raw"
groups = defaultdict(list)
with open(prefix+".csv",newline="") as stream:
    for row in csv.DictReader(stream):
        key = (row.pop("kernel"),int(row.pop("n")),row.pop("variant"))
        groups[key].append({k:int(v) for k,v in row.items()})
metrics = {}
for key,rows in groups.items():
    if sorted(r['round'] for r in rows)!=list(range(13)):
        raise ValueError(key)
    k,n,v = key
    def samples(name):
        return sorted(F(r[name], r['ops']*r['reps']) for r in rows)
    ns = samples('ns')
    cyc = samples('cycles')
    m = dict(kernel=k,n=n,variant=v,ns=ns[6],q1=ns[3],q3=ns[9],iqr=ns[9]-ns[3],
             Mops=1000/ns[6],cycles=cyc[6],cycles_q1=cyc[3],cycles_q3=cyc[9],
             tsc=median(samples('tsc')),ins=median(samples('instructions')))
    for parity,names in enumerate((('p0','p1','p5'),('p23','L1replace','L2fill'))):
        selected = [r for r in rows if r['round']%2==parity]
        for src,out in zip(('p0_or_p23','p1_or_l1replace','p5_or_l2fill'),names):
            m[out+'_per_op'] = median(F(r[src],r['ops']*r['reps']) for r in selected)
            m[out+'_per_cycle'] = median(F(r[src],r['cycles']) for r in selected)
    metrics[key] = m

for (k,n,v),m in metrics.items():
    speed = metrics[k,n,'standard']['ns']/m['ns']
    m.update(speed=speed,ratio_exact=str(speed),ns_exact=str(m['ns']))

def fmt(x):
    return f"{float(x):.7f}" if isinstance(x,F) else str(x)


with open(prefix+"-metrics.csv","w",newline="") as f:
    writer = csv.DictWriter(f,fieldnames=list(next(iter(metrics.values()))),lineterminator="\n")
    writer.writeheader()
    for key,m in sorted(metrics.items()):
        writer.writerow({k:fmt(v) for k,v in m.items()})
if prefix!="raw":
    sys.exit(0)


def table():
    yield "| Workload | N or batch | Variant | ns/op | Q1–Q3 ns | M op/s | Core cycles/op | TSC/op | vs standard |"
    yield "|---|---:|---|---:|---:|---:|---:|---:|---:|"
    for k,n in dict.fromkeys((k,n) for k,n,v in groups):
        for v in ('standard','delayed','batch','r4','r8','chain','kara','rank7','scalar'):
            if (k,n,v) not in metrics:
                continue
            a = metrics[k,n,v]
            yield (f"| {k} | {n} | {v} | {float(a['ns']):.4f} | {float(a['q1']):.4f}–{float(a['q3']):.4f} | "
                   f"{float(a['Mops']):.3f} | {float(a['cycles']):.3f} | {float(a['tsc']):.3f} | {float(a['speed']):.4f}× |")


def counters():
    yield "| Workload | N | Variant | Instructions/op | p0 | p1 | p5 | p2+3 | L1D replacements/op | L2 fills/op |"
    yield "|---|---:|---|---:|---:|---:|---:|---:|---:|---:|"
    for (k,n,v),m in sorted(metrics.items()):
        if k not in ("BB4","KB4","G4","M4","Kyber","Dilithium","BB-NTT","M2-NTT","BB-full","BB-dot"):
            continue
        if n in (4096,65536) or (n>8192 and k=="BB4" and v!="delayed") or (n<8192 and k=="BB4" and v!="delayed") or v=='scalar':
            continue
        nums = [m[x] for x in ['ins','p0_per_cycle','p1_per_cycle','p5_per_cycle','p23_per_cycle','L1replace_per_op','L2fill_per_op']]
        yield f"| {k} | {n} | {v} | "+" | ".join(f"{float(x):.4f}" for x in nums)+" |"


Path("timings.md").write_text("\n".join(table())+"\n")
Path("counters.md").write_text("\n".join(counters())+"\n")
