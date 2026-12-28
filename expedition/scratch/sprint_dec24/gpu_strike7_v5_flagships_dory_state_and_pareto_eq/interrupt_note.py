import gzip,csv,json
from pathlib import Path
rows=[list(map(float,r)) for r in list(csv.reader(gzip.open('interrupted.csv.gz','rt')))[1:]]
span=rows[-1][0]-rows[0][0]
j=sum((b[0]-a[0])*(b[1]+a[1])/2 for a,b in zip(rows,rows[1:]))
n=640*64*4+2048
r=dict(success=False,window='First through last recorded sample before driver termination. One training and evaluation pass, no timed inference.',sample_count=len(rows),tokens=n,measured_hz=(len(rows)-1)/span,target_hz=100,nvml_peak_mib=max(r[-1] for r in rows),max_sample_gap_s=max(b[0]-a[0] for a,b in zip(rows,rows[1:])),nvml_avg_power_w=j/span,energy_j_per_tok=j/n,energy_tok_per_j=n/j,energy_wh_run=j/3600,cleanup_bytes=None,start=rows[0][0],end=rows[-1][0],disclaimer=json.load(open('deliverable/results/loops-11.nvml.json'))['disclaimer'])
print(r)
Path('deliverable/results/attempt.nvml.json').write_text(json.dumps(r,indent=2)+'\n')
Path('deliverable/results/attempt.mib').write_text(Path('device.log').read_text().split('post-exit ')[-1].split()[0]+'\n')
