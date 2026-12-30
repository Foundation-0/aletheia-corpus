"""Integrate timestamped board power inside the guard interval."""
import csv,datetime,json,math
from pathlib import Path
base=Path(__file__).resolve().parent
start,end=[float((base/f"guard.{key}").read_text()) for key in ("start","end")]
with (base/"nvml_trace.csv").open() as src:
    trace=[(datetime.datetime.strptime(t,"%Y/%m/%d %H:%M:%S.%f").timestamp(),float(w),int(m),int(u),int(c))
           for t,w,m,u,c in csv.reader(src)]
if len(trace)<2 or any(not math.isfinite(v) for row in trace for v in row):
    raise ValueError("missing NVML data")
gaps=[b[0]-a[0] for a,b in zip(trace,trace[1:])]
if min(gaps)<=0 or abs(start-trace[0][0])>2 or abs(end-trace[-1][0])>2:
    raise ValueError("timestamps")
points=[(start,trace[0][1])]+[(t,w) for t,w,*_ in trace if start<t<end]+[(end,trace[-1][1])]
energy=math.fsum((t2-t1)*(w1+w2)/2 for (t1,w1),(t2,w2) in zip(points,points[1:]))
stats=dict(samples=len(trace),wall_s=end-start,nvml_avg_power_w=energy/(end-start),nvml_peak_power_w=max(r[1] for r in trace),
           nvml_energy_j=energy,energy_wh_run=energy/3600,nvml_peak_mem_mib=max(r[2] for r in trace),
           peak_util_pct=max(r[3] for r in trace),peak_c=max(r[4] for r in trace),max_gap_s=max(gaps),
           start_offset_s=trace[0][0]-start,end_offset_s=end-trace[-1][0],
           method="Trapezoidal board power over guard interval, nearest value at endpoints")
print(json.dumps(stats,indent=2))
