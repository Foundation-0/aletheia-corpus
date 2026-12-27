"""Bundle the per-window totals and bracketed NVML samples needed to recompute the tables."""
import bisect,csv,gzip,io,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyse import PRIMARY,DECODE,CONTROLS,read,write,require,digest

def export(folder,r):
    out=folder/'nvml_decode.csv.gz'
    with gzip.GzipFile(filename=str(out),mode='wb',mtime=0) as gz,io.TextIOWrapper(gz,encoding='utf8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['series','model','repeat','monotonic_s','board_w','temp_c','active_mask','supported_mask','used_mib'])
        for series in ['decode','interleaved','smoke']:
            for model in (DECODE if series!='smoke' else [r['decision']['winner']]):
                job={'decode':f'decode-{model}','interleaved':'interleave-all','smoke':'smoke-sealed'}[series]
                require(digest(job+'.nvml.json')==r['workers'][job]['telemetry_sha256'],'trace')
                trace=read(job+'.nvml.json')['samples']
                t=[row[0] for row in trace]
                repeats=[r['staged_check']['decode']] if series=='smoke' else r[series][model]['repeats']
                for i,rep in enumerate(repeats,1):
                    lo=bisect.bisect_left(t,rep['start'])
                    hi=bisect.bisect_right(t,rep['end'])
                    require(0<lo<hi<len(trace) and hi-lo==rep['sample_count'],'sampling')
                    for row in trace[lo-1:hi+1]:
                        w.writerow([series,model,i,*row])
    windows=dict(columns=['targets','sum_nll','sum_kl','top1_matches'],
                 state_sums='Four squared state norms, four squared reference norms, four squared error norms, three squared increment norms. Each batch contains up to four windows.',
                 models={k:read('eval-'+k+'.json')['batches'] for k in PRIMARY},
                 controls_first_16384={k:read('eval-'+k+'.json')['batches'] for k in CONTROLS+('loop',)})
    write(folder/'eval_windows.json',windows)
    r['included_data']={k:digest(folder/k) for k in ['nvml_decode.csv.gz','eval_windows.json']}
