import json, math, csv, statistics as st
from pathlib import Path
root=Path('round2_astra/package')
doc=json.load(open("STAGE1_VERDICT.json"))
means=[]
short=[]
tables=[]
gates=[]
powers=[]
sensitivity=[]
changes=[]
def table(keys, rows):
 return '\n'.join('| '+' | '.join(map(str,row))+' |' for row in [keys,[':---']+['---:']*(len(keys)-1)]+rows)
metrics=['mean_forgetting_pos','mean_forgetting_raw','final_task_gain','final_avg_loss','mean_abs_curvature_cos']
def fmt(v):
 return f'{v:.6f}'
def values(f):
 p,raw,gain,loss,cos=[f(key) for key in metrics]
 return [p,raw,gain,loss,math.exp(loss),cos]
def ewckey(name,r):
 return 'ewc_diag_lora ('+str(r['lambda_ewc'])+')' if name=='ewc_diag_lora' else name
for t in 'AB':
 key=f'soca_{t}_gpu'
 if key not in doc or doc[key]['status']!='complete': continue
 e=doc[key]
 r=e["tracks"][t]
 print(t, e["telemetry"], e['peak_reserved_mib'],r['config']['ewc_validation'],r['config']['selected_lambda'],r['kill_gates'])
 arms=r['runs_by_arm']
 pr=arms['soca_viterbi']
 base=arms['seq_lora']
 ratio=lambda xs:st.mean(x['final_task_gain'] for x in xs)/st.mean(x['final_task_gain'] for x in base)
 rows=[]
 for name,rr in arms.items():
  label=ewckey(name,rr[0])
  v=values(lambda k:r['summary'][name][k]['mean'])
  print(label,*map(fmt,v), 'retention',fmt(ratio(rr)))
  row=[t,label,*map(fmt,v)]
  if name in ('seq_lora','ewc_diag_lora','rand_subspace_lora','soca_uniform','soca_viterbi','soca_tail_max'):
   means.append(row)
   short.append([t,label,*map(fmt,[v[0],v[2],v[3],v[4],v[5]])])
  if rr[0]['lambda_ewc']:
   sensitivity.append([t,str(rr[0]['lambda_ewc']),fmt(st.mean(st.mean(q['validation_losses']) for q in rr)),*map(fmt,[v[0],v[2],v[3]]),'yes' if name=='ewc_diag_lora' else 'no'])
  for x in rr:
   rows.append([label,x['seed'],*map(fmt,values(x.get))])
 tables.append('## Track '+t+'\n\n'+table(['Arm','Seed','Forgetting','Signed','Gain','Loss','PPL','Cosine'],rows))
 for i,(x,y) in enumerate(zip(pr,arms['soca_tail_max'])):
  print(x['seed'], 'ranks', [p['ranks'] for p in x['plans'][1:]], 'matrix',[[round(v,5) for v in row] for row in x['loss_matrix']])
  for j,(p,q) in enumerate(zip(x['plans'][1:],y['plans'][1:]),1):
   changes.append([t,x['seed'],j+1,sum(a!=b for a,b in zip(p['ranks'],q['ranks'])),sum(a==0 for a in p['ranks']),fmt(st.mean(p['kappa'])),fmt(st.mean(p['mean_risk'])),fmt(st.mean(p['max_risk']))])
 a,b,c,d,seq,uniform=r['kill_gates'].values()
 stat=lambda gate: ('PASS' if gate['pass'] else 'FAIL')+' '+(fmt(gate['ratio']) if 'ratio' in gate else str(gate['wins'])+'/'+str(gate['total']))
 gates.append([t,stat(a)+'×',stat(b),stat(c),stat(d),seq['wins'],uniform['wins'],r['verdict']])
 m=e['telemetry']
 powers.append([t,m['samples'],*[fmt(m[k]) for k in ('wall_seconds','nvml_avg_power_w','energy_j','energy_wh_run','sampled_device_peak_mib')],fmt(e['peak_reserved_mib']),e['exit_allocated_bytes']])
 print('task mean increases')
 for name in ['seq_lora','ewc_diag_lora','soca_uniform','soca_viterbi','soca_tail_max']:
  print(name,[round(st.mean(z['loss_matrix'][-1][i]-z['loss_matrix'][i][i] for z in arms[name]),6) for i in range(len(pr[0]['loss_matrix'])-1)])
(root/'SEEDS.md').write_text('# Results by seed\n\nAll values use the definitions in the [README](README.md). The EWC label includes its selected penalty strength. Other EWC rows are the remaining validation candidates.\n\n'+'\n\n'.join(tables)+'\n\n## Rank decisions\n\nChanged counts layers where the secondary plan differs from the primary. Zero counts layers skipped by the primary. The final three columns average the primary input scores across layers before normalisation.\n\n'+table(['Track','Seed','Task','Changed','Zero','Capacity','Mean risk','Max risk'],changes)+'\n')
for title,head,rows in [('means',['Track','Arm','Forgetting','Signed','Gain','Loss','PPL','Cosine'],means),('strengths',['Track','Lambda','Validation loss','Forgetting','Gain','Test loss','Selected'],sensitivity),('gates',['Track','Forgetting','EWC wins','Random wins','Retention','Seq wins','Uniform wins','Overall'],gates),('power',['Track','Samples','Seconds','W','J','Wh','Device MiB','Reserved MiB','Exit bytes'],powers),('short',['Track','Arm','Forget','Gain','Loss','PPL','Cos'],short)]:
 Path('round2_astra/'+title+'.txt').write_text(table(head,rows)+'\n')
