import json,statistics as st,sys
d=json.load(open('../STAGE1_VERDICT.json'))['hodge_attn_all_gpu']
for name,r in d['regimes'].items():
 print(name,r['verdict'])
 print(r['paired'])
 for a,rs in r['per_arm_runs'].items():
  print(a,rs[0]['attn_macs_per_step'], 's',round(st.mean(x['train_seconds'] for x in rs),3))
  for key in ['mse']+(['dir_acc'] if name=='B' else []):
   def vals(t):return [(x['eval_by_depth'][t] if t else x['ood_T48'])[key] for x in rs]
   print(key, ['%.7g'%st.mean(vals(t)) for t in ('T6','T12','T24','T48',None)],['%.5g'%v for v in vals('T48')],['%.5g'%v for v in vals(None)])
  print('res,gate,w',*[round(st.mean(x['eval_by_depth']['T48'][k] for x in rs),7) for k in ['rel_step_residual','mean_gate','mean_w_curl']])
print(d.get('telemetry'))
