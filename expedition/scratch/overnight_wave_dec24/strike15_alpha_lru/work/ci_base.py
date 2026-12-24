import json, subprocess, time, pathlib
wanted={'verify','papers','dco','telemetry-browser'}
sha=pathlib.Path('sha').read_text().strip()
for i in range(60):
 cmd=['gh','pr','view','NUMBER','--repo','Moissanite-Labs/weft','--json','state,mergeable,headRefOid,url,statusCheckRollup']
 r=subprocess.run(cmd,capture_output=True)
 if r.returncode:
  print('status unavailable',r.stderr.decode()[:140],flush=True)
 else:
  pr=json.loads(r.stdout)
  if pr['headRefOid']!=sha or pr['state']!='OPEN':raise RuntimeError('PR changed')
  checks={j['name']:j['conclusion'] or j['status'] for j in pr['statusCheckRollup'] if j.get('name') in wanted}
  print(pr['state'],pr['mergeable'],checks,flush=True)
  pathlib.Path('ci.json').write_text(json.dumps(pr,indent=2))
  if set(checks)==wanted and set(checks.values())=={'SUCCESS'} and pr['mergeable']=='MERGEABLE':break
  if set(checks.values()) & {'FAILURE','CANCELLED','TIMED_OUT'}:raise RuntimeError('CI failed')
 time.sleep(12)
else: raise RuntimeError('CI pending')
