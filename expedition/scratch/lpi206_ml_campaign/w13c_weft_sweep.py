#!/usr/bin/env python3
"""Preserve the previous trace and collect read-only, paginated GitHub snapshots."""
import concurrent.futures, json, os, pathlib, subprocess, sys, datetime
root = pathlib.Path(__file__).resolve().parent
out = root / 'w13c_weft' / 'w13c2'
out.mkdir(parents=True, exist_ok=True)
def run(name, args):
    p = subprocess.run(args, text=True, capture_output=True, timeout=160)
    (out / (name + '.stderr')).write_text(p.stderr)
    if p.returncode:
        raise RuntimeError(f'{name}: exit {p.returncode}: {p.stderr}')
    (out / (name + '.json')).write_text(p.stdout)
    return json.loads(p.stdout)
trace = root / 'w13c_weft_lxe_savant.log'
with (out / 'trace_extracted.jsonl').open('w') as f:
    for line in trace.open():
        try: obj = json.loads(line)
        except json.JSONDecodeError: f.write(json.dumps({'unparsed':line})+'\n'); continue
        part = obj.get('part', {})
        if obj.get('type') in ('tool_use','text'):
            f.write(json.dumps({'type':obj.get('type'),'timestamp':obj.get('timestamp'),'tool':part.get('tool'),'text':part.get('text'),'state':part.get('state')},ensure_ascii=False)+'\n')
jobs = {
 'open': ['gh','api','--paginate','--slurp','repos/Moissanite-Labs/weft/pulls?state=open&per_page=100'],
 'branches':['gh','api','--paginate','--slurp','repos/Moissanite-Labs/weft/branches?per_page=100'],
 'merged':['gh','pr','list','--repo','Moissanite-Labs/weft','--state','merged','--limit','200','--json','number,title,headRefName,mergedAt,url,mergeCommit'],
 'tree':['gh','api','repos/Moissanite-Labs/weft/git/trees/main?recursive=1'],
 'repo':['gh','api','repos/Moissanite-Labs/weft'],
}
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
    fs={ex.submit(run,k,v):k for k,v in jobs.items()}
    results={fs[f]:f.result() for f in concurrent.futures.as_completed(fs)}
for k in ('open','branches'):
    results[k]=[item for page in results[k] for item in page]
    (out/(k+'_flat.json')).write_text(json.dumps(results[k],indent=2))
old=root/'w13c_weft'/'pr_meta'
missing=[p['number'] for p in results['open']+results['merged'] if not (old/(str(p['number'])+'.json')).exists()]
def fetch(n):
    return run('pr_'+str(n),['gh','pr','view',str(n),'--repo','Moissanite-Labs/weft','--json','number,title,body,files,headRefOid,headRefName,state,mergedAt,url,isDraft,additions,deletions'])
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
    for n, f in zip(missing, ex.map(fetch, missing)): pass
summary={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'open':len(results['open']),'merged_returned':len(results['merged']),'merged_limit':200,'branches':len(results['branches']),'tree_truncated':results['tree'].get('truncated'),'missing_metadata_fetched':missing,'trace_bytes':trace.stat().st_size}
(out/'summary.json').write_text(json.dumps(summary,indent=2))
print(json.dumps(summary,indent=2))
