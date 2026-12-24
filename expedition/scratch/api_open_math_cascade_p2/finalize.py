"""Offline cross-check of manifests, usage, oracle eligibility and final receipt."""
import hashlib,json,re,sys
from pathlib import Path
from decimal import Decimal
from collections import Counter

root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
import open_math_cascade_p2 as harness

def ok(v):
    if not v:raise ValueError('Artifact integrity check failed')

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def read(p):
    return json.loads(p.read_text())

def guard_files():
    for p in [*root.rglob('*'),root.parent/'api_open_math_pilot2_receipt.txt']:
        if p.is_file():
            ok(p.suffix!='.pyc' and not p.is_symlink())
            harness.base.guard(p.read_text())
    print('Key-fragment scan PASS')

def run():
    st=read(root/'STATE.json')
    journal={}
    posts=set()
    for row in harness.base.read_jsonl(root/'SPEND_LEDGER.jsonl'):
        key=row['stage']
        if row['event']=='intent':
            ok(key not in posts)
            posts.add(key)
        journal.setdefault(key,{}).update(row['data'])
        committed=sum(Decimal(x.get('usd',x.get('reserve','0'))) for x in journal.values())
        ok(0<=committed<=10)
    ok(journal==st and posts=={'stage1','fill','stage3'})
    doc=read(root/'STAGE2_ORACLE_VERDICTS.json')
    cert=read(root/'PILOT2_SURVIVORS_CERT.json')
    ok(doc['selected']==cert['selected'])
    fees={}
    batch_ids=[]
    selected={r['id']:r for r in doc['verdicts'] if r['id'] in doc['selected']}
    parsed=[]
    for stage in ['stage1','fill','stage3']:
        s=st[stage]
        data=root/(stage+'_results.jsonl')
        manifest=root/(stage+'_requests.json')
        ok(sha(data)==s['results_sha256'] and sha(manifest)==s['sha256'])
        batch_ids.append(s['batch_id'])
        costs=Decimal(0)
        requests={x['custom_id']:x['params'] for x in read(manifest)}
        ok(not re.search(r'(?i)\b(?:ml|rl|neural|inference|quantization|machine learning|reinforcement learning)\b',manifest.read_text()))
        if stage=='stage3':
            ok(set(requests)=={'S3-'+k for k in selected})
            for cid,r in requests.items():
                obj=selected[cid[3:]]
                ok(obj['verdict'] in ('PASS_EXACT','PARTIAL') and json.dumps(obj) in r['messages'][0]['content'])
        for row in harness.base.read_jsonl(data):
            cid=row['custom_id']
            p=requests.pop(cid)
            result=row['result']
            if result['type']!='succeeded':
                if stage=='stage3':parsed.append({'id':cid,'status':result['type']})
                continue
            msg=result['message']
            ok(msg['model']==p['model'])
            use=msg['usage']
            # Independent integer tariffs in cents per million tokens, before discount.
            rates={'claude-haiku-5-5':(10,50,1),'claude-sonnet-5-5':(200,1000,10),'claude-opus-5-5':(400,2000,20)}
            a,b,c=rates[p['model']]
            costs+=Decimal(a*(4*use['input_tokens']+5*(use.get('cache_creation_input_tokens') or 0))+
                4*b*use['output_tokens']+4*c*(use.get('cache_read_input_tokens') or 0))/800000000
            if stage=='stage3':
                obj,_=harness.base.parse_message_json(msg)
                parsed.append(dict(id=cid,status=msg.get('stop_reason'),output=obj))
        ok(not requests and costs==Decimal(s['usd']))
        fees[stage]=costs
    parsed.sort(key=lambda x:x['id'])
    total=sum(fees.values())
    ok(len(set(batch_ids))==3 and total<=10)
    harness.save(root/'STAGE3_OPUS_SYNTHESIS.json',dict(batch_id=batch_ids[-1],requests=parsed,scope='Untrusted proof drafts'))
    n=sum(bool(r.get('output')) for r in parsed)
    print('Costs',fees,'total',total,'Opus parsed',n)
    for r in parsed:
        obj=r.get('output') or {}
        print(r['id'],r['status'],str(obj.get('statement',''))[:160],str(obj.get('gaps',''))[:140])
    if '--receipt' in sys.argv:
        guide=sha(root/'PILOT2_SURVIVORS_CERT.json')
        logs=[(root/('verify_'+m+'.log')).read_text() for m in ['normal','optimized','warnings']]
        ok(len(set(logs))==1 and guide in logs[0] and logs[0].startswith('PASS'))
        for filename in ('audit_final.log','audit_safety.log'):
            log=(root/filename).read_text()
            ok(all(x in log for x in ['status=PASS','pycache_count: 0','leak_count: 0','bare_assert_count: 0']))
        rows=[
          'PILOT2=COMPLETE  CAP_USD=10.00  OUTSTANDING_USD=0',
          f"STAGE1_USD={fees['stage1']+fees['fill']} (initial {fees['stage1']}, fill {fees['fill']})  STAGE2_USD=0",
          f"STAGE3_USD={fees['stage3']}  TOTAL_USD={total}  BASIS=Pilot1 rates x returned usage, Batch 50%",
          'STAGE1_BATCH='+batch_ids[0], 'STAGE1_FILL_BATCH='+batch_ids[1], 'STAGE3_BATCH='+batch_ids[2],
          'STAGE1=72 initial, 6 token limits + 1 empty array replaced, 79 attempts, 72 final objects',
          'STAGE2='+' '.join(f'{k}={v}' for k,v in doc['counts'].items())+' (objects, including repeats)',
          f'STAGE3={len(selected)} selected, {n} parsed Opus drafts, prose untrusted',
          'P1 N1 local | Distinct integer pentagons certify >=3 minima at alpha 1 and 2. Four sites <10 OPEN.',
          'P2 N1 local | 555<=D*(9)<=562 just below 1/2, excluding 578. Exact D and fixed-link constant OPEN.',
          'P3 N1 finite | n=7 connected transpositions + singular maximum 26, 9003533 cases. General n OPEN.',
          'P4 N1 | 28/9 majorant, recursive asymptotic <=3+o(1). Uniform sharp constant OPEN.',
          'P5 N1 | wall for 3,5,11 and exceptions s=4..6 at 7 under height condition. Local m=1 lifts (7,557),(6,1031).',
          'P6 N1 | pyramid 2Ht^2+3t=1 at isotropy. Equal disphenoid physical alphaCrit=max(H,2/H-1), H=h^2.',
          'VERIFY_3X_I=PASS  CERT_SHA256='+guide,
          'AUDIT_CHECK=PASS  SAFETY_SCAN=PASS  PYCACHE=0  KEY_LEAKS=0  BARE_ASSERTS=0',
          'LAW4=N0 baseline, N1 relative to supplied work, OPEN unresolved, no N2 or priority claim',
          'SOP27_LPI95=api_open_math_cascade_p2/SOP27_WHY_PEEL_API_OPEN_MATH_PILOT2.md']
        ok(len(rows)<=25)
        guard_files()
        harness.write(root.parent/'api_open_math_pilot2_receipt.txt','\n'.join(rows)+'\n')
    guard_files()

if __name__=='__main__':run()
