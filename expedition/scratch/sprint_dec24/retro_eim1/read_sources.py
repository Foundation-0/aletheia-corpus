from pathlib import Path
from hashlib import sha256
from collections import Counter
import ast,json,re
p=Path(__file__).resolve().parent.parent
sp=Path('[REDACTED_SECRET:unix_home_path]/Projects/math0-sparse-event-coding-bounds')
bl=p/'math0_eim1_blog_wt'
allfiles=[p/name for name in ('eim1_portal_raw.md EIM1_PORTAL_EXCAVATION.md DAUGHTER_SITE_FORENSICS.md EIM1_PURE_MATH_CODING_SPEC.md LPI335_EIM1_ADVERSARIAL_ASTRA.md EIM1_DUAL_SET_WHYPEEL_AND_CONVERGENCE.md EIM1_OPUS56_DEEP_SYNTHESIS_AND_WHYPEEL.md EIM1_OPUS56_INDEPENDENT_ANALYSIS.md retro_eim1/EIM1_RETRO_GAP_AUDIT.md retro_eim1/retro_checks.py retro_eim1/STAGE1A_RECEIPT.md retro_eim1/EIM1_FORMULAE_INVENTORY.json retro_eim1/transcript_only_formulas.txt retro_eim1/transcript_eim1_records.txt').split()]
for d in [p/'daughter_forensics',p/'eim1_pure_math_opus56',p/'eim1_opus56_analysis',p/'eim1_astra_probe',sp/'sparse_event_coding_bounds',*bl.glob('studies/eim1*')]:
 allfiles.extend(f for f in d.rglob('*') if f.is_file())
allfiles.extend(bl.glob('content/blog/05-eim1*'))
idx=[]
for f in sorted(set(allfiles)):
 data=f.read_bytes()
 s=data.decode()
 r={'file':str(f),'sha256':sha256(data).hexdigest(),'bytes':len(data),'lines':len(s.splitlines())}
 if f.suffix=='.py':r['functions']=[a.name for a in ast.walk(ast.parse(s)) if isinstance(a,ast.FunctionDef)]
 if f.suffix=='.lean':r['decls']=re.findall(r'^(?:theorem|lemma|def) (\S+)',s,re.M)
 if f.suffix=='.jsonl':r['records']=sum(1 for l in s.splitlines() if json.loads(l) is not None)
 if f.suffix=='.json':
  o=json.loads(s);r['keys']=list(o) if isinstance(o,dict) else len(o)
 if f.suffix=='.md':r['sections']=re.findall('^#+ (.{1,140})',s,re.M)
 r['matches']={q:len(a) for q in ['MacWilliams','weight enumerator','0.961','0.963','2log₂φ','43744','43745','41664','43,744','41,664','6912','6,912','hypergeometric','TV=','reset phase','rank 96','rank 95','period 64','R_B','syndrome','26/27','1690','57714','1,690'] if (a:=re.findall(re.escape(q),s,re.I))}
 idx.append(r)
 print(f.name,r.get('records',''),r['matches'])
print(len(idx),sum(i['bytes'] for i in idx))
Path('STAGE1B_INPUTS.json').write_text(json.dumps(idx,ensure_ascii=False,indent=1)+'\n')
