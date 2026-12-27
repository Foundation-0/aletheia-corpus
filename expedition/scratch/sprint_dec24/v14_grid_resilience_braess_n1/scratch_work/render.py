import re,json,os,sys,importlib.util
sys.dont_write_bytecode=True
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','deliverable')
loc={}
for f in sorted(os.listdir(D+'/lean/GridResilience')):
    if not f.endswith('.lean'): continue
    for i,l in enumerate(open(D+'/lean/GridResilience/'+f),1):
        m=re.match(r'theorem ([\w\.\']+)',l)
        if m: loc.setdefault(m[1],[]).append((f,i))
n=sum(len(v) for v in loc.values())
spec=importlib.util.spec_from_file_location("vg",D+"/verify_grid_resilience.py"); vg=importlib.util.module_from_spec(spec); spec.loader.exec_module(vg)
r=json.load(open(D+'/receipt.json')); d=r['derived']
nl=vg.CASCADE; C=nl[3]; print('load',max(abs(a)/b for a,b in zip(vg.flow_of(nl[1][1],nl[2],nl[5]),C))); lines=nl[1][1]; out=[nl[6]]; cs=[]
for x,t in nl[7]:
    live=vg.without(nl[2],set(out)); fl=vg.flow_of(lines,live,x); e=t[0]
    print(t,lines[e],fl[e],C[e]); cs.append((str(abs(fl[e])),str(C[e]))); out+=t
V={'TOTAL':n,'GEN':len(vg.GENUINE),'TAM':len(vg.TAMPERED),'MAL':len(vg.MALFORMED)+len(vg.MALFORMED_JSON),'CHECKS':format(r['exact_checks'],','),
'BOTH':len(vg.GENUINE)+len(vg.TAMPERED),'MUT':format(d['one number changed']['certificates with one number changed'],','),'KEPT':d['one number changed']['still accepted, and confirmed independently'],
'OUT':d['flows']['line outages matched to a direct solution'],'BRI':d['flows']['bridges matched to a graph search'],
'TIGHT':d['outage security']['limits lowered by 0.1 percent, all rejected'],'CUTS':d['synchronization']['cuts checked on random locked states'],
'NEG':d['synchronization']['negative lines classified'],'STEPS':format(d['inertia']['governor states on or under the energy bound'],',')}
for i,(a,b) in enumerate(cs,1): V['C%d'%i]='`%s`'%a; V['L%d'%i]='`%s`'%b
def thm(m):
    v=loc[m[1]]
    if len(v)!=1: raise SystemExit('ambiguous '+m[1])
    return '`%s` (`%s:%d`)'%(m[1],*v[0])
for a,b in (('README.md','README.md'),('FINDINGS.md','FINDINGS.md'),('REPORT.md','GRID_RESILIENCE_BRAESS_N1_REPORT.md')):
    s=open(os.path.dirname(os.path.abspath(__file__))+'/prose/'+a).read()
    s=re.sub(r'\[\[([\w\.\']+)\]\]',thm,s)
    s=re.sub(r'\{([A-Z]+\d?)\}',lambda m:str(V[m[1]]),s)
    open(D+'/'+b,'w').write(s)
    print(b,len(s.splitlines()))
print(V)
