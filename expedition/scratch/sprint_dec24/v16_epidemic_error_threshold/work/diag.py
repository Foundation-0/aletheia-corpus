import sys, json, types
sys.argv=['x']
src=open('verify_bio_threshold.py').read()
m=types.ModuleType('v'); m.__file__='verify_bio_threshold.py'
exec(compile(src,'v','exec'),m.__dict__)
g=m.genuine()
for n,c in g.items():
    r=m.CK.verdict(json.dumps(c))
    if r!=('accepted',[]): print('GEN',n,r)
b=m.tampered(g)
for i in b:
    r=m.CK.verdict(json.dumps(i['certificate']))
    if r!=('rejected',i['expected']): print('BAD',i['name'],r,'expected',i['expected'])
for i in m.malformed(g):
    r=m.CK.verdict(i['text'])
    if r!=('refused',i['expected']): print('MAL',i['name'],r,'expected',i['expected'])
seen={}
for i in b: seen.setdefault(i['certificate']['kind'],set()).update(i['expected'])
for k in m.CK.KINDS:
    d=m.declared_tags(k)
    if d!=seen[k]: print('TAGS',k,d^seen[k])
