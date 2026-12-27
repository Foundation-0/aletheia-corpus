import json,re,sys
d='[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike21_water_cert_q/deliverable/'
s=open(d+'verify_water_certs.py').read()
for n in re.findall(r'^    "(cert\d_\w+)": "\w+",$',s,re.M):
    h=json.load(open(d+'certs/'+n+'.json'))['sha256']
    s=re.sub(r'(    "%s": ")\w+(",\n)'%n,lambda m:m[1]+h+m[2],s)
open(d+'verify_water_certs.py','w').write(s)
