from pathlib import Path
import json,re,hashlib,urllib.request,datetime
import ast
cases=ast.literal_eval(Path("cases.txt").read_text())
research=Path('research')
def digest(name):
 return hashlib.sha256((research/name).read_bytes()).hexdigest()
url="https://beatarxiv.org/"
page=urllib.request.urlopen(url,timeout=25).read()
cards=[]
for block in re.findall(r'<article [^>]+id="paper-difference-triangle-set-.*?</article>',page.decode(),re.S):
 n,k=map(int,re.search('difference-triangle-set-n([0-9]+)-k([0-9]+)',block).groups())
 value=int(re.search(r'Best Verified (\d+)',re.sub(r"\s+", " ",re.sub("<[^>]*>"," ",block))).group(1))
 cards.append([n,k,value])
print(sorted(cards))
if len(cards)<15:raise SystemExit("incomplete index")
prior=json.loads((research/'journal.json').read_text())
pre=(research/'skk.txt').read_text().split('I MPROVED U PPER B OUNDS')[1]
for k in [6,7]:
 v=list(map(int,re.search(r'^ +'+str(k)+r' +(\d+.*)$',pre,re.M).group(1).split()))
 if v[-11:]!=prior[str(k)]:raise ValueError('table disagreement')
dec=[list(map(int,l.split()))[:4] for l in (research/'ten.txt').read_text().splitlines() if re.fullmatch(r'( +\d+){8} *',l)]
if len(dec)!=10:raise ValueError('December parse')
checks=[]
for n,k,m,old in cases:
 j=prior[str(k)][n-5]
 t=next((d for a,b,c,d in dec if (a,b)==(n,k)),None)
 live=next((d for a,b,d in cards if (a,b)==(n,k)),None)
 best=min(x for x in (j,t,live) if x is not None)
 if best!=old or m>=best: raise ValueError((n,k,m,old,best))
 checks.append(dict(n=n,k=k,journal=j,december=t,live=live,comparison=best,attained=m))
data={
 'checked_utc':datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'),
 'metric':'Minimum scope m(n,k), with n rows of k+1 marks. Smaller upper bounds are stronger.',
 'missing':'null means no entry found in that source. It supplies no numerical comparison.',
 'journal':{
   'authors':'M. Shehadeh, W. Kingsford and F. R. Kschischang',
   'title':'New Difference Triangle Sets by a Field-Programmable Gate Array-Based Search Technique',
   'url':'https://doi.org/10.1002/jcd.22009',
   'location':'Section 3, Table 1. Top numbers, excluding the earlier bounds in parentheses.',
   'columns_n':list(range(5,16)), 'rows_k':prior,
   'crosscheck':'https://arxiv.org/pdf/2502.19517v2#page=3',
   'crosscheck_table':'Table I, rows 6 and 7',
   'pdf_sha256':digest('skk.pdf')},
 'december':{'title':'Ten upper bounds for difference triangle sets','url':'https://aixiv.online/pdf/2612.07819',
   'location':'Table 1, page 1, dated 18 December 2026', 'pdf_sha256':digest('ten.pdf'),
   'columns':['n','k','journal','attained'], 'rows':dec},
 'live':{'url':url,'field':'Best Verified on every difference triangle set card', 'columns':['n','k','scope'],
         'rows':sorted(cards),'response_sha256':hashlib.sha256(page).hexdigest()},
 'additional_checks':[
   'https://doi.org/10.5281/zenodo.25166109',
   'https://doi.org/10.5281/zenodo.25544649',
   'https://aixiv.online/pdf/2612.01072',
   'https://aixiv.online/pdf/2612.04427'],
 'comparisons':checks}
Path('deliverable/sources.json').write_text(json.dumps(data,indent=2)+'\n')
