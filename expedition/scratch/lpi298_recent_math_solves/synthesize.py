#!/usr/bin/env python3
import re, glob, json, os
RAW="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/raw2"
portal=open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md",errors="ignore").read()
pl=portal.lower()
delta=open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_SUMMARY.md",errors="ignore").read().lower()

def in_portal(s):
    s=s.lower().strip()
    return s in pl or s in delta

def norm_title(t):
    t=re.sub(r'<[^>]+>',' ',t)
    t=t.replace('&#39;',"'").replace('&amp;','&').replace('&quot;','"')
    t=re.sub(r'[^a-z0-9 ]+',' ',t.lower())
    return ' '.join(t.split())

# ---- arXiv strong-solve filter ----
strong=re.compile(r'\b(proof|proofs|prove|proves|proved|resolv|resolution|resolve|counterexample|counterexamples|disprov|is false|is true|settle|solution to|short proof|refut|lean proof|complete resolution|sharp bound on|new lower bounds)\b', re.I)
erdos_re=re.compile(r'erdős|erdos', re.I)
seen=set(); arxiv_new=[]; arxiv_all=[]
for f in sorted(glob.glob(RAW+'/list_math.*.html')):
    cat=f.split('list_')[1].split('.')[0]
    h=open(f,errors='ignore').read()
    # split by date headings
    parts=re.split(r'<h3>(.*?)</h3>',h,flags=re.S)
    curdate=''
    for i in range(1,len(parts),2):
        d=' '.join(re.sub('<[^>]+>',' ',parts[i]).split())
        m=re.search(r'(\d{1,2} \w{3} \d{4})',d); curdate=m.group(1) if m else d
        body=parts[i+1]
        for c in re.split(r'<dt[^>]*>',body)[1:]:
            mid=re.search(r'/abs/(\d{4}\.\d{4,5})',c)
            mti=re.search(r"class=['\"]list-title[^'\"]*['\"][^>]*>(.*?)</div>",c,re.S)
            if not mid or not mti: continue
            aid=mid.group(1)
            t=re.sub(r'^Title:\s*','', ' '.join(re.sub(r'<[^>]+>',' ',mti.group(1)).split())).strip()
            t=t.replace('&#39;',"'").replace('&amp;','&')
            if aid in seen: continue
            seen.add(aid)
            nt=norm_title(t)
            rec={"id":aid,"title":t,"date":curdate,"cat":cat,"url":f"https://arxiv.org/abs/{aid}",
                 "in_portal": in_portal(aid) or (len(nt)>25 and nt in pl)}
            arxiv_all.append(rec)
            if (strong.search(t) or erdos_re.search(t)) and not rec["in_portal"]:
                arxiv_new.append(rec)

print("ARXIV parsed unique:",len(arxiv_all),"strong-match unportalled:",len(arxiv_new))
for r in arxiv_new:
    print(f"  {r['id']} | {r['cat']} | {r['date']} | {r['title'][:130]}")

# ---- GitHub raw candidates ----
gh_new=[]; gh_all=[]; active_hits=[]
active=['151','195','243','273','311','361','600','616','628','642','644','686','1056','1082']
for fn in glob.glob(RAW+'/gh_*.json'):
    d=json.load(open(fn))
    for it in d.get('items',[]) if isinstance(d,dict) else []:
        full=it.get('full_name','')
        desc=it.get('description') or ''
        gh_all.append(full)
        flags=[a for a in active if re.search(r'(?:erd[oő]s\D{0,8}'+a+r'\b|\b'+a+r'\b)', desc, re.I)]
        if flags: active_hits.append((full, flags, it.get('pushed_at'), desc[:140]))
        if in_portal(full) or (len(desc)>30 and in_portal(desc[:90])):
            continue
        gh_new.append({"full_name":full,"pushed":it.get('pushed_at'),"stars":it.get('stargazers_count'),
                       "url":it.get('html_url'),"desc":desc,"active_hit":flags})
print("\nGH unique-ish:",len(gh_all),"unportalled:",len(gh_new),"active target desc hits:",len(active_hits))
for x in active_hits: print("  ACTIVE:",x)

# ---- Palomar ----
pal=json.load(open(RAW+'/palomar_2026-12-15.json'))
pal_new=[]
for e in pal['entries']:
    t=e.get('title','')
    ie=e.get('id','')
    if in_portal(ie) or in_portal(norm_title(t)):
        continue
    pal_new.append({"id":ie,"date":e.get('published_at','')[:10],"title":t,"status":e.get('status'),
                    "authors":[a.get('name') for a in e.get('authors',[])]})
print("\nPalomar entries:",len(pal['entries']),"unportalled:",len(pal_new))
for x in pal_new: print("  PAL:",x['id'],x['date'],x['title'][:100],"|",", ".join(str(a) for a in x['authors'][:2]))

json.dump({"arxiv_new":arxiv_new,"gh_new":gh_new,"active_hits":active_hits,"pal_new":pal_new},
          open(RAW+"/dedup_survivors.json","w"),indent=1)
