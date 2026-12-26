#!/usr/bin/env python3
import json,re
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urljoin
P=Path(__file__).resolve().parent
class Parser(HTMLParser):
 def __init__(self):
  super().__init__(); self.innav=False; self.details=False; self.capture=None; self.category=''; self.entry=None; self.entries=[]
 def handle_starttag(self,tag,attrs):
  a=dict(attrs); classes=a.get('class','').split()
  if tag=='nav' and 'directory-list' in classes: self.innav=True
  if not self.innav: return
  if tag=='details' and 'subfield' in classes: self.details=True
  if tag=='span' and 'subfield-name' in classes: self.capture='category'; self.category=''
  if tag=='li' and self.details: self.entry={'category':self.category,'tags':[x[5:] for x in a if x.startswith('data-') and x!='data-last']}
  if self.entry is not None and tag=='a' and a.get('href','').startswith('/mathematics/'):
   self.entry.update(url=urljoin('https://jacobbudnitz.com',a['href']),description=a.get('title',''))
  if self.entry is not None and tag=='span' and 'entry-title' in classes: self.capture='title'; self.entry['title']=''
 def handle_data(self,s):
  if self.capture=='category': self.category+=s
  if self.capture=='title' and self.entry is not None: self.entry['title']+=s
 def handle_endtag(self,tag):
  if tag=='span' and self.capture: self.capture=None
  if tag=='li' and self.entry is not None:
   if 'url' in self.entry and 'title' in self.entry: self.entries.append(self.entry)
   self.entry=None
  if tag=='details': self.details=False
  if tag=='nav' and self.innav: self.innav=False
p=Parser(); p.feed((P/'budnitz.html').read_text()); seen={}
for e in p.entries:
 key=e['url'].rstrip('/')
 if key in seen:
  seen[key]['categories']=sorted(set(seen[key]['categories']+[e['category']]))
  seen[key]['tags']=sorted(set(seen[key]['tags']+e['tags']))
 else:
  e['categories']=[e.pop('category')];seen[key]=e
entries=list(seen.values()); print('directory entries',len(entries),'occurrences',len(p.entries),'categories',len({e['categories'][0] for e in entries}))
(P/'budnitz_catalog.json').write_text(json.dumps(entries,indent=2,ensure_ascii=False)+'\n')
