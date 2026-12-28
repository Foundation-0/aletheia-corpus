from crawl import *
s=Path("main.html").read_text()
shared=Path("shared.html").read_text()
class Reader(HTMLParser):
 def __init__(self): super().__init__(); self.rows=[];self.inlist=False;self.subfield=''
 def handle_starttag(self,tag,attrs):
  attrs=dict(attrs)
  if tag=='details':self.subfield=attrs.get('id','').replace('subfield-','')
  if tag=='li':self.inlist=True;self.attrs=attrs
  if tag=='a' and self.inlist:
   self.rows.append((self.subfield,attrs['href'],attrs.get('title',''),list(self.attrs)))
   self.inlist=False
 def handle_endtag(self,tag):
  if tag=='li':self.inlist=False
m=Reader();m.feed(s)
class Sections(HTMLParser):
 def __init__(self): super().__init__(); self.rows={}
 def handle_starttag(self,tag,attrs):
  attrs=dict(attrs)
  if tag=='section' and attrs.get('class')=='proof':
   self.rows[attrs['id']]={k.replace('data-',''):v for k,v in attrs.items() if k.startswith('data-')}
n=Sections();n.feed(shared); sect=n.rows
if __name__=='__main__':
 print(len(m.rows),len({x[1] for x in m.rows}),len(sect))
 print([x for x in m.rows if x[1].strip('/').split('/')[-1] not in sect])
 print([x for x in sect if x not in {y[1].strip('/').split('/')[-1] for y in m.rows}])
 print(collections.Counter(x[0] for x in m.rows));print(collections.Counter(x.get('lean-status') for x in sect.values()).most_common(22))
 print(collections.Counter(urlparse(u).netloc for u in seed()).most_common(10))
 with open('rows.txt','w') as f:
  for i,(sf,u,desc,_) in enumerate(m.rows,1):print(i,u.split('/')[-1],desc,file=f)
