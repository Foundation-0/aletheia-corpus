from texts import *
docs=json.load(open('srcs.json'))
envs=collections.Counter();missing=[]
def read(k): return Path('tex',k+'.tex').read_text()
def body(k):
 s=read(k).split('\\begin{document}')[-1]
 return re.sub(r'(?<!\\)%[^\n]*','',s).split('\\begin{thebibliography}')[0]
def claim(s):return list(re.finditer(r'\\begin\{(theorem|thm|corollary|cor|maintheorem|proposition|prop|main|result|Theorem|claim)\*?\}(.*?)\\end\{\1\*?\}',s,re.S))
def strip(s):return ' '.join(re.sub(r'\\(?:label|cite|eqref|ref)\{.+?\}','',s).split())
if __name__=='__main__':
 with open('titles.txt','w') as f,open('abstracts.txt','w') as g,open('compact.txt','w') as h:
  for i,(sf,u,desc,_) in enumerate(m.rows,1):
   k=u.strip('/').split('/')[-1]
   if k not in docs:
    print('missing',i,k); print(i,k,'*',desc[:250],file=g);print(i,k,'*',desc[:250],file=h);continue
   s=body(k)
   envs.update(re.findall(r'\\begin\{([^}]+)\}',s))
   if not claim(s):missing.append(k)
   titles=re.findall(r'\\(?:sub)?section\*?\{([^\n]+?)\}\s*(?:\n|\\)',s)
   abs=re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}',s,re.S)
   print(i,k,' | '.join(strip(x) for x in titles if not any(y in x.lower() for y in ('introduction','artificial','verification','acknowled','source','background','formal','proof files','attribution'))),file=f)
   print(i,k,strip(abs[1]) if abs else desc,file=g)
   print(i,k,' '.join(strip(x[2])[:180] for x in claim(s) if 'theorem' in x[1])[:220] or desc[:220],file=h)
 print(envs.most_common(50));print(len(missing),missing[:30]);print(sum(len(claim(body(k))) for k in docs))
