from five import prod,first
g=[q for q in range(2,104) if all(q%p for p in range(2,q))]
with open('cases','w') as o:
 def w(s=''):print(s,file=o)
 w('/- Certificates are in increasing order of (e,d,c,b,a). Each entry is (index,p,q). -/')
 w('private def data : ℕ → List (ℕ × ℕ × ℕ)')
 cnt=0
 for e in g:
  dat=[]
  for d in g:
   if d>=e or d>37: break
   for c in g:
    if c>=d:break
    for b in g:
     if b>=c:break
     for a in g:
      if a>=b:break
      fs=(a,b,c,d,e)
      n=prod(fs)
      if (e>37 and n>21630) or n in (48174,21630):continue
      k,(p,q)=first(fs,n)
      if n>=2**24:raise ValueError(n)
      dat.append(f'({k},{p},{q})')
  if not dat:continue
  cnt+=len(dat)
  w(f'  | {e} => [')
  for j in range(0,len(dat),5):w('      '+', '.join(dat[j:j+5])+(',' if j+5<len(dat) else ']'))
 print('negative certificates',cnt)
 w('  | _ => []')
 w()
 for e in g:
  w(f'private theorem row{e} : verify {e} (rows {e}) (data {e}) = true := by decide +kernel')
 w('''
private theorem verified (h : e ∈ small ++ large) : verify e (rows e) (data e) = true := by
  simp only [small, large, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ('''+' | '.join(['rfl']*12)+') | ('+' | '.join(['rfl']*15)+')')
 for e in g:w(f'  · exact row{e}')
 w()
with open('good','w') as o:
 for n,c,d,e in [(21630,5,7,103),(48174,7,31,37)]:
  size=2048
  stops=list(range(2,n//2+1,size))
  for start in stops:
   ln=min(n//2+1-start,size)
   w(f'private theorem block{n}_{start} :\n    segment {n} {c} {d} {e} {start} {ln} = true := by decide +kernel')
  w(f'''
theorem equality_{n} : f {n} = {n} / {e} := by
  apply positive (c := {c}) (d := {d}) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  intro k hk hkn''')
  for start in stops:
   if start!=stops[-1]:
    w(f'  by_cases h{start} : k < {start+size}')
    w(f'  · exact from_segment block{n}_{start} (by omega) (by omega)')
   else:w(f'  exact from_segment block{n}_{start} (by omega) (by omega)')
  w()
