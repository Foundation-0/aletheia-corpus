import sys,time; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
import types
src=open('verify_cluster4_union_closed.py').read(); m=types.ModuleType('v'); m.__file__='verify_cluster4_union_closed.py'; exec(compile(src,'v','exec'),m.__dict__)
name=sys.argv[1]; r=next(r for r in m.TABLE if r[0]==name); L=m.sets(name); n=m.ground(L).bit_length()
ts=[]
for _ in range(5): t=time.perf_counter(); x=m.E.solve_lp(L,n); ts.append(time.perf_counter()-t)
t=time.perf_counter(); k=m.naive(L,n,r[1],r[2]); e=time.perf_counter()-t
print(name,x['v'],'pricing median %.5fs'%sorted(ts)[2],'naive enumeration only %.3fs'%e,'count',k[0],'tight',len(k[2]),'ratio %.0f'%(e/sorted(ts)[2]))
