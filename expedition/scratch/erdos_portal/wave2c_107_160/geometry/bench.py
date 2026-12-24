import runpy
from time import perf_counter_ns
grid=runpy.run_path("oracle.py")["grid"]
for n,h,a,k in [(6,0,10,6),(6,0,11,6),(5,0,8,6),(5,0,9,6),(5,0,9,7),(5,0,10,7),(6,0,11,7),(6,0,12,7),(7,1,12,7),(7,1,13,7),(7,0,14,7),(7,0,13,7)]:
  start=perf_counter_ns()
  ans=grid(n,h,a,k)
  print(n,h,a,k,ans,(perf_counter_ns()-start)//1000000,"ms",flush=True)
