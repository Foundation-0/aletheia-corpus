import sys;sys.path.insert(0,'.')
import yosys_verify_zeroskip as y
for top in y.DI+y.SYNC:
 n,a=y.synth(top,y.read_rtl())
 if top in y.DI:
  y.save(top+'_local',y.local_view(n,a))
  n=y.protect(n,a); t,ok,l=y.readback(n,y.read_rtl()); print(top,ok,l)
  with open('netlists/'+top+'_rx.sv','w') as f:f.write(t)
 y.save(top,n)
