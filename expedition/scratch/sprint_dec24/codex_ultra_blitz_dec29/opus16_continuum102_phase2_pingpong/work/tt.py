import sys,time,faulthandler; sys.path.insert(0,sys.argv[1]); import verify_phase2_polar as V, interior_solver as s
faulthandler.dump_traceback_later(25,exit=True)
go=s.Run.go
def g(self,*a,**k):
    t=time.time(); st=self.steps; r=go(self,*a,**k); print(a[:3],'n',self.I.n if hasattr(self.I,'n') else '', 'steps',self.steps-st,'%.2fs'%(time.time()-t),r,flush=True); return r
s.Run.go=g
print(V.solver_checks(s))
