"""Offline accelerator: swaps the two inner loops of the shipped solver for a C transcription."""
import ctypes as C, os, sys
sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/deliverable')
import coupled_oaro_zld_solver as Z
_l=C.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'k.so')); d=C.c_double
class P(C.Structure): _fields_=[(n,d) for n in 'A B K k wf'.split()]
_l.march.argtypes=[C.POINTER(P)]+[d]*7+[C.c_int,C.c_int,C.POINTER(d)]
_l.axial.argtypes=[C.POINTER(P)]+[d]*4+[C.c_int,C.POINTER(d),C.POINTER(d)]
def _p(ph): return P(ph.A,ph.B,ph.K,ph.km,ph.wf)
pym,pya=Z.march,Z.BatchModule.axial
def march(ph,m_hi,m_lo,Lw,Dw,Ds,Ph,Ps,n,kind,rec=None,audit=True):
    y=(d*12)()
    if _l.march(C.byref(_p(ph)),m_hi,m_lo,Lw,Dw,Ds,Ph,Ps,n,int(kind=='ro'),y): raise Z.Infeasible('c')
    return list(y)
def axial(self,mT,Pin,jref):
    y=(d*10)(); w=d()
    if _l.axial(C.byref(_p(self.ph)),mT,Pin,jref,self.y,self.na,C.byref(w),y): raise Z.Infeasible('c')
    return w.value,list(y)
def on(): Z.march=march; Z.BatchModule.axial=axial
def off(): Z.march=pym; Z.BatchModule.axial=pya
