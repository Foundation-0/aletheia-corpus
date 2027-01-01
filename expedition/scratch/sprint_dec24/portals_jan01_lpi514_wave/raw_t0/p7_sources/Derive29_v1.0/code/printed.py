"""The computed numbers as they are printed in figures and tables, straight from rows.json (final.py)."""
import json
_R={r['key']:r for r in json.load(open('rows.json'))['rows']}
_F=dict(alpha=('%.1f',1),s2=('%.4f',1),als=('%.3f',1),mH=('%.1f',1),v=('%.1f',1),m_t=('%.1f',1),m_c=('%.3f',1),m_u=('%.2f',1e3),m_b=('%.3f',1),m_s=('%.1f',1e3),m_d=('%.2f',1e3),m_tau=('%.0f',1e3),m_mu=('%.1f',1e3),m_e=('%.4f',1e3),Vus=('%.4f',1),Vcb=('%.4f',1),Vub=('%.5f',1),gamma=('%.1f',1),m1=('%.2f',1),m2=('%.1f',1),m3=('%.1f',1),s12=('%.3f',1),s13=('%.4f',1),s23=('%.3f',1),rho=('%.2f',1))
def num(k): f,s=_F[k]; return f%(_R[k]['c']*s)
if __name__=='__main__': print({k:num(k) for k in _F})
