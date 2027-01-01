"""LaTeX rows of Table A1 from the exported data vector, rows.json and the version without a number (results/onezero.txt)"""
import csv, json, math
Z={l.split()[0]:l.split()[2] for l in open('results/onezero.txt') if l.split() and l.split()[-1]=='%' and len(l.split())==5}      # column "zero"
from printed import num
V={r['quantity']:r for r in csv.DictReader(open('data_vector.csv'))}; R={r['key']:r['c'] for r in json.load(open('rows.json'))['rows']}
g=lambda q:(float(V[q]['total error']),float(V[q]['pull'])); al=lambda q:'%.2f'%float(V[q]['computed'])
def row(n,q,a,b,e,z): return '%s & %s & %s & %s & %s & $%s$'%(n,a,b,Z[z]+(r'$^\circ$' if z=='gamma' else ''),e,('%+.1f'%g(q)[1]).replace('-0.0','0.0').replace('+0.0','0.0'))
pc=lambda q:'%.1f\\,\\%%'%(100*g(q)[0])
L=[row(r'$1/\alpha_Y$, 173.1\,GeV','1/alpha_Y','97.75',al('1/alpha_Y'),'0.25','aY'),row(r'$1/\alpha_2$','1/alpha_2','29.96',al('1/alpha_2'),'0.25','a2'),row(r'$1/\alpha_3$','1/alpha_3','9.29',al('1/alpha_3'),'0.26','a3'),row(r'$m_H$ (GeV)','m_H','125.20(11)',num('mH'),'2.5','mH')]
for k,n,m in(('t',r'$m_t$ (GeV)','172.6(4)'),('c',r'$m_c(m_c)$ (GeV)','1.273(3)'),('u',r'$m_u$(2\,GeV) (MeV)','2.16(4)'),('b',r'$m_b(m_b)$ (GeV)','4.186(4)'),('s',r'$m_s$(2\,GeV) (MeV)','92.9(4)'),('d',r'$m_d$(2\,GeV) (MeV)','4.70(4)'),('tau',r'$m_\tau$ (MeV)','1776.9(1)'),('mu',r'$m_\mu$ (MeV)','105.66')): L.append(row(n,'ln m_'+k,m,num('m_'+k),pc('ln m_'+k),'m_'+k))
w=[R['m1'],R['m2'],R['m3']]
N=[row(r'$m_e$ (MeV)','ln m_e','0.5110',num('m_e'),pc('ln m_e'),'m_e'),row(r'$|V_{us}|$','Vus','0.2252(7)',num('Vus'),'0.0007','Vus'),row(r'$|V_{cb}|$','Vcb','0.0419(8)',num('Vcb'),'0.0008','Vcb'),row(r'$|V_{ub}|$','Vub','0.00376(9)',num('Vub'),'0.00009','Vub'),row(r'$\gamma$','gamma',r'66.1(1.4)$^\circ$',num('gamma')+r'$^\circ$',r'1.4$^\circ$','gamma'),
 row(r'$\sin^2\theta_{12}$','s12','0.3038(55)',num('s12'),'0.0055','s12'),row(r'$\sin^2\theta_{13}$','s13','0.0224(6)',num('s13'),'0.0006','s13'),row(r'$\sin^2\theta_{23}$','s23','0.480(25)',num('s23'),'text','s23'),row(r'$\Delta m^2_{21}$ ($10^{-5}$\,eV$^2$)','ln dm21','7.45(7)','%.2f'%((w[1]**2-w[0]**2)*.1),pc('ln dm21'),'dm21'),row(r'$\Delta m^2_{31}$ ($10^{-3}$\,eV$^2$)','ln dm31','2.506(14)','%.3f'%((w[2]**2-w[0]**2)*1e-3),pc('ln dm31'),'dm31'),row(r'$\rho_\Lambda^{1/4}$ (meV)','ln rho^(1/4)','2.24(2)','%.2f'%R['rho'],pc('ln rho^(1/4)'),'rho'),' & & & & & ']
open('table_a1.tex','w').write('\n'.join(a+' & '+b+r'\\' for a,b in zip(L,N))+'\n'); print(open('table_a1.tex').read())
