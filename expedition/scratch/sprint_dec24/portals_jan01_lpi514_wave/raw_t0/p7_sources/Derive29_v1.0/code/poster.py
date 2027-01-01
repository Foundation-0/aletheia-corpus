"""Page 1: the Lagrangian, its one free parameter, and the 29 numbers from it.  Writes poster.tex (TikZ) ; numbers come from rows.json (final.py) through printed.py."""
import json, icons
from printed import num
R={r['key']:r for r in json.load(open('rows.json'))['rows']}; R['v']=dict(R['v'],c=174.9,m=174.10,et=.125,ed=0.)        # vclock.py
d=r'\dl'
G=[('forces','Forces',r'One connection $A$ turns all ten lines: one strength, at $M=\frac12g_U'+d+r'^2\bar M_{\rm Pl}$, $g_U^2=4\pi\alpha_U$.',[
 ('alpha',r'light, $1/\alpha$',r'$1/\alpha_U=\frac14('+d+r'^{-2}+1+'+d+r'^2)$ at $M$, run down','137.036','S'),('s2',r'weak angle, $\sin^2\theta_W$','the same strength at $M$','0.23122(6)','S'),('als',r'strong force, $\alpha_s$','the same strength at $M$','0.1180(9)','S')]),
('higgs','Higgs',r'Left and right are mirror images at $v_R$.',[('mH','Higgs mass (GeV)',r'mirror symmetry: self-coupling $\lambda(v_R)=0$','125.20(11)','S'),('theta',r'strong CP phase $\bar\theta$','mirror symmetry',r'$<10^{-10}$','S')]),
('matter','Up quarks',r'Their heavy partners are the 45 turns themselves.',[('m_t','top (GeV)',r'$\frac12v$\ \ (the connection alone: $0.511(15)\,v$)','172.6(4)','R'),('m_c','charm (GeV)',r'$\frac12'+d+r'^{5/2}v$','1.273(3)','R'),('m_u','up (MeV)',d+r'^5v/2\sqrt3','2.16(4)','R')]),
('matter','Down quarks, leptons',r'''Light mass $m$ through a heavy partner:\\[.6ex]$v^2(mm^\dagger)^{-1}=Y^{-2}+N^\dagger N$,\\[.3ex]$N=Y^{-1}M_f\,Y^{-1}$.\\[.6ex]$M_f$ is the answer of three waves to a stretch of the line and, with colour, to a twist.\\[.6ex]Fixed by leptons and neutrinos alone, it gives the quarks: 6 numbers, $\chi^2=2.3$. Only $m_d$ fails.''',[
 ('m_b','bottom (GeV)',r'$\approx\frac{\sqrt3}8'+d+r'^{3/2}v$','4.186(4)','M'),('m_s','strange (MeV)',r'$\approx'+d+r'^{5/2}v/16\sqrt2$','92.9(4)','M'),('m_d','down (MeV)',r'$\approx\frac23'+d+r'^5v$','4.70(4)','M'),
 ('m_tau','tau (MeV)',r'$\approx\sqrt{3/32}\;'+d+r'^{3/2}v$','1776.9(1)','R'),('m_mu','muon (MeV)',r'$\approx('+d+r'/2)^{5/2}v$','105.66','R'),('m_e','electron (MeV)',r'$\approx\frac14'+d+r'^5v$','0.5110','R'),
 ('Vus',r'quark mixing $|V_{us}|$',r'$\tan2\theta_C=\frac49(1+'+d+r')$','0.2252(7)','M'),('Vcb',r'$|V_{cb}|$',r'$\approx4'+d+r'^2(1+20'+d+r'^2)^{1/2}$','0.0419(8)','M'),('Vub',r'$|V_{ub}|$',r'$\approx4'+d+r'^3$','0.00376(9)','M'),('gamma',r'its CP phase $\gamma$',r'$\tan\gamma\approx(1+\frac32'+d+r'+8'+d+r'^2)/6'+d+r'$',r'66.1(1.4)$^\circ$','M')]),
('matter','Neutrinos',r'''Their mass comes through the heavy partners of $u$, $c$ and $t$, with the same matrices.\\[.6ex]These are real, so there is no CP violation here.''',[
 ('m1',r'$m_1$ (meV)','exchange of the up quark\'s partner','not measured','M'),('m2',r'$m_2$ (meV)','exchange of charm\'s partner','8.63(4)','M'),('m3',r'$m_3$ (meV)','exchange of the top\'s partner','50.06(14)','M'),
 ('s12',r'$\sin^2\theta_{12}$',r'$\approx3'+d+r'$','0.304(6)','R'),('s13',r'$\sin^2\theta_{13}$',r'$\approx\frac{16}9'+d+r'^2(1+'+d+r')^2$','0.0224(6)','R'),('s23',r'$\sin^2\theta_{23}$','the same matrices','0.480(25)','M'),
 ('dCP',r'CP phase','real matrices',r'hint: 211(33)$^\circ$','S'),('M1','two Majorana phases','a real, positive matrix','not measured','S')]),
('vac','Vacuum',r'A global twist at its best rate for a whole eon.',[('v',r'weak scale $v$ (GeV)','this twist is the dark energy','174.10','R'),('rho',r'dark energy$^{1/4}$ (meV)',r'$\rho_\Lambda=k\,e^{-1/k}\bar M_{\rm Pl}^4$,\ \ $k='+d+r'^2\!/\sqrt8$','2.24(2)','R')])]
C={'theta':'0','dCP':r'180$^\circ$','M1':'0, 0','v':'175(22)'}
def comp(k): return C.get(k) or num(k)+(r'$^\circ$' if k=='gamma' else '')
W=18.8; XN,XC,XF,XR,XM=3.50,6.80,7.04,13.86,14.04; P0,P1=16.08,18.66; lo,hi=.8,1.2; X=lambda q:P0+(min(max(q,lo),hi)-lo)/(hi-lo)*(P1-P0)
# what the formulas in a group of rows share: first row, last row, place of the brace, text
NOTES=[('m_c','m_u',8.72,r"\textbf{\textit{v}: weak scale, no.\,28 below}\\$v_R=1.55\,k^3\bar M_{\rm Pl}$, mirror scale"),
('m_b','m_d',9.30,r"$M_q=-k\sqrt{"+d+r"}\;Q$\\$Q=-\frac12+m'+\frac i2[m,K]$\\$m'=(2,\,1,\,1+1/"+d+r")$\\$m=(2,1,0)$: turns"),
('m_tau','m_e',9.30,r"$M_\ell=-k\sqrt{"+d+r"}\;K$\\{\fontsize{6.8}{11}\selectfont$K+\frac12=(1\!+\!1/"+d+r")cc^T\!+\!\frac12ss^T$}\\$c=(\frac23,\,1,\,2"+d+r")$\\$s=(0,\,\frac32,\,1)$"),
('s12','s23',9.68,r"$m_\nu\propto\sum_a f_am_a\,B_a^TB_a$\\$a=u,c,t$;\ \ $f_a\approx\frac12$\\$B$: from $K$ (Sec.\,5)")]
def build(Y0=9.86,H=.5705,GAP=.40):
    YR={}; o=[]; y=Y0; n=0; top=Y0-.5*H-.04
    def node(x,y,t,opt='',anc='west'): o.append(r'\node[anchor=%s,inner sep=0pt%s] at (%.3f,%.3f) {%s};'%(anc,(','+opt) if opt else '',x,y,t))
    L=len(G); ys=[]
    for gi,(col,name,text,rows) in enumerate(G):
        y1=y-.5*H; y2=y+(len(rows)-.5)*H; ys.append((y1,y2))
        o.append(r'\fill[c%s!7] (0,%.3f) rectangle (%.3f,%.3f);'%(col,y1,W,y2)); o.append(r'\fill[c%s] (0,%.3f) rectangle (.11,%.3f);'%(col,y1,y2))
        node(.26,y1+.10,r'\parbox[t]{2.80cm}{\raggedright{\fontsize{9.6}{10.4}\selectfont\bfseries\color{c%s}%s\par}\vspace{.35ex}{\fontsize{7.1}{8.2}\selectfont\color{sub}%s\par}}'%(col,name,text),anc='north west')
        for k,a,b,m,src in rows:
            n+=1; lab={'M1':'26--27'}.get(k,str(n if n<27 else n+1)); bad=k in('m_d','s23'); tc='bad' if bad else 'ink'; r=R[k]
            b=b if b.startswith('$') or not b.startswith('\\dl') else '$'+b+'$'
            node(XN-.07,y,r'\fontsize{5.2}{6}\selectfont\color{lite}%s'%lab,anc='east'); node(XN,y,r'\color{%s}%s'%(tc,a)); node(XF,y,r'\color{sub}%s'%b); node(XR,y,r'\bfseries\color{%s}%s'%(tc,comp(k)),anc='east'); node(XM,y,r'\color{sub}%s'%m)
            o.append(r'\mk%s{%.3f}{%.3f}'%(src,XC,y))
            if r['m']:
                q=r['c']/r['m']
                if r['et']>0: o.append(r'\draw[line width=5pt,%s] (%.3f,%.3f)--(%.3f,%.3f);'%('badl' if bad else 'bll',X(q-r['et']),y,X(q+r['et']),y))
                e=r['ed']*q; o.append(r'\draw[line width=1pt,%s] (%.3f,%.3f)--(%.3f,%.3f);'%('bad2' if bad else 'bl',X(q-e),y,X(q+e),y)); o.append(r'\fill[%s] (%.3f,%.3f) circle (.082);'%('bad2' if bad else 'bl',X(q),y))
            YR[k]=y; y+=H
        y+=GAP*H
    for a,b,x,t in NOTES:
        o.append(r'\draw[line width=.7pt,cmatter!70,decorate,decoration={brace,amplitude=3.5pt}] (%.3f,%.3f)--(%.3f,%.3f);'%(x,YR[a]-.2,x,YR[b]+.2))
        node(x+.24,(YR[a]+YR[b])/2,r'\parbox{4.6cm}{\raggedright\fontsize{%s}\selectfont\color{sub}%s}'%('7.6}{12' if a=='m_c' else '7.3}{11' if a!='s12' else '7.3}{13',t))
    bot=ys[-1][1]; grid=[r'\draw[%s] (%.3f,%.3f)--(%.3f,%.3f);'%('line width=.8pt,gry' if q==1 else 'line width=.5pt,gry!45',X(q),a,X(q),b) for a,b in ys for q in(.9,1,1.1)]
    k=[i for i,l in enumerate(o) if l.startswith(r'\fill[c')]; 
    bg=[l for l in o if l.startswith(r'\fill[c')]; fg=[l for l in o if not l.startswith(r'\fill[c')]
    hd=top-.30; ax=[]
    for q,s in((.8,'0.8'),(.9,'0.9'),(1,'1'),(1.1,'1.1'),(1.2,'1.2')): ax.append(r'\node[inner sep=0pt] at (%.3f,%.3f) {\fontsize{6.6}{7}\selectfont\color{sub}%s};'%(X(q),hd+.10,s))
    for x,t,a in((XN,r'parameter','west'),(XF,r'formula (at $v_R$) or short reason','west'),(XR,'computed','east'),(XM,'measured','west')): ax.append(r'\node[anchor=%s,inner sep=0pt] at (%.3f,%.3f) {\fontsize{7.8}{8}\selectfont\itshape\color{sub}%s};'%(a,x,hd,t))
    ax.append(r'\node[inner sep=0pt] at (%.3f,%.3f) {\fontsize{7.8}{8}\selectfont\itshape\color{sub}computed / measured};'%((P0+P1)/2,hd-.24)); ax.append(r'\node[anchor=west,inner sep=0pt] at (0,%.3f) {\fontsize{13}{14}\selectfont\bfseries\color{tl}All 29 from it};'%(hd-.03))
    return bg+grid+fg+ax,bot,n
if __name__=='__main__':
    body,bot,n=build(); print('rows',n,'bottom %.2f cm'%bot)
    HEAD=r'''% written by poster.py
\providecommand{\href}[2]{#2}%
\begin{tikzpicture}[x=1cm,y=-1cm,every node/.style={font=\sffamily\fontsize{8.9}{10}\selectfont}]
\useasboundingbox (0,0) rectangle (18.8,28.0);
\node[anchor=north west,inner sep=0pt] at (0,0) {\parbox{18.8cm}{\fontsize{25.5}{29.5}\selectfont\rmfamily\bfseries\color{tl}Deriving 29 Standard Model parameters\\from one (or zero) in LdGS}};
\node[anchor=north east,inner sep=0pt] at (18.8,1.05) {\parbox{8.9cm}{\raggedleft\fontsize{8.6}{10.6}\selectfont\color{sub}Jaros\l{}aw Duda, Jagiellonian University, Krak\'ow\\version 1.0, 1 January 2027\\\href{https://doi.org/10.5281/zenodo.25867382}{\textcolor{sub}{doi:10.5281/zenodo.25867382}}}};
% ---- the Lagrangian
\fill[boxbg,rounded corners=3pt] (0,2.42) rectangle (18.8,7.02);
\node[anchor=north west,inner sep=0pt] at (.3,2.58) {\fontsize{9.8}{11}\selectfont\color{tl}\textbf{The Landau--de Gennes--Skyrme (LdGS) field:} ten lines at every point of a flat 4D, ordered like a liquid crystal};
@ICONS@
\node[anchor=west,inner sep=0pt] at (.3,3.60) {\eqs{$\displaystyle\frac{\mathcal L}{\sqrt{-g}}\,=\,$\tc{vac}{$\displaystyle\tfrac12\mathcal R$}}};\node[anchor=north west,inner sep=0pt] at (.30,4.30) {\lw{vac}{gravity: axes that\\turn on a flat 4D}};
\node[anchor=west,inner sep=0pt] at (4.72,3.60) {\eqs{\tc{forces}{$\displaystyle-\,\frac{\dl^{-2}\!+1+\dl^{2}}{64\pi}\,\mathrm{tr}F^2$}}};\node[anchor=north west,inner sep=0pt] at (4.79,4.30) {\lw{forces}{all forces: one connection\\for 45 turns of ten lines}};
\node[anchor=west,inner sep=0pt] at (10.36,3.60) {\eqs{\tc{higgs}{$\displaystyle-\tfrac12|DX|^2$}}};\node[anchor=north west,inner sep=0pt] at (10.43,4.30) {\lw{higgs}{a twist tells\\colour from weak}};
\node[anchor=west,inner sep=0pt] at (14.52,3.60) {\eqs{\tc{higgs}{$\displaystyle-|DH|^2-V_{\!\dl}(X,\!H)$}}};\node[anchor=north west,inner sep=0pt] at (14.59,4.30) {\lw{higgs}{Higgs; the potential rests\\at the lengths $\dl^{-1},\,1,\,\dl$}};
\node[anchor=west,inner sep=0pt] at (2.62,5.66) {\eqs{\tc{matter}{$\displaystyle+\;\bar\psi\,i\gamma^\mu\!D_\mu\psi$}}};\node[anchor=north west,inner sep=0pt] at (2.69,6.08) {\lw{matter}{three families, partners too:\\waves that turn 2, 1, 0 times}};
\node[anchor=west,inner sep=0pt] at (8.24,5.66) {\eqs{\tc{matter}{$\displaystyle-\;\bar\psi\,H\,Y_{\!\dl}\,\Psi$}}};\node[anchor=north west,inner sep=0pt] at (8.31,6.08) {\lw{matter}{what of a wave reaches the core:\\$Y=k\,(\dl^{3/2},\,\dl^{1/2},\,\dl^{-1/2})$, $k=\dl^2\!/\sqrt8$}};
\node[anchor=west,inner sep=0pt] at (14.52,5.66) {\eqs{\tc{matter}{$\displaystyle-\,v_R\bar\Psi M_{\!\dl}\Psi+\mathrm{h.c.}$}}};\node[anchor=north west,inner sep=0pt] at (14.59,6.08) {\lw{matter}{heavy partners: a line that\\is stretched and twisted}};
% ---- one free parameter: three lengths, drawn to scale
\fill[dcol,rounded corners=3pt] (0,7.16) rectangle (18.8,8.74);
\node[anchor=west,inner sep=0pt] at (.35,7.96) {\fontsize{15}{17}\selectfont\bfseries\color{white}One free parameter:};
\node[anchor=west,inner sep=0pt] at (5.42,7.93) {\fontsize{21.5}{23}\selectfont\rmfamily\bfseries\color{white}$\boldsymbol\delta\mathbf{\,=\,0.102153}$};
\foreach \a/\l/\t in {10.50/6.170/{1/\delta},17.05/.630/1,18.10/.0644/\delta}{\fill[white] (\a,7.40) rectangle (\a+\l,7.50);\node[inner sep=0pt,anchor=north] at (\a+\l/2,7.57) {\fontsize{8.4}{8.4}\selectfont\color{white}$\t$};}
\node[anchor=north west,inner sep=0pt] at (10.50,7.93) {\parbox{8.25cm}{\raggedright\fontsize{7.9}{10}\selectfont\color{white}three lengths of the field, to scale (in Planck lengths)\\or zero, if $1/\delta^2=96$ states of matter (data without $\Lambda$: 95.9(2))}};
% ---- the table
'''
    f=bot+.17
    FOOT=r'''
\mkS{.10}{%.3f}\node[anchor=west,inner sep=0pt] at (.28,%.3f) {\color{sub}\textbf{8} follow from the Lagrangian};
\mkM{4.95}{%.3f}\node[anchor=west,inner sep=0pt] at (5.13,%.3f) {\color{sub}\textbf{11} from matrices that five others have fixed};
\mkR{11.62}{%.3f}\node[anchor=west,inner sep=0pt] at (11.80,%.3f) {\color{sub}\textbf{10} read off, or used to fix the matrices};
\node[anchor=north west,inner sep=0pt] at (0,%.3f) {\parbox{18.8cm}{\fontsize{8.3}{10.2}\selectfont\color{sub}Of 24 measured, 22 agree within 1.5 errors (of data and steps). \textcolor{bad}{Orange:} the two that do not. $v$ is no.\,28, computed from $\delta$ to 12\,\%%; masses are shown for its measured value. $\bar M_{\rm Pl}$: reduced Planck mass. Pale bars: error of the calculation. A dark doublet of 1.07\,TeV enters through a logarithm. Many of the rules were read off the data, so this is a hypothesis with tests, and the zero is a hint. The field behind it: doi:10.5281/zenodo.25397022}};
\end{tikzpicture}
'''%(f+.13,f+.13,f+.13,f+.13,f+.13,f+.13,f+.43)
    I=[]
    for f,x,y,c in((icons.forces,3.88,3.90,'cforces'),(icons.twist,9.52,3.90,'chiggs'),(icons.higgs,13.66,3.86,'chiggs'),(icons.families,1.42,6.00,'cmatter'),(icons.core,7.26,5.98,'cmatter'),(icons.partner,13.44,5.98,'cmatter')): I+=icons.put(x,y,f(c))
    HEAD=HEAD.replace('@ICONS@','\n'.join(I))
    open('poster.tex','w').write(HEAD+'\n'.join(body)+FOOT)
