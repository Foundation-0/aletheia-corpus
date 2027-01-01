"""From the scale M of the heavy vectors down to 173.1 GeV: three forces, the top's coupling, the heavy partners and the neutrinos' factors.
Written anew for this article.  Input: 1/alpha_U, twist k, v_R, m0 (all heavy scales follow) ; nothing else is adjusted.

Above the right-handed W: SU(3) x SU(2)L x SU(2)R x U(1)_X, X = sqrt(3/2)(B-L)/2, two loops for the forces (with the Yukawa part),
one loop for the vertices and for the masses of the partners.
Each up quark has a partner with 46 waves (one per turn of the ten lines and one for the phase), coupled by the connection itself, g_U.
Parts:  U (3,1,1,4/3)+cc   Q (3,2,2,-2/3)+cc   T (1,3,1)+(1,1,3)   O (8,1,1)   S (1,1,1)   P the phase
Vertices of the light Higgs pair with the parts, squared and summed (tr16 T^2 = 2):
   Q-U 1/2 per root,  q^c-Q 1/2 per root,  L-T 3/4,  L-S 3/8,  L-P 1/8 ; the octet has none."""
import numpy as np, math
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from forces import add, smc, SM, GAUGE, FAM, HIG, TEN, TEND, Up, Qp, Tr, Oc
PI=math.pi; K=1/(16*PI*PI); MPL=2.435323e18
PARTS='UQTSPO'; CPL=5                                   # first five have vertices
FIELDS=dict(U=Up,Q=Qp,T=Tr,O=Oc,S=[],P=[])
BB={p:(add(FIELDS[p]) if FIELDS[p] else (np.zeros(4),np.zeros((4,4)))) for p in PARTS}
BASE=add(FAM+HIG); TENB=add(TEN); TEDB=add(TEND)
# quadratic Casimirs (colour, left, right, X^2)
CQ=np.array([4/3,.75,0,1/24]); CQc=np.array([4/3,0,.75,1/24]); CL=np.array([0,.75,0,3/8])
CF=dict(U=np.array([4/3,0,0,2/3]),Q=np.array([4/3,.75,.75,1/6]),T=np.array([0,2.,0,0]),S=np.zeros(4),P=np.zeros(4),O=np.array([3.,0,0,0]))
PSI=dict(U=CQ,Q=CQc,T=CL,S=CL,P=CL)
# wave-function sums per unit of (vertex)^2
def sums(c2,on):    # c2: dict part -> c^2 (0 if the part has left)
    c={p:(c2[p] if on[p] else 0.) for p in 'UQTSP'}
    gh=1.5*c['U']+3*c['Q']+.75*c['T']+.375*c['S']+.125*c['P']
    gq=.5*c['U']+c['Q']; gl=.75*c['T']+.375*c['S']+.125*c['P']
    gF=dict(U=c['U'],Q=.5*c['Q'],T=.5*c['T'],S=1.5*c['S'],P=.5*c['P'],O=0.)
    y4=np.array([2*c['U']+4*c['Q'],0,0,4.25*c['U']+2.5*c['Q']+1.125*c['T']+.5625*c['S']+.1875*c['P']])
    y4[1]=y4[2]=(2.25*c['U']+13.5*c['Q']+4.125*c['T']+.5625*c['S']+.1875*c['P'])/3
    return gh,gq,gl,gF,y4
def down(aUi,k,vR,m0,Y3,mcv,muv,v=174.104,const=True,six=2.,dark=(1070.,10**8.66),tens=None,Mc=None,Mu=None,yukawa=True,full=False):
    """Y3: m_t not put in.  mcv, muv: m_c/v and m_u/v at v_R, they set the partners' masses.  tens: masses of the heavy lines of the three tens over v_R: [coloured],[doublets]"""
    gU=math.sqrt(4*PI/aUi); M=math.sqrt(2)*gU*k*MPL; tens=tens or ([3.1*k/3.1]*3,[3.1*k/3.1]*3); mU3=.5*vR
    lam=np.array([5,6,6,8.]) if const else np.zeros(4)
    a0=np.array([aUi]*4)-lam/(12*PI)+21/(12*PI)*math.log(six)*np.array([1,0,0,4.])      # the six vectors between coloured planes weigh 2 M
    LN=math.log; T1=LN(M); T0=LN(vR)
    # state: 1/alpha (4) ; ln c (third family: U Q T S P) ; ln c (charm) ; ln c (up) ; ln mass factors third (U Q T S P O) ; same charm ; operators c: [quark, A_T, A_S, A_P, B_S, B_P]
    def solve(Mc,Mu):
        st=np.concatenate([a0,np.zeros(5+5+5+6+6)]); t=T1; on3={p:True for p in PARTS}; onc={p:Mc<M for p in PARTS}; onu={p:Mu<M for p in PARTS}
        mass3=dict(U=0,Q=.75*m0,T=m0,S=m0,P=0,O=m0); rec={}; track=[]
        def rhs(t,x):
            a=1/x[:4]; g2=4*PI*a; c3={p:gU**2*math.exp(2*x[4+i]) for i,p in enumerate('UQTSP')}; cc={p:gU**2*math.exp(2*x[9+i]) for i,p in enumerate('UQTSP')}; cu={p:gU**2*math.exp(2*x[14+i]) for i,p in enumerate('UQTSP')}
            s3,sc,su=sums(c3,on3),sums(cc,onc),sums(cu,onu); gh=s3[0]+sc[0]+su[0]; y4=s3[4]+sc[4]+su[4]
            b=GAUGE[0]+BASE[0]+4*(TENB[0]+TEDB[0]); B=GAUGE[1]+BASE[1]+4*(TENB[1]+TEDB[1])
            for o in(on3,onc,onu):
                for p in PARTS:
                    if o[p]: b=b+BB[p][0]; B=B+BB[p][1]
            d=[-(b+(B@a)/(4*PI)-(y4*K if yukawa else 0))/(2*PI)]
            for s in(s3,sc,su):
                psi=dict(U=s[1],Q=s[1],T=s[2],S=s[2],P=s[2])
                d.append(np.array([K*(gh+.5*psi[p]+.5*s[3][p]-3*((PSI[p]+CF[p])@g2)) for p in 'UQTSP']))
            for s in(s3,sc): d.append(np.array([K*(s[3][p]-6*(CF[p]@g2)) for p in PARTS]))
            return np.concatenate(d)
        mc_=lambda p,t,x:LN(Mc)+x[25+PARTS.index(p)]
        m3_=lambda p,t,x:(LN(mass3[p])+x[19+PARTS.index(p)]) if mass3[p]>0 else -1e9
        while t>T0+1e-9:
            ev=[]; lab=[]
            for p in PARTS:
                if on3[p] and mass3[p]>0: ev.append((lambda p:lambda t,x:t-m3_(p,t,x))(p)); lab.append((3,p))
                if onc[p]: ev.append((lambda p:lambda t,x:t-mc_(p,t,x))(p)); lab.append((2,p))
            if any(onu.values()): ev.append(lambda t,x:t-LN(Mu)); lab.append((1,''))
            for e in ev: e.terminal=True; e.direction=-1
            s=solve_ivp(rhs,(t,T0),st,events=ev,rtol=1e-9,atol=1e-10,max_step=1.0); track.append((t,s.t[-1],s.t,s.y))
            st=s.y[:,-1]; t=s.t[-1]; hit=[l for l,e in zip(lab,s.t_events) if len(e)]
            if not hit: break
            for w,p in hit:
                rec[(w,p)]=(t,st.copy());
                if w==3: on3[p]=False
                if w==2: onc[p]=False
                if w==1:
                    for q in PARTS: onu[q]=False
            t-=1e-9
        return st,rec,track,mass3
    # operators of charm below its partner: run with the couplings of 'track'
    def oprun(track,rec,key,kind):
        t0,x0=rec[key]; out=0.
        for a,b,ts,ys in track:
            for i in range(len(ts)-1):
                hi,lo=ts[i],ts[i+1]
                if hi>t0+1e-7: continue
                def gamma(j,mid):
                    x=ys[:,j]; g2=4*PI/x[:4]; on={p:((3,p) not in rec) or rec[(3,p)][0]<mid for p in PARTS}; onc={p:rec[(2,p)][0]<mid for p in PARTS}
                    c3={p:gU**2*math.exp(2*x[4+q]) for q,p in enumerate('UQTSP')}; cc={p:gU**2*math.exp(2*x[9+q]) for q,p in enumerate('UQTSP')}
                    gh=sums(c3,on)[0]; sc=sums(cc,onc); gh+=sc[0]; gl=.5*sc[2]; gq=.5*sc[1]
                    if kind=='quark': return K*(-8*g2[0]-2.25*(g2[1]+g2[2])-2.5*g2[3]+2*gh+2*gq)
                    if kind=='A': return K*(-3*g2[1]+2*gh+2*gl)
                    if kind=='B': return K*(-2.25*(g2[1]+g2[2])-4.5*g2[3]+2*gh+2*gl)
                mid=(hi+lo)/2; out+=.5*(gamma(i,mid)+gamma(i+1,mid))*(lo-hi)
        return out
    def charm(Mc,Mu):
        st,rec,track,m3=solve(Mc,Mu); q=sum(.5*gU**2*math.exp(2*rec[(2,p)][1][9+i])/math.exp(rec[(2,p)][0])*math.exp(oprun(track,rec,(2,p),'quark')) for i,p in((0,'U'),(1,'Q')))*vR   # exchange of U and of Q (the same operator)
        return q,st,rec,track,m3
    growth=None
    if Mc is None:
        Muu=Mu or 1e30
        f=lambda l:math.log(charm(math.exp(l),Muu)[0]/mcv)
        if f(math.log(.999*M))>0: Mc=.999*M
        else: Mc=math.exp(brentq(f,math.log(30*vR),math.log(.999*M),xtol=1e-5))
    if Mu is None:
        Mu=Mc*mcv/muv                                       # same growth as charm's as a first value; above M it does not matter
        if Mu<M: Mu=Mu*(M/Mu)**.0
    q,st,rec,track,m3=charm(Mc,Mu)
    # third family at v_R
    yt=math.sqrt(.5)*gU*math.exp(st[4]); MQ=math.exp(rec[(3,'Q')][0]); shQ=.5*gU**2*math.exp(2*st[5])*(vR/MQ)**2; shQ=shQ/(1+shQ); MT_=math.exp(rec[(3,'T')][0]); shT=.5*gU**2*math.exp(2*st[6])*(vR/MT_)**2; shT=shT/(1+shT); y0=yt; yt=yt*math.sqrt(1-shQ)
    # neutrinos.  factor f: m_nu = (v/vR) f m_q (before the way down in the Standard Model)
    def nu3():
        # states nu, nu^c, T_L, T_R, S, P with running vertices taken at each part's own mass, light operator run down
        x=rec[(3,'T')][1]; cT=gU*math.exp(x[6]); MT=math.exp(rec[(3,'T')][0]); fT=math.exp(oprun(track,rec,(3,'T'),'A'))
        x=rec[(3,'S')][1]; cS=gU*math.exp(x[7]); MS=math.exp(rec[(3,'S')][0]); fS=math.exp(oprun(track,rec,(3,'S'),'A'))
        # the massless phase forces nu^c out: m = A - B^2/A with A,B -> only the differences survive: m = v^2 (4 * 3/8 cS^2/MS + 1/4 cT^2/MT) = v^2/2 (3 cS^2/MS + cT^2/MT /2 ...)
        return cT,MT,fT,cS,MS,fS
    cT,MT,fT,cS,MS,fS=nu3()
    res=dict(inv=None,y0=y0,shQ=shQ,shT=shT,M=M,gU=gU,yt=yt,Mc=Mc,Mu=Mu,mc=q,parts={p:math.exp(rec[(3,p)][0])/vR for p in 'QTSO' if (3,p) in rec},st=st)
    # matrices for neutrinos: third family exactly (6x6), charm by A,B
    def seesaw(cT2,cS2,cP2,MTL,MTR,MS_,MP):
        h=np.array([v,vR]); m=np.zeros((6,6)); s38,s18=math.sqrt(3/8),math.sqrt(1/8)
        m[0,2]=.5*math.sqrt(cT2)*v; m[1,3]=.5*math.sqrt(cT2)*vR; m[0,4]=s38*math.sqrt(cS2)*v; m[1,4]=-s38*math.sqrt(cS2)*vR; m[0,5]=s18*math.sqrt(cP2)*v; m[1,5]=s18*math.sqrt(cP2)*vR
        m=m+m.T; m[2,2],m[3,3],m[4,4],m[5,5]=MTL,MTR,MS_,MP; w=np.linalg.eigvalsh(m); return min(abs(w))
    cP=gU*math.exp(st[8]); mnu3=seesaw(cT**2*fT,cS**2*fS,cP**2,MT,MT,MS,0.); res['nu3_raw']=2*gU**2*v*v/m0*1e9
    res['f3']=mnu3/((v/vR)*yt*v); res['mnu3']=mnu3*1e9
    if (2,'T') in rec:
        o=lambda p,kind:math.exp(oprun(track,rec,(2,p),kind)); g=lambda p,i:gU*math.exp(rec[(2,p)][1][9+i]); m=lambda p:math.exp(rec[(2,p)][0])
        A=.25*g('T',2)**2/m('T')*o('T','A')+3/8*g('S',3)**2/m('S')*o('S','A')+1/8*g('P',4)**2/m('P')*o('P','A')
        B=-3/8*g('S',3)**2/m('S')*o('S','B')+1/8*g('P',4)**2/m('P')*o('P','B')
        res['f2']=(A-B*B/A)*v*v/((v/vR)*q*v); res['AB']=(A/(.5*gU**2/m0),B)
    # first family: partner at or above M, the operators run all the way
    def fromM(kind):
        out=0.
        rec_={**rec,(9,'M'):(T1-1e-6,None)}
        return math.exp(oprun(track,rec_,(9,'M'),kind))
    a_,b_,q_=.75*fromM('A'),.25*fromM('B'),fromM('quark'); res['f1']=(a_-b_*b_/a_)/q_; res['grow_u']=q_
    # forces below
    z4=st[:4]; WR=vR*math.sqrt(2*PI/z4[2]); res['WR']=WR/vR        # heavy W of the right side: g_R v_R/sqrt2, with the running coupling (Astra, round 2; 0.40 until then)
    t=LN(vR); thr=sorted([LN(173.1),LN(WR),LN(mU3),LN(dark[0]),LN(dark[1])]+[LN(x*vR) for x in tens[0]+tens[1]]+[LN(vR)],reverse=True)
    def lowfields(m):
        L=[]
        if m>dark[0]: L.append(((1,2,(.5,-.5)),TEND))
        if m>dark[1]: L.append(((3,1,(-1/3,1/3)),TEN))
        for x in tens[0]:
            if m>x*vR: L.append(((3,1,(-1/3,1/3)),TEN))
        for x in tens[1]:
            if m>x*vR: L.append(((1,2,(.5,-.5)),TEND))
        return L
    x=z4.copy(); z=None
    for hi,lo in zip(thr[:-1],thr[1:]):
        m=math.exp((hi+lo)/2); L=lowfields(m)
        if m>WR:
            b=GAUGE[0]+BASE[0]; B=GAUGE[1]+BASE[1]
            for _,f in L: q_=add(f); b=b+q_[0]; B=B+q_[1]
            if m>mU3: b=b+BB['U'][0]; B=B+BB['U'][1]
            f=lambda t,x:-(b+(B@(1/x))/(4*PI)-np.array([4,1.5*2*.5*2,1.5,2.125*2])*yt**2*K)/(2*PI)
            x=solve_ivp(f,(hi,lo),x,rtol=1e-9,atol=1e-11).y[:,-1]
        else:
            if z is None: z=np.array([x[0],x[1],.6*x[2]+.4*x[3]])-(np.array([0,0,.6*2/(12*PI)]) if const else 0)
            b,B=SM[0].copy(),SM[1].copy()
            for s,_ in L: q_=smc(*s); b=b+q_[0]; B=B+q_[1]
            f=lambda t,x:-(b+(B@(1/x))/(4*PI)-np.array([2,1.5,1.7])*ytrun(t)**2*K)/(2*PI)
            z=solve_ivp(f,(hi,lo),z,rtol=1e-9,atol=1e-11).y[:,-1]
    a3,a2,a1=z; res['inv']=np.array([a1/.6,a2,a3]); return res
_Y=None
def ytrun(t):
    global _Y
    if _Y is None:
        import running as RN; ls=np.linspace(2.24,12.5,25); _Y=(ls*math.log(10),np.array([RN.measured(l)[0] for l in ls]))
    return float(np.interp(t,*_Y))
if __name__=='__main__':
    base=dict(aUi=24.14,k=3.695e-3,vR=10**11.27,m0=2.62*10**11.27,Y3=None,mcv=1.669e-3,muv=3.216e-6)
    def show(nm,**kw):
        d=dict(base); d.update(kw); x=down(**d); a=x['inv']; print('%-34s 1/a_Y,2,3 %.2f %.2f %.2f | 1/a %.2f s2 %.4f as %.4f | y_t %.4f M %.2e Mc %.2e (%.2f k^2) Mu %.1e | parts %s | shares %.3f %.3f | f %.3f %.3f %.3f m_nu3 %.1f raw %.1f'%(nm,*a,a[0]+a[1],a[1]/(a[0]+a[1]),1/a[2],x['yt'],x['M'],x['Mc'],x['Mc']/MPL/d['k']**2,x['Mu'],{p:round(q,2) for p,q in x['parts'].items()},x['shQ'],x['shT'],x['f1'],x.get('f2',0),x['f3'],x['mnu3'],x['nu3_raw'])); return x
    show('central'); show('six at M',six=1.); show('no constants',const=False); show('no Yukawa part',yukawa=False)
    t=([2.8/3.1*3.695e-3,4.3/3.1*3.695e-3,10.8/3.1*3.695e-3],[2.8/3.1*3.695e-3,4.3/3.1*3.695e-3,10.8/3.1*3.695e-3]); show('tens 2.8 4.3 10.8',tens=t)
    show('1/a_U 23.7',aUi=23.7,tens=t); show('1/a_U 24.20',aUi=24.20,tens=t)
