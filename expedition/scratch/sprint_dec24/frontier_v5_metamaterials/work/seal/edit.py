from pathlib import Path
p=Path('lattice_solver.cpp')
s=p.read_text()
def replace(a,b):
    global s
    if a not in s: raise RuntimeError(a)
    s=s.replace(a,b)
replace('strut severance', 'element severance')
replace('every accepted state is a local minimiser of the incremental energy: Newton with block sparse','residual based Newton solve using block sparse')
replace('fracture is event driven:', 'fracture is checked after each load increment, then')
replace('#include <chrono>', '#include <iostream>\n#include <limits>\n#include <stdexcept>')
replace('while(a>M_PI)a-=2*M_PI; while(a<=-M_PI)a+=2*M_PI; return a;', 'double b=remainder(a,2*M_PI); return b<=-M_PI?M_PI:b;')
replace('  double ub=', '  if(!(l>0 && isfinite(l))) throw runtime_error("collapsed or invalid element");\n  double ub=')
replace('    #pragma omp simd reduction(+:Wel,Whd,Wds,Nf,M1,M2,k00,k01,k02,k11,k12,k22)','')
replace('l2=ex*ex+ey*ey,s=', 'l2=ex*ex+ey*ey; if(!(l2>0 && isfinite(l2))) throw runtime_error("invalid segment"); double s=')
replace('    double nx=dx/d', '    if(!(d>0)) throw runtime_error("coincident contact points");\n    double nx=dx/d')
replace('k[2*m*0+ (m==3?6*(3*i+r)+3*j+c:6*(2*i+r)+2*j+c)]','k[6*(m*i+r)+m*j+c]')
replace('double fmax=1e-30*0+Fref;', 'if(!isfinite(W)) return false; double fmax=Fref;')
replace('if(!fixd[i]) rmax=max(rmax,r); else fmax=max(fmax,0.0*r);','if(!isfinite(r)) return false; if(!fixd[i]) rmax=max(rmax,r);')
replace('while(!ch.factor(shiftD,s)) s*=2;', 'while(!ch.factor(shiftD,s)){ s*=2; if(s>1e3) return false; }')
replace('i*7919','i*7919LL')
replace('for(int i=0;i<3*N;i++) u[i]+=1e-3*b[i]/mx;', 'if(!(mx>0 && isfinite(mx)))return false; for(int i=0;i<3*N;i++) u[i]+=1e-3*b[i]/mx;')
replace('    int nx=(int)((x1-x0)/cs)+1,ny=(int)((y1-y0)/cs)+1; vector<VI> g(nx*ny);', '''
    for(double v:P) if(!isfinite(v)) throw runtime_error("invalid point");
    for(const auto &e:el) if(e.alive){
      double len=hypot(P[2*e.a]-P[2*e.b],P[2*e.a+1]-P[2*e.b+1]);
      if(!(len>0 && isfinite(len))) throw runtime_error("invalid current length");
      cs=max(cs,len+tmax+margin);
    }
    double gx=(x1-x0)/cs,gy=(y1-y0)/cs;
    if(!(gx>=0 && gy>=0 && (gx+1)*(gy+1)<=4000000))throw runtime_error("invalid contact grid");
    int nx=int(gx)+1,ny=int(gy)+1; vector<VI> g(size_t(nx)*ny);''')
replace('g[(int)((my-y0)/cs)*nx+(int)((mx-x0)/cs)].push_back(e);','g.at(size_t((my-y0)/cs)*nx+size_t((mx-x0)/cs)).push_back(e);')
replace('V tn(N,0); for(auto&E:el){','V tn(N,0); for(auto&E:el) if(E.alive){')
replace('int ix=(int)((P','if(tn[n]==0) continue; int ix=(int)((P')
replace('np[i].e!=pairs[i].e','np[i].e!=pairs[i].e||np[i].r!=pairs[i].r')
s=s[:s.index('double elWork=')] + '''
// A Newton step can move a node outside the initial search margin.
// Repeat at fixed grips if the final geometry introduced a loaded pair.
bool equilibrate(V &u,const V *inc,int iterations,double tol,double &res) {
  for(int attempt=0;attempt<8;++attempt){
    if(!relax(u,attempt==0?inc:nullptr,iterations,tol,res))return false;
    rebuildPairs(u);
    if(!needOrder)return true;
    V R;
    double w=assemble(u,R,false);
    if(!isfinite(w))return false;
    res=0;
    for(int i=0;i<3*N;i++){
      if(!isfinite(R[i]))return false;
      if(!fixd[i])res=max(res,abs(R[i])/(i%3==2?rotref:1.0)/Fref);
    }
    if(res<tol)return true;
  }
  return false;
}

int solve_specimen(){
  int nm,co,maxEv,nchk;
  double lamMax,dl0,dlmax,dlmin,stopFrac,tol;
  if(!(cin>>Es>>sy>>H>>ef>>kc>>co>>lamMax>>dl0>>dlmax>>dlmin>>stopFrac>>tol>>maxEv
       >>N>>NE>>NS>>nm))return 1;
  // Bounds keep all 2*N, 3*N, 9*N, 15*NE and local index arithmetic in range.
  if(!(N>=2 && N<=200000 && nm>=2 && nm<=N && NS>=1 && NS<=NE && NE<=1000000
       && Es>0 && sy>0 && H>=0 && ef>0 && kc>=0 && (co==0 || co==1)
       && lamMax>0 && lamMax<=10 && dlmin>=1e-12 && dlmin<=dl0 && dl0<=dlmax
       && stopFrac>=0 && stopFrac<=1 && tol>0 && maxEv>=1))return 1;
  contactOn=co;
  X.resize(2*N); fixd.resize(3*N); coef.resize(3*N); nodeStrut.resize(N);
  for(int i=0;i<N;i++){
    if(!(cin>>X[2*i]>>X[2*i+1]>>fixd[3*i]>>fixd[3*i+1]>>fixd[3*i+2]
         >>coef[3*i]>>coef[3*i+1]>>coef[3*i+2]>>nodeStrut[i]))return 1;
    if(i<nm ? nodeStrut[i]!=-1 : nodeStrut[i]<0 || nodeStrut[i]>=NS)return 1;
    for(int k=3*i;k<3*i+3;k++)if((fixd[k]!=0 && fixd[k]!=1)||(!fixd[k] && coef[k]!=0))return 1;
  }
  el.resize(NE);strutA.assign(NS,-1);strutB.assign(NS,-1);
  VI seen(NS),counts(NS);
  for(Elem &e:el){
    if(!(cin>>e.a>>e.b>>e.strut>>e.pos>>e.npos>>e.t))return 1;
    int id=e.strut;
    if(e.a<0 || e.b<0 || e.a>=N || e.b>=N || e.a==e.b || id<0 || id>=NS ||
       !(e.t>0) || e.npos<1 || e.npos>NE || e.pos!=seen[id] || e.pos>=e.npos)return 1;
    if(e.pos==0){
      if(e.a>=nm)return 1;
      strutA[id]=e.a; counts[id]=e.npos;
    }else if(e.a!=strutB[id] || e.npos!=counts[id])return 1;
    if(e.pos==e.npos-1 ? e.b>=nm : nodeStrut[e.b]!=id)return 1;
    seen[id]++; strutB[id]=e.b;
    e.dx=X[2*e.b]-X[2*e.a]; e.dy=X[2*e.b+1]-X[2*e.a+1];
    e.L=hypot(e.dx,e.dy); e.alive=true;
    if(!(e.L>0 && isfinite(e.L)))return 1;
  }
  for(int i=0;i<NS;++i)if(!seen[i] || seen[i]!=counts[i] || strutA[i]==strutB[i])return 1;
  if(!(cin>>nchk) || nchk<0 || nchk>100000)return 1;
  V chk(nchk);double prev=0;
  for(auto &c:chk){if(!(cin>>c) || c<=prev || c>lamMax)return 1;prev=c;}
''' + s[s.index('  ep.assign'):]
replace('auto T0=chrono::steady_clock::now();','')
replace('double Fcur=0;', '')
replace('bool peakDumped=false; V upk;','')
replace('int nc=0;', 'size_t nc=0;')
replace('CONTACT %d','CONTACT %zu')
replace('ok=relax(u,&dup', 'rebuildPairs(u);ok=equilibrate(u,&dup')
replace('ok=relax(u,nullptr,600', 'rebuildPairs(u);ok=equilibrate(u,nullptr,600')
replace('double Fb=F;','')
replace('(void)Fb;', 'if(wr>1 && nb>=maxEv){fail=true; printf("FAIL event limit\\n");}')
replace('if(nb>=maxEv) break;', 'if(nb>=maxEv && lam<lamMax-1e-12){fail=true;printf("FAIL event limit\\n");break;}')
s=s[:s.index('double T=chrono')] + '''
  printf("DONE lam %.8g broken %d iters %ld facs %ld fail %d\\n",lam,nb,nIter,nFac,(int)fail);
  return fail?2:0;
}
int main(){
  try {return solve_specimen();}
  catch(const exception &e){cerr<<e.what()<<'\\n';return 3;}
}
'''
p.write_text(s)
