\\ Exact witnesses for prop:seven. Run with GP 2.17.3 from verification/.
default(nbthreads,1);
require(t,msg)=if(!t,error(msg));
decode(v,n)={
  require(#v==2 && v[1]>0 && denominator(v)==1 && #v[2]==n,"coordinate format");
  Polrev(v[2])/v[1]
};
element(v,F)=Mod(decode(v,poldegree(F.pol)),F.pol);
polyat(g,t)=subst(g,x,t);

\\ Frobenius traces by complete-square fibre count, checked against ellap.
ap(E,q)={
  require(valuation(E.disc,q)==0 && denominator(E[1..5])%q,"good model");
  my(v=-sum(t=0,q-1,kronecker(lift(Mod(4*t^3+E.b2*t^2+2*E.b4*t+E.b6,q)),q)));
  require(v==ellap(E,q),"trace");
  v
};
projective(E)={
  require(ap(E,7)==0,"supersingularity");
  apply(q->lift(Mod(ap(E,q)^2/q,7)),[17,41])
};
poles(E,id)={
  my(T=factor(denominator(E.j)),D=ellminimalmodel(E),out=List());
  for(i=1,matsize(T)[1],
    my(q=T[i,1],m=T[i,2],A=elllocalred(E,q),s=ellap(E,q));
    require(isprime(q)&&A[1]==1&&A[2]==m+4&&valuation(D.disc,q)==m,"multiplicative pole");
    my(signq=if(q==2,(-1)^(D.a2+D.a3),kronecker(-D.c6,q)));
    require(signq==s,"split sign");
    require(m%7!=0||(id==9&&q==2&&m==7&&s==1),"seventh-order pole");
    for(k=1,2,if(q^(2*k)%7==1,require((s*q^k)%7!=1,"lower fixed line")));
    listput(out,[q,m,s]));
  require(#select(w->w[1]>7&&w[2]==1,Vec(out)),"simple pole away from conductor 15");
  Vec(out)
};

\\ Identify the period and orient sigma on a single torsion and cyclotomic pair.
doub(t)=(t^4-t^2-2*t-1)/(4*t^3+5*t^2+2*t+1);
period(F,Q)={
  my(E=ellinit([1,1,1,0,0]),p=subst(elldivpol(E,7),x,y));
  require(E.disc==-15&&E.c4==1&&ap(E,7)==0,"base curve");
  my(a=Mod(y,p),b=doub(a),c=doub(b),z0=Mod(z,z^3+z^2-2*z-1));
  my(z1=z0^2-2,z2=z1^2-2,h=a*z0+b*z2+c*z1);
  my(v=liftall((x-h)*(x-a*z1-b*z0-c*z2)*(x-a*z2-b*z1-c*z0)));
  my(t=Mod(Pol(Q[3][2])/Q[3][1],F.pol),P=minpoly(t),s=element(Q[4],F));
  require(doub(c)==a&&poldegree(P)==24&&poldegree(v,z)==0,"orbit");
  require(polresultant(p,v,y)==7^poldegree(v,y)*P^3,"period polynomial");
  require(polyat(F.pol,s)==0&&polyat(lift(s),polyat(lift(s),s))==Mod(x,F.pol)&&s!=Mod(x,F.pol),"sigma order");
  my(B=Mat(vector(24,i,Colrev(lift(t^(i-1)),24))));
  my(w=Polrev(matsolve(B,Colrev(lift(polyat(lift(t),s)),24))));
  require(polyat(w,h)==a*z2+b*z1+c*z0,"sigma orientation");
  s
};

\\ g defines the degree-21 edge field. The cubic cuts out a trace triple.
geometry(F,M,J,R)={
  my(o=nffactor(M,subst(F.pol,x,R))[,1]);
  my(t=nffactor(J,subst(M.pol,x,R))[,1]);
  require(apply(poldegree,o)==[8,8,8]~ && apply(poldegree,t)==[3,6,12]~,"incidence degrees");
  require(poldegree(minpoly(polcoef(o[1],7)))==21,"edge field");
  require(poldegree(minpoly(polcoef(t[1],2)))==14,"vertex field");
  require(#nfroots(J,R^2+7)==2,"quadratic subfield");
  my(ell=4733,X=polrootsmod(M.pol,ell),Y=polrootsmod(J.pol,ell));
  require(isprime(ell)&&#X==21&&#Y==14,"split prime");
  my(coeff=apply(lift,Vec(t[1])));
  require(denominator(coeff,1)%ell,"triple denominator");
  my(U=vector(14,i,select(j->subst(Pol(polyat(coeff,Y[i])),x,X[j])==0,[1..21])));
  require(#Set(U)==14&&vecmin(apply(length,U))==3,"triples");
  require(vector(21,i,sum(j=1,14,if(setsearch(U[j],i),1,0)))==vector(21,j,2),"edge counts");
  t[1]
};

\\ A monic resultant checks all three roots with intersection multiplicities.
linecheck(t,M,J,R,f)={
  my(ab=apply(a->a[2]/a[1],t[2]),line=apply(a->element(a,J),t[3]),Q=apply(a->element(a,M),t[4]));
  my(X=Q[1],Y=Q[2],c=line[1],d=line[2],D=varhigher("D",R));
  require(denominator(ab)%7&&#Q==2&&poldegree(minpoly(X))==21,"abscissa");
  require(Y^2==X^3+ab[1]*X+ab[2],"source point");
  my(W=polyat(lift(X),R),H=polyat(lift(Y),R));
  require((H-c*W-d)%f==0,"line");
  require(polresultant(f,D-W,R)==D^3+ab[1]*D+ab[2]-(c*D+d)^2,"chord");
  Q
};

\\ Sum seven conjugates. On a short cubic the complement on y=h(x)
\\ represents the negative sum. Each reduction strictly lowers the degree.
transfer(E,Q,R,g)={
  my(X=Mod(polyat(lift(Q[1]),R),g),Y=Mod(polyat(lift(Q[2]),R),g));
  my(D=varhigher("D",R),B=Mat(vector(7,j,Colrev(lift(X^(j-1)),7))));
  my(f=D^7-Polrev(matsolve(B,Colrev(lift(X^7),7)),D));
  my(h=Polrev(matsolve(B,Colrev(lift(Y),7)),D));
  require(subst(f,D,X)==0&&subst(h,D,X)==Y,"interpolation");
  while(poldegree(f)>1,
    my(v=D^3+E.a4*D+E.a6-h^2,k=v\f);
    require(k*f==v&&poldegree(k)>0&&poldegree(k)<poldegree(f),"divisor reduction");
    f=k/pollead(k);h=(-h)%f);
  my(P=[-polcoef(f,0),polcoef(h,0)]);
  require(ellisoncurve(E,P),"trace point");
  P
};

\\ Fix a prime by r, then take a uniformizer with eighth power 7v.
place7(F,r)={
  my(P=idealprimedec(F,7));
  require(#P==3&&apply(p->[p.e,p.f],P)==vector(3,i,[8,1]),"shape at seven");
  my(T=select(p->nfeltval(F,r,p)==1,P));
  require(#T==1,"distinguished prime");
  my(p=T[1],m=nfmodprinit(F,p),u=r^8/7,v=lift(lift(nfmodprlift(F,nfmodpr(F,u,m),m))));
  require(v==2,"uniformizer unit");
  my(pi0=r*v/u);
  require(nfeltval(F,pi0^8/(7*v)-1,p)>=7,"normalization");
  [p,m,pi0]
};
sixdigits(F,loc,t)={
  my(p=loc[1],m=loc[2],u=loc[3],d=vector(6));
  require(nfeltval(F,t,p)>=1,"formal depth");
  for(i=1,6,
    t/=u; d[i]=lift(lift(nfmodprlift(F,nfmodpr(F,t,m),m)));
    require(type(d[i])=="t_INT"&&0<=d[i]&&d[i]<7,"residue");
    t-=d[i]);
  require(nfeltval(F,t,p)>=1,"last digit");
  d
};
formal(F,loc,E,P)={
  my(H=ellmul(E,P,8));
  require(#H==2&&H[2]!=0,"nonzero formal multiple");
  my(w=-H[1]/H[2]);
  sixdigits(F,loc,w+2*E.a4*w^5/5)
};
galois(P,s)=apply(t->polyat(lift(t),s),P);
verifyrow(t,F,M,J,R,f,sep,s,loc)={
  my(id=t[1],ab=apply(a->a[2]/a[1],t[2]),E=ellinit(ab));
  my(pair=projective(E),bad=poles(E,id));
  my(Q=linecheck(t,M,J,R,f),P=transfer(E,Q,R,sep),W=apply(a->element(a,F),t[5]));
  my(U=galois(W,s),H=galois(U,s));
  require(ellisoncurve(E,W)&&elladd(E,elladd(E,W,U),H)==[0],"relative point");
  require(ellsub(E,ellmul(E,W,2),H)==P,"division witness");
  require(ellmul(E,W,7)==ellsub(E,ellmul(E,P,2),galois(P,s)),"second division identity");
  my(d=formal(F,loc,E,W),h=formal(F,loc,E,U));
  my(four=lift(Mod(h-2*d,7)/2),two=lift(Mod(4*d-h,7)/2));
  require(four[1]!=0&&two[1..2]==[0,0]&&two[3..5]!=[0,0,0]&&two[6]==0,"digits");
  [id,pair,bad,four,two]
};
verify()={
  my(T=read("witnesses.json"),ids=[9,10,13,14,15,17,18]);
  require(#T==8&&T[1]==1&&apply(t->t[1],T[8])==ids,"schema and labels");
  forstep(i=2,6,4,require(polisirreducible(Pol(T[i])),"edge and period fields"));
  require(polisirreducible(Pol(T[7])),"vertex field");
  my(F=nfinit(Pol(T[2])),M=nfinit(Pol(T[6])),J=nfinit(Pol(T[7])),R=varhigher("R",x));
  require([F.sign,M.sign,J.sign]==[[6,9],[3,9],[0,7]],"field signatures");
  my(s=period(F,T),loc=place7(F,element(T[5],F)),f=geometry(F,M,J,R));
  my(orbits=nffactor(F,subst(M.pol,x,R))[,1]);
  require(apply(poldegree,orbits)==[7,7,7]~,"transfer orbits");
  my(rows=apply(t->verifyrow(t,F,M,J,R,f,orbits[1],s,loc),T[8]));
  my(base=projective(ellinit([1,1,1,0,0])));
  require(#Set(concat([base],apply(t->t[2],rows)))==8,"projective separation");
  [1,base,rows]
};
