\\ Conductor 162, residual degree one and three.
\\ Replay with gp -fq -s 512M finite.gp
\\ Each principalization is checked as an equality of integral ideals.
\\ Candidate class groups and the indices of candidate units are not trusted.
default(nbthreads,1);
need(t,msg)=if(!t,error(msg));
{
  my(e=ellinit([1,-1,1,25,1]),a=-e.c4/48,b=-e.c6/864);
  need(e.disc==-2*3^12&&ellap(e,5)==0&&e.j==3375/2,"model");
  my(psi=elldivpol(e,5,x),c=4*x^3+e.b2*x^2+2*e.b4*x+e.b6);
  my(p1=polresultant(psi,c-y^2,x));
  need(poldegree(p1)==24&&polisirreducible(p1),"point polynomial");
  my(r=(t^3-2*a*t-4*b)/(6*t),g=numerator(5*r^2-t^2*r-2*a*r+a^2-4*b*t));
  need(poldegree(g)==6&&polisirreducible(g),"line polynomial");
  my(sm=Mod(t,g),tm=subst(r,t,sm),lin=x^2-sm*x+tm,v=Mod(x,lin),v2=sm-v);
  my(f=v^3+a*v+b,f2=v2^3+a*v2+b,yy=-f+(3*v^2+a)*(2*v-sm)/2);
  need(yy^2==f*f2&&f!=0&&v!=v2,"ordinate product");
  need((v^2-a)^2-8*b*v==4*v2*f,"doubling");
  my(aa=lift(f+f2),bb=lift((f2-f+4*yy)^2));
  need(poldegree(aa,x)<=0&&poldegree(bb,x)<=0,"invariance");
  my(tr=lift(aa),cross=lift(bb));
  my(p3=polcoef(polresultant(g,y^4+5*tr*y^2+(25*tr^2-5*cross)/4,t),0,x));
  need(poldegree(p3)==24&&polisirreducible(p3),"resolvent polynomial");
  need(sum(i=0,178,(167/2)^i/i!)>2^16*3^32*5^23&&(401/100)*(167/2)^2<28000,"coverage");
  my(out=List());
  forstep(j=1,3,2,
    my(pol=if(j==1,p1,p3),red=polredbest(pol,1),nf=nfinit(red[1]),z=red[2]);
    need(subst(pol,y,z)==0&&poldegree(nf.pol)==24,"embedding");
    if(j==1,
      my(gx=gcd(psi,c-z^2));
      need(poldegree(gx)==1,"torsion field");
      my(px=-polcoef(gx,0)/polcoef(gx,1),py=(z-e.a1*px-e.a3)/2);
      need(ellisoncurve(e,[px,py])&&ellmul(e,[px,py],5)==[0],"torsion coordinates"));
    need(nf.sign==[4,10]&&nf.disc==2^16*3^32*5^23,"field invariants");
    my(bnf=bnfinit(nf,1),count=0);
    forprime(l=2,28000,
      my(pr=idealprimedec(nf,l));
      for(i=1,#pr,
        if(l^pr[i].f>28000,next());
        my(I0=idealpow(nf,pr[i],6),w=bnfisprincipal(bnf,I0,1));
        need(!w[1]&&idealhnf(nf,w[2])==I0,"principal sixth power");
        count++));
    my(pp=idealprimedec(nf,5));
    need(#pp==1&&pp[1].e==24&&pp[1].f==1,"tame place");
    my(pi=nfbasistoalg(nf,pp[1].gen[2]));
    my(B=Mod(matconcat(vector(24,i,nfalgtobasis(nf,pi^(i-1)))),5));
    need(matrank(B)==24&&nfeltval(nf,pi,pp[1])==1,"uniformizer basis");
    my(M=matrix(20,13));
    need(#bnf.fu==13,"unit count");
    for(i=1,13,
      my(u=bnf.fu[i],col=nfalgtobasis(nf,u));
      need(abs(norm(u))==1&&denominator(col)==1,"integral unit");
      my(varr=Polrev(lift(B^(-1)*Mod(col,5))),d=Mod(deriv(varr),5));
      my(w=lift(lift(Mod(d,x^20)/Mod(Mod(varr,5),x^20))));
      M[,i]=Colrev(w,20));
    need(matrank(Mod(M,5))==13,"unit logarithmic derivatives");
    my(st=idealstar(nf,5,1,5),L=matconcat(apply(u->ideallog(nf,u,st),bnf.fu)));
    need(matrank(Mod(L,5))==13,"unit reduction replay");
    listput(out,[j,24,nf.sign,nf.disc,28000,count,6,24,matrank(Mod(M,5)),matrank(Mod(L,5))]));
  need(out[1][6]==3070&&out[2][6]==3116,"prime count");
  print(Vec(out));
}
