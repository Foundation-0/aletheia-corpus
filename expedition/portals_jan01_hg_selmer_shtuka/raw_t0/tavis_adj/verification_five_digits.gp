read("points.gp");
E=ellinit([405,486]);A=ellminimalmodel(E);
check(A[1..5]==[1,-1,1,25,1] && A.j==3375/2 && ellap(A,5)==0 && ellglobalred(A)[1]==162,"model");
check(polisirreducible(W),"sextic");
L0=polcompositum(W,x^2-5,1);check(#L0==1,"compositum");
L1=L0[1];L=nfinit(subst(L1[1],x,y));
w=Mod(subst(lift(L1[2]),x,y),L.pol);r=Mod(subst(lift(L1[3]),x,y),L.pol);
check(!subst(W,x,w)&&r^2==5,"basis");
s=-6*w;t=(s^3-810*s-1944)/(6*s);X0=Mod(x,x^2-s*x+t);
check(s^2-4*t==delta(w) && X0^3+405*X0+486,"pair");
check((3*X0^2+405)^2/(4*(X0^3+405*X0+486))-2*X0==s-X0,"duplication");
D=beta(w,r);c=(1-r)/2;
check(D*c^2==beta(w,-r) && !nfeltissquare(L,D),"quartic");
pr=idealprimedec(L,5);check(#pr==2&&vecmin(apply(p->p.e,pr))==6,"places");
ED=ellinit([405*D^2,486*D^3],L);
res(v,p)={for(i=0,4,if(nfeltval(L,v-i,p)>0,return(i)));error("bad residue")};
logrow(Z,p)={
  my(a=4/delta(w),u=a^6/5-1);
  check(nfeltval(L,u,p)>0,"uniformizer");
  my(pi0=a*sum(i=0,5,binomial(-1/6,i)*u^i),g=2*D/pi0^2);
  my(k=if(res(g,p)==4,2,1),v=g/k^2-1);
  check(nfeltval(L,v,p)>0,"unit");
  my(b=pi0*k*sum(i=0,5,binomial(1/2,i)*v^i),h=(Z+162*Z^5/D^2)/b);
  vector(6,i,h/=pi0;my(d=res(h,p));h-=d;d)
};
rows(i,j)={
  my(P=[D*coord(i,w,r),D^2*coord(i+1,w,r)],Q=[D*coord(i,w,-r),D^2*c*coord(i+1,w,-r)]);
  check(ellisoncurve(ED,P)&&ellisoncurve(ED,Q),"point");
  my(T=ellmul(ED,elladd(ED,P,ellmul(ED,Q,j)),6));
  check(#T==2,"zero");
  for(h=1,2,check(nfeltval(L,T[1]/D,pr[h])==-2,"initial degree"));
  apply(p->logrow(-D*T[1]/T[2],p),pr)
};
out=vector(2,i,[rows(2*i-1,-2),rows(2*i-1,2)]);
print(out);
