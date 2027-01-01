# GAP3 + CHEVIE. See README.md for version and replay command.
RequirePackage("chevie");

HigherCheck := function(ok, what)
  if not ok then Error(what); fi;
end;;

# Monomial exponents in x0,...,x_{e-1}, followed by the coefficient.
HigherMon := function(v, names)
  local m, a, i;
  if IsCyc(v) then return [0*[1..Length(names)],v]; fi;
  HigherCheck(Length(v.elm)=1,"not a monomial");
  m:=v.elm[1]; a:=0*[1..Length(names)];
  for i in [1..Length(m.elm)] do
    a[Position(names,m.elm[i])]:=m.coeff[i];
  od;
  HigherCheck(Sum(a)=0,"nonzero sum of exponents");
  return [a,v.coeff[1]];
end;;

# Each factor contributes its exponent vector, degree and value at x=1.
HigherSchur := function(s, names)
  local lead, factors, r, m;
  lead:=HigherMon(s.factor,names);
  factors:=[];
  for r in s.vcyc do
    m:=HigherMon(r.monomial,names);
    HigherCheck(m[2]*ComplexConjugate(m[2])=1 and IsCycInt(m[2]),
                "non-unit cyclotomic argument");
    Add(factors,[m[1],Degree(r.pol),Value(r.pol,m[2])]);
  od;
  return [lead[1],lead[2],factors];
end;;

HigherPrimitive := function(a)
  local b;
  b:=a*Lcm(List(a,Denominator));
  HigherCheck(b<>0*b,"zero monomial");
  if First(b,x->x<>0)<0 then b:=-b; fi;
  return b/Gcd(List(b,AbsInt));
end;;

# Unit Schur elements give singletons. Otherwise use the two extremes of
# the Laurent polynomial, with two conjugate pairs singled out for G34.
HigherKey := function(s,v,i,n)
  local lo, hi, c, f, b;
  lo:=s[1]*v; hi:=lo; c:=s[2];
  for f in s[3] do
    b:=f[1]*v;
    if b=0 then c:=c*f[3];
    elif b<0 then lo:=lo+f[2]*b;
    else hi:=hi+f[2]*b;
    fi;
  od;
  HigherCheck(c<>0 and IsCycInt(c),"bad specialized scalar");
  if IsCycInt(1/c) then return [1,i]; fi;
  if n=34 and i in [134..137] then
    HigherCheck(IsCycInt(c/ER(-3)) and IsCycInt(ER(-3)/c),"bad different");
    return [2,i mod 2];
  fi;
  return [3,lo,hi];
end;;

# A stored edge [A,B,d,m] has m=<B,A Psi^d(V*)>.
HigherEdges := function(T,U,mu,e)
  local X,N,R,rest,i,j,d,k,p,P,Y,edge,pr,a,unlinked;
  X:=T.irreducibles; N:=Length(X); R:=[1..N]; P:=[]; edge:=[];
  rest:=Filtered(Combinations(R,2),pr->e=3 or mu[pr[1]]=mu[pr[2]]);
  for d in [1..10] do
    p:=0*T.classes;
    if d<Length(U) then p:=(-1)^(d-1)*d*U[d+1]; fi;
    for k in [1..Minimum(d-1,Length(U)-1)] do
      p:=p+(-1)^(k-1)*List(R,j->U[k+1][j]*P[d-k][j]);
    od;
    Add(P,p);
    Y:=List(X,x->List(R,j->x[j]*p[j]*T.classes[j]));
    unlinked:=[];
    for pr in rest do
      i:=pr[1]; j:=pr[2];
      a:=Y[i]*ComplexConjugate(X[j])/T.size;
      if a<>0 then Add(edge,[i,j,d,a]);
      else
        a:=Y[j]*ComplexConjugate(X[i])/T.size;
        if a<>0 then Add(edge,[j,i,d,a]); else Add(unlinked,pr); fi;
      fi;
    od;
    rest:=unlinked;
  od;
  HigherCheck(ForAll(edge,x->IsInt(x[4])),"Adams multiplicity");
  return edge;
end;;

# Export the input *before* grouping labels by Schur extremes.
# Character and Schur values index the table of cyclotomic integers.
HigherInputs := function(n,T,ext,ref,S)
  local X,C,m,idx,rat,rows,data;
  X:=T.irreducibles;
  C:=Set(Concatenation(Flat(X),List(S,s->s[2]),
                     Concatenation(List(S,s->List(s[3],f->f[3])))));
  m:=Lcm(List(C,NofCyc));
  HigherCheck(ForAll(C,IsCycInt),"non-integral cyclotomic entry");
  idx:=x->Position(C,x);
  rat:=v->List(v,x->[Numerator(x),Denominator(x)]);
  rows:=List(S,s->[rat(s[1]),idx(s[2]),List(s[3],f->[rat(f[1]),f[2],idx(f[3])])]);
  data:=[m,List(C,x->CoeffsCyc(x,m)),T.classes,ext,ref,List(X,x->List(x,idx)),rows];
  PrintTo(Concatenation("G",String(n),".data"),FormatGAP(data),"\n");
end;;

HigherTest := function(n)
  local W,T,X,N,R,i,j,k,t,e,ref,V,U,mu,z,par,H,names,S,
        walls,w,v,eu,edges,link,c,a,b,forest,components,masks,d,
        normal,sizes,report;
  W:=ComplexReflectionGroup(n); T:=CharTable(W);
  X:=T.irreducibles; N:=Length(X); R:=[1..N];
  V:=X{ChevieCharInfo(W).extRefl}; U:=ComplexConjugate(V);
  HigherCheck(Sum(T.classes)=T.size and T.size=Size(W),"order");
  HigherCheck(List(X,x->List(R,j->x[j]*T.classes[j]))*
              TransposedMat(ComplexConjugate(X))=T.size*IdentityMat(N),
              "character orthogonality");
  if n=32 then e:=3; else e:=2; fi;
  HigherCheck(Set(W.orbitRepresentative)=[1] and
              Set(W.EigenvaluesGeneratingReflections)=[1/e],"orbits");
  z:=E(e); ref:=[1];
  for k in [1..e-1] do
    t:=Filtered(R,i->T.orders[i]=e and V[2][i]=W.rank-1+z^k);
    HigherCheck(Length(t)=1,"reflection column");
    Add(ref,t[1]);
  od;
  mu:=List(X,x->List([0..e-1],j->
            Sum([0..e-1],k->z^(-j*k)*x[ref[k+1]])/e));
  HigherCheck(ForAll(mu,m->ForAll(m,a->IsInt(a) and a>=0)),"multiplicities");
  mu:=List(mu,m->m/Sum(m));
  edges:=HigherEdges(T,U,mu,e);
  names:=List([0..e-1],i->Concatenation("x",String(i)));
  par:=List([0..e-1],i->z^i*Mvp(names[i+1]));
  H:=Hecke(W,[par]);
  S:=List(FactorizedSchurElements(H),s->HigherSchur(s,names));
  HigherInputs(n,T,ChevieCharInfo(W).extRefl,ref,S);
  HigherCheck(Length(S)=N and ForAll(R,i->S[i][2]*
      Product(S[i][3],f->f[3])*X[i][1]=T.size),"Schur specialization");
  walls:=Set(Concatenation(List(S,s->List(s[3],f->HigherPrimitive(f[1])))));
  if n=32 then HigherCheck(Length(walls)=30,"number of walls");
  else HigherCheck(walls=[[1,-1]],"single wall"); fi;
  if n=34 then
    HigherCheck(Field(Flat(X))=CF(3),"character field");
    HigherCheck(List([134..137],i->S[i][2])=
        [(3-ER(-3))/2,(3-ER(-3))/2,(3+ER(-3))/2,(3+ER(-3))/2],
        "Schur constants");
    HigherCheck(ComplexConjugate(X[134])=X[136] and
                ComplexConjugate(X[135])=X[137],"conjugate pairs");
  fi;
  report:=[];
  for w in Concatenation([0*walls[1]],Filtered(walls,L->e=3)) do
    if e=2 then v:=[0,1];
    elif w=0*w then v:=[0,1,10000];
    else v:=[0,w[3],-w[2]];
    fi;
    HigherCheck(ForAll(walls,x->(x*v=0)=(x=w)),"representative");
    if w=0*w then eu:=mu;
    else eu:=List(mu,m->m*v);
    fi;
    c:=ShallowCopy(R); forest:=[]; d:=0;
    for link in edges do
      i:=link[1]; j:=link[2]; a:=c[i]; b:=c[j];
      if a<>b and eu[i]=eu[j] then
        for k in R do if c[k]=b then c[k]:=a; fi; od;
        Add(forest,link); d:=link[3];
      fi;
    od;
    components:=CollectBy(R,i->c[i]);
    masks:=CollectBy(R,i->HigherKey(S[i],v,i,n));
    HigherCheck(ForAll(masks,L->Length(Set(c{L}))=1),"refinement failed");
    if n=32 and w=0*w then
      # Every nonsingleton part of this bound has size two or three.
      # A hypothetical singleton would make every ordinary value divided
      # by the constant factor of the generic Schur element integral.
      HigherCheck(ForAll(masks,L->Length(L)=1 or (Length(L)<=3 and
        ForAll(L,i->ForAny(X[i],x->not IsCycInt(x/S[i][2]))))),
        "generic singleton obstruction");
      HigherCheck(IsCycInt(1/S[49][2]) and [61,49,1,1] in forest and
        [49,64,1,1] in forest and mu[49]=[1/2,1/4,1/4],
        "generic strictness witness");
    fi;
    normal:=List(w,AbsInt); Sort(normal);
    sizes:=[n,N,normal,Length(Set(eu)),Length(components),Length(masks),d];
    Print(FormatGAP(sizes),"\n");
    Add(report,[w,v,components,masks,forest]);
  od;
  PrintTo(Concatenation("G",String(n),".out"),FormatGAP(report),"\n");
end;;

for n in [29..37] do
  HigherTest(n);
  if n=37 then Print("All refinement checks passed.\n"); fi;
od;
quit;
