# GAP3/CHEVIE. Run in a fresh working directory.
RequirePackage("chevie");
W:=CoxeterGroup("E",8);;
T:=CharTable(W);;
I:=T.irreducibles;;
U:=UnipotentClasses(W);;
L:=U.springerSeries[1].locsys;;
# GAP3 with CHEVIE, commit 64365f30757f5374c86511b377d7d98eb15c1e02.
# Run gap -b -q <characters.g
AssertEq:=function(x,y)
 if x<>y then Error("computed ",x," expected ",y); fi;
end;;
Ell:=function(W,T,p)
 local h,D;
 h:=ChevieCharInfo(W).extRefl;
 D:=Sum([1..Length(h)],i->(-1)^(i+1)*T.irreducibles[h[i]]);
 return Filtered([1..Length(D)],i->D[i]<>0 and T.orders[i] mod p=0);
end;;
rws:=[1,3,5,8,10,13,15,18,20,24,29,40,43,45,51,68,70,72,74,77,79,81,84,86,93];;
for i in rws do
 cl:=U.classes[L[i][1]];
 Print("Row ",i,"  ",cl.name,"  ",
   CharTable(cl.Au).irreducibles[L[i][2]],"  ",
   ChevieCharInfo(W).charnames[i],"\n");
od;
e:=Ell(W,T,5);;
Print("Elliptic at 5: ",T.classnames{e},"\n");
v:=List(I,x->x{e});;
AssertEq(v[5],[5,0,0,0,-1,0,0]);
AssertEq(v{[74,15,8,81,18,29,20,45,43,84,13,51]},
 List([-1,1,0,-1,0,0,0,0,0,1,0,-1],a->a*v[5]));
e:=Ell(W,T,3);;
Print("Elliptic at 3: ",T.classnames{e},"\n");
AssertEq(Length(e),20);
v:=List(I,x->x{e});;
AssertEq(v[20]+v[45],-v[1]-v[10]+v[15]+v[24]-v[70]-v[79]);
AssertEq(v[70]+v[86],-v[1]-v[5]-v[8]-2*v[10]-v[18]-v[20]+v[24]
                        -v[29]-v[40]+v[43]-v[74]);
PrintTo("elliptic3.tsv","row");
for j in e do AppendTo("elliptic3.tsv","\t",T.classnames[j]); od;
AppendTo("elliptic3.tsv","\n");
for i in [1,5,8,10,15,18,20,24,29,40,43,45,70,74,79,86] do
 AppendTo("elliptic3.tsv",i);
 for j in e do AppendTo("elliptic3.tsv","\t",I[i][j]); od;
 AppendTo("elliptic3.tsv","\n");
od;
desc:=function(x)
 local s,i;
 s:=[x];
 for i in [1..Length(U.classes)] do
   s:=Union(s,Filtered([1..Length(U.classes)],
     j->Intersection(s,U.orderClasses[j])<>[]));
 od;
 return s;
end;;
AssertEq(List([1..11],i->U.classes[i].name),
 ["E_8","E_8(a_1)","E_8(a_2)","E_8(a_3)","E_7",
  "E_8(a_4)","E_8(b_4)","E_7(a_1)","E_8(a_5)","E_8(b_5)","D_7"]);
AssertEq(Intersection(desc(13),List([1,10,15,24,70,79],i->L[i][1])),[]);
AssertEq(Intersection(desc(10),List([1,5,8,10,18,20,24,29,40,43,74],i->L[i][1])),[12,13]);
AssertEq(Filtered(desc(7),x->11 in desc(x)),[7,9,11]);
AssertEq(Filtered(desc(3),x->6 in desc(x)),[3,4,6]);
D:=ReflectionSubgroup(W,[2..8]);;
R:=CharTable(D);;
f:=FusionConjugacyClasses(D,W);;
ids:=[1,68,5,3,72,10,15,74,8,81,18,29,77];;
AssertEq(Filtered([1..Length(L)],i->11 in desc(L[i][1])),Set(ids));
m:=List(ids,i->T.irreducibles[i]{f}*List(R.centralizers,x->1/x));;
t:=List(ids,i->I[i][Position(T.classnames,"2A2")]);;
AssertEq(m,[1,1,1,0,1,1,1,0,1,1,0,1,1]);
AssertEq(t,[1,2,2,1,4,3,3,-2,5,2,-6,4,10]);
Print("D7 column: ",m,"  ",t,"\n");
D:=ReflectionSubgroup(W,[1..6]);;
R:=CharTable(D);;
e:=Ell(D,R,3);;
Print("E6 local test: ",R.classnames{e},"\n");
f:=FusionConjugacyClasses(D,W){e};;
M:=UnipotentClasses(D);;
for i in [1,4,7,15] do
 j:=M.springerSeries[1].locsys[i];
 cl:=M.classes[j[1]];
 Print(i,"  ",cl.name,"  ",CharTable(cl.Au).irreducibles[j[2]],"\n");
od;
v:=List(I,x->x{f});;
r:=R.irreducibles[1]{e};;
s:=R.irreducibles[4]{e};;
h:=R.irreducibles[7]{e};;
u:=R.irreducibles[15]{e};;
AssertEq([r,s,h,u],[[1,1,1,1,1],[-3,1,-2,0,-1],[6,2,2,0,0],[3,-1,-1,0,1]]);
AssertEq(v[77]+v[8]+v[15],-3*r-u);
AssertEq(v[77]+v[8]+v[10],-3*r-3*s+h-3*u);
# Maximal Levi and second proof at 2.
AssertEq(Filtered(desc(10),x->17 in desc(x)),[10,12,13,15,17]);
for i in [10,12,13,15,17] do
 Print(i,"  ",U.classes[i].name,"  b=",U.classes[i].dimBu,"\n");
od;
branch:=function(D,rws)
 local R,f,C,i,j,k,L,c,DIV;
 R:=CharTable(D); f:=FusionConjugacyClasses(D,W); C:=UnipotentClasses(D);
 DIV:=List(R.centralizers,x->1/x);
 L:=List(rws,i->List(R.irreducibles,y->I[i]{f}*(
   List([1..Length(y)],j->y[j]*DIV[j]))));
 for k in [1..Length(L)] do
   for i in Filtered([1..Length(L[k])],j->L[k][j]<>0) do
     j:=C.springerSeries[1].locsys[i]; c:=C.classes[j[1]];
     Print(rws[k]," -> ",L[k][i]," * ",i,"  ",c.name," b=",c.dimBu,
       "  ",CharTable(c.Au).irreducibles[j[2]],"\n");
   od;
 od;
 return L;
end;;
sub:=function(r,ids)
 return Filtered([1..Length(r)],i->r[i]<>0)=ids and
   ForAll(ids,j->r[j]=1);
end;;
D:=ReflectionSubgroup(W,[1..7]);;
y7:=branch(D,[70,86,93]);;
AssertEq(List(y7,v->v{[14,46,50]}),[[1,0,0],[0,1,0],[0,0,1]]);
AssertEq(sub(y7[1],[7,14]),true);
D:=ReflectionSubgroup(W,[1,2,3,4,5,6,8]);;
y61:=branch(D,[70]);;
AssertEq(sub(y61[1],[7,12,13,14]),true);
Print("ALL TESTS PASSED\n");
quit;
