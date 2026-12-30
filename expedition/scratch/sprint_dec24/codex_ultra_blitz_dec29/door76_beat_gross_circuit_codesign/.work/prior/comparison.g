LoadPackage("smallgrp");
for rec0 in [[5,[6,13],[11,62]],[6,[6,38],[23,72]],[7,[2,24],[27,40]]] do
 g:=SmallGroup(90,rec0[1]);;
 el:=Elements(g);;
 aa:=IdentityMat(90);;bb:=IdentityMat(90);;
 for t in rec0[2] do
   for i in [1..90] do aa[Position(el,el[t]*el[i])][i]:=1;od;
 od;
 for t in rec0[3] do
   for i in [1..90] do bb[Position(el,el[i]*el[t])][i]:=1;od;
 od;
 hx:=TransposedMat(Concatenation(TransposedMat(aa),TransposedMat(bb)));;
 hz:=TransposedMat(Concatenation(bb,aa));;
 h:=Concatenation(hx,hz);;
 Print(rec0[1]," ",TraceMat((h*TransposedMat(h))^3),"\n");
od;
QUIT;
