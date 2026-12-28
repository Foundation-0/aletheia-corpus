LoadPackage("smallgrp");;
for n in [48,54,40,36,45,56,50,52,44,39,46,38,42,32,24,27,18,20,12,16,28,14,26,30,9,8,10] do
 for i in [1..NumberSmallGroups(n)] do
  G:=SmallGroup(n,i);;
  e:=AsList(G);;
  if e[1]<>One(G) then Error("bad");fi;
  Print(n," ",i,"\n");
  for x in e do
   for y in e do Print(Position(e,x*y)-1," ");od; Print("\n");
  od;
 od;
od;
QUIT;
