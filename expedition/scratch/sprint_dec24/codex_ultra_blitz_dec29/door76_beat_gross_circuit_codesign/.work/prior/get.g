LoadPackage("smallgrp");
for i in [5,6,7] do
 g:=SmallGroup(90,i);
 ll:=Elements(g);
 Print(i," ",StructureDescription(g),"\n");
 PrintTo(Concatenation("group",String(i),".txt"),List(ll,t->List(ll,y->Position(ll,t*y)-1)));
od;
QUIT;
