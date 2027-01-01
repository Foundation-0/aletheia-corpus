# GAP3/CHEVIE. The E7 nontrivial-central-character calculation.
RequirePackage("chevie");
U:=UnipotentClasses(CoxeterGroup("E",7,"sc"));;
L:=U.springerSeries[2].locsys;;
T:=CharTable(CoxeterGroup("F",4));;
Print("classes ",T.classnames{[1,7,4]},"\n");
if T.classnames{[7,4]}<>["~A2","A2"] then Error("wrong F4 classes"); fi;
for i in [1,17] do
 name:=U.classes[L[i][1]].name;
 v:=T.irreducibles[i]{[1,7,4]};
 Print("row ",i," ",name," ",v,"\n");
 if i=1 and (v<>[1,1,1] or name<>"E_7") then Error("wrong regular row"); fi;
 if i=17 and (v<>[4,1,1] or name<>"E_7(a_2)") then Error("wrong a2 row"); fi;
od;
Print("ALL TESTS PASSED\n");
quit;
