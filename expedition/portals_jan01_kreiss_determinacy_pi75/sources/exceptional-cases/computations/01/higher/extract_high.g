# Run GAP3 with CHEVIE followed by export_high.py.
RequirePackage("chevie");
ExtractHigh:=function(n)
  local W,T,B,L,M,m,pair,matrix,vals,ext,params;
  W:=ComplexReflectionGroup(n); T:=CharTable(W);
  if n=31 then L:=[1,2,4,5]; else L:=[1..W.rank]; fi;
  B:=W.roots{L};
  M:=List(W.matgens,x->B*x*B^-1);
  if n in [29,31] then m:=4; else m:=3; fi;
  pair:=function(x)
    local c,r;
    c:=CoeffsCyc(x,m);
    if m=3 then r:=[c[1]-c[3],c[2]-c[3]];
    else r:=[c[1]-c[3],c[2]-c[4]]; fi;
    if not ForAll(r,IsInt) or r[1]+r[2]*E(m)<>x then Error("bad entry"); fi;
    return r;
  end;
  matrix:=A->List(A,row->List(row,pair));
  ext:=ChevieCharInfo(W).extRefl;
  vals:=List(T.classtext,w->TraceMat(Product(Concatenation([IdentityMat(W.rank)],M{w}))));
  if vals<>T.irreducibles[ext[2]] then Error("matrix orientation"); fi;
  if Set(Flat(T.classtext))<>[1..Length(M)] then Error("word indices"); fi;
  params:=List(ChevieCharInfo(W).charparams,x->x[1]);
  PrintTo(Concatenation("g",String(n),".raw"),FormatGAP([List(M,matrix),
    T.classtext,T.classes,matrix(T.irreducibles),params,ext,m,L]),"\n");
  Print(n," ",ext," ",m,"\n");
end;;
for n in [29,31,33,34] do ExtractHigh(n); od;
quit;
