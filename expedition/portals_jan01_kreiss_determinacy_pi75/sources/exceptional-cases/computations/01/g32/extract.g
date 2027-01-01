# Run under GAP3 with CHEVIE, then run export_data.py in this directory.
# For g32-test.json the companion script needs ../higher/G32.out.
RequirePackage("chevie");
ExportG32:=function()
  local W,T,B,M,pair,matrix,vals,params;
  W:=ComplexReflectionGroup(32);
  T:=CharTable(W);
  B:=W.roots{[1..4]};
  M:=List(W.matgens,x->B*x*B^-1);
  pair:=function(x)
    local c,r;
    c:=CoeffsCyc(x,3);
    r:=[c[1]-c[3],c[2]-c[3]];
    if not ForAll(r,IsInt) or r[1]+r[2]*E(3)<>x then Error("bad entry"); fi;
    return r;
  end;
  matrix:=A->List(A,row->List(row,pair));
  vals:=List(T.classtext,w->TraceMat(Product(Concatenation([IdentityMat(4)],M{w}))));
  if vals<>T.irreducibles[9] then Error("matrix orientation"); fi;
  params:=List(ChevieCharInfo(W).charparams,x->x[1]);
  PrintTo("g32.raw",FormatGAP([List(M,matrix),T.classtext,T.classes,
                               matrix(T.irreducibles),params]),"\n");
end;;
ExportG32();
quit;
