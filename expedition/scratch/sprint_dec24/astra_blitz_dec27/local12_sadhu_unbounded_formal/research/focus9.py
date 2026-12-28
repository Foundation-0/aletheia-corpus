s=open('strong.cpp').read()
s=s.replace('for(int i:V{44,47,48,55,53,52,56,51,45,46,50,42,71,72,73,74,75,16,20,23,26,5,12,22,17,19,4,65,70,40,41,43,49,54,57,76})','for(int i:V{44,48,55,56,52,53,54,51,45,47,75,74,73,72,71,76})')
s=s.replace('if(z==2||u+z>1)continue;', 'if(z||u)continue;')
s=s.replace('check(SCIPsolve(s));V out;', '''for(int j=0;j<int(blocks.size());j++){
  if(card(blocks[j][0])!=5)continue;
  int t=blocks[j][0];
  vector<double> cut;
  for(auto &o:blocks){
    int a=0;for(auto b:o){
      int p=card(b&t);a+=p*(p-1)*(p-2)/6;
    }
    cut.push_back(a);
  }
  Handle c;check(SCIPcreateConsBasicLinear(s,&c,("c"+to_string(t)).c_str(),cut.size(),vars.data(),cut.data(),12,20));
  check(SCIPaddCons(s,c));check(SCIPreleaseCons(s,&c));
 }
 check(SCIPsolve(s));V out;''')
s=s.replace('int used', 'int used')
s=s.replace('0,l,0,1','0,card(blocks[i][0])==5?1:l,0,1')
open('focus9.cpp','w').write(s)
