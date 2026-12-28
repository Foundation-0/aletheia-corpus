s=open('focus.cpp').read().replace('if(u||z)continue;', 'if(z==2||u+z>1)continue;').replace('{{2,5},{2,9},{2,10},{5,28},{8,46}}','{{2,9}}')
s=s.replace('check(SCIPsolve(s));V out;', '''for(int mask=1;mask<1024;mask++)if(card(mask)<=2){
   V used;
   for(auto &o:blocks){
     int z=0;for(int x:o)if((x&mask)==mask){
       if(card(mask)==1)z+=(card(x)-1)*(card(x)-2)/2;
       else z+=card(x)==4?1:card(x)>=5?2:0;
     }
     used.push_back(z);
   }
   if(card(mask)==1){
     Handle v;check(SCIPcreateVarBasic(s,&v,("t"+to_string(mask)).c_str(),0,2,0,1));
     check(SCIPaddVar(s,v)); vars.push_back(v);used.push_back(3);
     for(size_t i=0;i<blocks.size();i++){
       for(int x:blocks[i])if((x&mask)==mask&&card(x)!=4&&card(x)!=5)used[i]-=1;
     }
   }
   vector<double> tmp(used.begin(),used.end());
   Handle c;check(SCIPcreateConsBasicLinear(s,&c,("b"+to_string(mask)).c_str(),tmp.size(),vars.data(),tmp.data(),card(mask)==1?72:0,card(mask)==1?72:10));
   check(SCIPaddCons(s,c));check(SCIPreleaseCons(s,&c));
   if(card(mask)==1){check(SCIPreleaseVar(s,&vars.back()));vars.pop_back();}
 }
 check(SCIPsolve(s));V out;''').replace('0,2,0,1','0,4,0,1')
s=s.replace('for(int i=start;i<end;i++){','for(int i:V{44,47,48,55,53,52,56,51,45,46,50,42,71,72,73,74,75,16,20,23,26,5,12,22,17,19,4,65,70,40,41,43,49,54,57,76}){')
open('strong.cpp','w').write(s)
