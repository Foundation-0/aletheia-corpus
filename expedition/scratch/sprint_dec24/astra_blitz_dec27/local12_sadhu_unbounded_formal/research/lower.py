s=open('focus.cpp').read().replace('V solve(int l,int q,','V solve(int diff,int l,int q,').replace('30*l-5*q-2-2*u+z,Y=2*q+u-2*z','30*l-5*q-2-2*u+z+diff,Y=2*q+u-2*z-diff').replace('3*u+4*z==8','3*u+4*z==8+6*diff').replace('E!=4*n+2*q','E!=4*n+2*q-diff')
s=s[:s.index(' int start=')] + ''' set<pair<int,int>> done;
 for(int diff=1;diff<=5;diff++) for(int i:V{58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,0,1,2,3,4,5,6,7,8,10,14,16,19,20,23,29,30,33,34,42,43,44,45,46,48,49,52,53,55,56,57}){
  auto os=orbits(groups.at(i));cerr<<"group "<<i<<" diff "<<diff<<" covered "<<done.size()<<endl;
  for(auto [a,b]:vector<pair<int,int>>{{1,2},{1,3},{1,4},{1,5},{2,9},{2,10},{2,11},{4,23},{5,28},{5,29}}){
   if(done.count({a,b})||(a>1&&diff>2))continue;
   for(auto [u,z]:vector<pair<int,int>>{{0,0},{1,0},{0,1},{2,0},{1,1},{0,2}}){
    auto sol=solve(diff,a,b,os,u,z,0.04);if(sol.empty())continue;
    cout<<a<<" "<<b;for(auto x:sol)cout<<" "<<x;cout<<endl;done.insert({a,b});break;
   }
  }
 }
}
'''
open('lower.cpp','w').write(s)
