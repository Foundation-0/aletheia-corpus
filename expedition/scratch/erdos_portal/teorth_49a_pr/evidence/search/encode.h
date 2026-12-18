void encode(int lo=0,int hi=100000000){
 vector<vector<S>> neww(N);
 for(auto [e,z,c,d,b]:C){
  if(b>hi||h[e]<lo)continue;
  if(A.size()>=65000)abort();
  neww[z].push_back(A.size());
  A.push_back({S(e),S(z)});
 }
 cerr<<"included "<<A.size()-base<<"\n";
 FILE* f=fopen("constraints.txt","w");
 long long count=0;
 auto add=[&](int src,int dst,int x,int y,int z){
  if(dst%111==0)dst=11;
  if(!arc(src,dst))return;
  fprintf(f,"%d %d %d %d %d\n",hold[src]?-1:src,hold[dst]?-1:dst,x,y,z);
  count++;
 };
 auto maybe=[&](int i,int j,int k){
  int x=A[i].e,y=A[j].e,z=A[k].e;
  if(!bad[x][y][z])return;
  add(sort3(x/10,y/10,z/10),sort3(x%10,y%10,z%10),i,j,k);
 };
 for(auto &kv:old) {
  if(!arc(kv.first.first,kv.first.second))continue;
  for(auto t:kv.second)add(kv.first.first,kv.first.second,t[0],t[1],t[2]);
 }
 for(int i=base;i<(int)A.size();i++) {
  for(auto p:pairs0[A[i].w])maybe(i,p>>16,p&65535);
  for(int j=base;j<=i;j++){
   int x=A[i].w,y=A[j].w, c=(N-1)^(x|y),f0=x&y;
   int u=c;
   do{
    for(int k:which[u|f0])maybe(i,j,k);
    for(int k:neww[u|f0])if(k<=j&&k<i)maybe(i,j,k);
    if(!u)break;
    u=(u-1)&c;
   }while(1);
  }
 }
 fclose(f);
 ofstream meta("items.txt");
 meta<<base<<" "<<A.size()<<"\n";
 for(auto [e,w]:A)meta<<e<<" "<<w<<" "<<h[e]<<"\n";
 for(int i=0;i<1000;i++)meta<<hold[i]<<" "<<rel[i]<<"\n";
 cerr<<"constraints "<<count<<" at "<<clock()/(double)CLOCKS_PER_SEC<<"\n";
}
