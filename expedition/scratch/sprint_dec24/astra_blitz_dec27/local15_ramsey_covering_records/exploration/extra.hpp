bool extcheck(int x,int y){
 for(int i:{x,y}){
  U m=a[i],seen=0;
  while(m){
   int j=bit(m);m&=m-1;
   U s=a[j]&~f(i);
   if(s&seen)return false;
   seen|=s;
  }
 }
 return true;
}
void change(int i,int j){
 for(int h=0;h<(i/p==j/p&&j-i==p/2&&p%2==0?p/2:p);h++){
  int x=shift(i,h),y=shift(j,h);
  a[x]^=f(y);a[y]^=f(x);
 }
}
int best=5000,rep;
vector<pair<int,int>> add;
void optimize(int lo){
 bool found=false;
 for(int i=0;i<n;i+=p)for(int j=max(i+1,lo-i*n);j<n;j++)if(!(a[i]&f(j))){
  if(j<i+p&&j-i>p/2)continue;
  bool ok=true;
  for(U z=a[i];z;z&=z-1)if(a[bit(z)]&a[j]){ok=false;break;}
  if(!ok)continue;
  change(i,j);
  if(extcheck(i,j)){
   found=true;add.push_back({i,j});
   optimize(i*n+j+1);
   add.pop_back();
  }
  change(i,j);
 }
 if(found)return;
 int score=quality(best);
 if(score<best){
  best=score;cout<<n<<" "<<rep<<" checked "<<checked<<" best "<<best<<"  ";
  for(auto t:tri)cout<<" "<<t[0]<<","<<t[1]<<","<<t[2];
  for(auto [i,j]:add)cout<<" "<<i<<","<<j;
  cout<<endl;
  if(!best)exit(0);
 }
}
