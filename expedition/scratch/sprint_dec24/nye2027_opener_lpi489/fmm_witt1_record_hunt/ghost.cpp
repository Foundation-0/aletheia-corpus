#define main unused_main
#include "hensel.cpp"
#undef main
// Seek a true mod-4 signing whose balanced integer evaluation is wrong,
// while an elementary integer shear lifted from the same parity is exact.
int main(int argc,char**argv){
 assert(argc==3);
 int n;cin>>n;assert(n>=93&&n<=96);
 vector<I>z(n*75);for(auto &v:z)cin>>v;assert(cin);
 auto test=residual(z);assert(count(test.begin(),test.end(),0)==N);Dice dice{489};
 auto ix=[](int i,int a){return i*75+(a%3)*25;};
 for(int step=0;step<3000000;step++){
  vector<array<int,4>>moves;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int a=0;a<3;a++){
   int q=ix(i,a),r=ix(j,a);
   int s=1;for(int x=0;x<25;x++)if(z[q+x]){s=z[q+x]==z[r+x]?1:-1;break;}
   int x=0;while(x<25&&z[q+x]==s*z[r+x])x++;
   if(x<25)continue;
   moves.push_back({i,j,a,s});moves.push_back({j,i,a,s});
  }
  if(moves.empty())break;
  bool moved=false;int start=dice.draw(moves.size());
  for(int it=0;it<(int)moves.size();it++){
   auto [i,j,a,s]=moves[(it+start)%moves.size()];
   int b=ix(i,a+1),d=ix(j,a+1),c=ix(i,a+2),e=ix(j,a+2);
   for(int q:{-2,2}){
    bool ok=true;int scale=-1;
    for(int x=0;x<25;x++){
     I h=z[b+x]+q*z[d+x],l=z[e+x]-s*q*z[c+x];
     if(abs(h)==2||abs(l)==2){ok=false;break;}
     if(abs(h)==3)scale=b;
     if(abs(l)==3)scale=e;
    }
    if(!ok||scale<0)continue;
    auto v=z;for(int x=0;x<25;x++)v[b+x]+=q*z[d+x],v[e+x]-=s*q*z[c+x];
    auto sign=v;for(auto &k:sign)if(abs(k)==3)k=-k/3;
    auto R=residual(sign);int err=N-count(R.begin(),R.end(),0);
    if(!err)continue;
    for(auto y:R)assert(!(y%4));
    auto chk=residual(v);assert(count(chk.begin(),chk.end(),0)==N);
    cout<<"ghost "<<step<<" pair "<<i<<" "<<j<<" axis "<<a<<" s "<<s<<" q "<<q<<" scale "<<scale<<" err "<<err<<endl;
    ofstream o(argv[2]);o<<"{\"input\":\""<<argv[1]<<"\",\"rank\":"<<n<<",\"seed\":489,\"step\":"<<step<<",\"i\":"<<i<<",\"j\":"<<j<<",\"axis\":"<<a<<",\"s\":"<<s<<",\"q\":"<<q<<",\"scale_offset\":"<<scale<<",\"errors_sign\":"<<err<<",\"before\":";write_scheme(o,z);o<<",\"sign\":";write_scheme(o,sign);o<<",\"integer\":";write_scheme(o,v);o<<"}\n";return 0;
   }
   if(!moved){
    int q=dice.draw(2)?1:-1;bool ok=true;
    for(int x=0;x<25;x++)if(abs(z[b+x]+q*z[d+x])>1||abs(z[e+x]-s*q*z[c+x])>1){ok=false;break;}
    if(!ok)continue;
    for(int x=0;x<25;x++)z[b+x]+=q*z[d+x],z[e+x]-=s*q*z[c+x];
    moved=true;break;
   }
  }
  if(!moved)break;
 }
}
