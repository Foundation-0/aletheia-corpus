#define main probe_main
#include "probe.cpp"
#undef main
int main(){
 vector<Edge> links;
 for(int i=0;i<37;i++)for(int j=0;j<i;j++)if(i-j<=8||i-j>=29||i-j==18||i-j==19)links.push_back({i,j});
 int best=9999;
 for(int r=0;r<60;r++){
  Board g{};
  int energy=0;
  for(auto [i,j]:links){
   int c=pick(3); energy+=g.cost(i,j,c,'s');g.set(i,j,c);
  }
  double T=1.3;
  for(int k=0;k<1000000&&energy;++k,T*=0.9999975){
   auto [i,j]=links[pick(links.size())];int c=g.a[i][j],d=(c+1+pick(2))%3;
   int delta=g.cost(i,j,d,'s')-g.cost(i,j,c,'s');
   if(delta<=0||uint32_t(rnd()) < 4294967296.*exp(-delta/T)){
    energy+=delta;g.set(i,j,d);
    if(energy<best){
     best=energy;
     ofstream out("runs/fixed37.txt");
     for(int x=0;x<37;x++){for(int y=0;y<37;y++)out<<char(x==y?'x':(g.N[0][x]>>y&1?'0':(g.N[1][x]>>y&1?'1':(g.N[2][x]>>y&1?'2':'3'))));out<<'\n';}
    }
   }
  }
  printf("%d residual %d global %d\n",r,energy,best);fflush(stdout);if(!best)return 0;
 }
}
