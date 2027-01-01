// Recombine diagonal partition and seed 95-term C3 walks from 93-term walks.
#define main originalMain
#include "cyclic.cpp"
#undef main
int main(int argc,char**argv){
 assert(argc==7);
 string prefix=argv[6];U seed=state=stoull(argv[2]);long L=stol(argv[3]);int M=stoi(argv[4]),k=stoi(argv[5]);
 ifstream f(argv[1]);int dummy;for(int t=0;t<4;t++)f>>dummy;
 unsigned D[3]={};
 for(int t=0;t<3;t++)for(int j=0;j<3;j++)f>>D[t];
 unsigned a=D[(k+1)%3],b=D[(k+2)%3];
 g.diag={D[k],a^b};g.r=0;
 for(int i=0;i<30;i++){
   for(int j=0;j<3;j++)f>>g.x[g.r++];
   g.x[g.r-1]=tr(g.x[g.r-1]);
   for(int j=0;j<6;j++)f>>dummy;
 }
 g.x[g.r++]=a;g.x[g.r++]=a^b;g.x[g.r++]=b;
 g.init();g.check();
 int best=g.rank(); long step=0,plus=0,red=0,last=0,next=M;
 cout<<"source="<<argv[1]<<" seed="<<seed<<" keep="<<k<<" M="<<M<<" initial="<<best<<endl;
 g.dump(prefix+"_r95","keep"+to_string(k),seed,0,M,plus,red);
 while(step-last<L&&best>92){
   step++;
   if(g.n&&g.flip()){
      ++red;next=step+M;
      if(g.rank()<best){
        best=g.rank();last=step;
        cout<<"seed="<<seed<<" step="<<step<<" best="<<best<<" plus="<<plus<<" red="<<red<<endl;
        g.dump(prefix+"_r"+to_string(best),"keep"+to_string(k),seed,step,M,plus,red);
      }
   }
   if(step>=next||!g.n){if(g.r>=186)break;g.plus();plus++;next=step+M;}
 }
 g.check();
 cout<<"seed="<<seed<<" keep="<<k<<" M="<<M<<" total="<<step<<" best="<<best<<" plus="<<plus<<" red="<<red<<endl;
}
