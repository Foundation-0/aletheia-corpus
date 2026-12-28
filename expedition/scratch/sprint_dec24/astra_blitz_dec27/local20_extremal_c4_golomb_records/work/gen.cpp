#include "opt.h"
int main(){init();initopt();for(int z=130;z<=160;z++){
 ifstream f("sol"+to_string(z));for(int&k:mask)f>>k;
 int ids[162],p=0;for(int i=0;i<162;i++)ids[i]=(mask[i/9]>>(i%9)&1)?-1:p++;
 if(p!=z)throw 7;
 n=z;m=0;for(int i=0;i<n;i++)a[i].reset();
 for(int i=0;i<162;i++)if(ids[i]!=-1){
  int k=i/9;int s=pat[k][mask[k]];
  each(j,X[k][s][i%9])if(j<i%9&&ids[9*k+j]>=0)add(ids[i],ids[9*k+j]);
  if(k<9)for(int j:mate[i])if(ids[j]>=0)add(ids[i],ids[j]);
 }
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((a[i]&a[j]).count()+a[i][j]>1)throw 42;
 ofstream("first"+to_string(z))<<encode()<<endl;
}}
