#define main oldmain
#include "ext.cpp"
#undef main
int main(){
 init();mt19937_64 rng(945);
 vector<U>v;vector<int>t,w;vector<int>inc[64];
 auto add=[&](U x,int a,int b0){for(U y=x;y;y&=y-1)inc[pos(y)].push_back(v.size());v.push_back(x);t.push_back(a);w.push_back(b0);};
 for(auto m:C[0][4])add(m,4,10);
 for(auto m:C[1][5])add(m,-1,3);
 for(auto m:J[1][6])add(m,-1,1);
 int best=INT_MAX;
 for(int iter=0;iter<200;iter++){
 U a=rng();vector<int>z(v.size());int s=0;
 for(int i=0;i<(int)v.size();i++)s+=w[i]*(t[i]==4?(z[i]=pop(a&v[i]))>=4:(z[i]=pop(a&v[i]))==0);
 for(int p=0;p<15000;p++){
 int i=rng()%64;int d=a&b(i)?-1:1;
 int ds=0;
 for(int j:inc[i])ds+=t[j]==4?10*((z[j]+d>=4)-(z[j]>=4)):w[j]*((z[j]+d==0)-(z[j]==0));
 if(ds<=0||rng()/18446744073709551616.<exp(-ds/(20.-19.*p/15000))){
 a^=b(i);for(int j:inc[i])z[j]+=d;s+=ds;
 if(s<best){best=s;cout<<s<<" "<<pop(a)<<" "<<hex<<a<<dec<<endl;if(!s)return 0;}
 }
 }
 }
}
