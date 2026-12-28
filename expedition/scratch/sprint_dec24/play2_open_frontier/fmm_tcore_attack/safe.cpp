#include<bits/stdc++.h>
using namespace std;
int A[128][16],u[128],r[128],L=12;
long long cnt[9];
bool ok(int n){
 int a[128],sum=0;
 for(int i=0;i<n;i++)sum+=(a[i]=r[i]);
 int slack=L*(n/2)-sum;
 if(slack<0)return false;
 for(int h=1;h<n;h*=2)for(int i=0;i<n;i+=2*h)for(int j=i;j<i+h;j++){
   int v=a[j+h];a[j+h]=a[j]-v;a[j]+=v;
 }
 int lo=0,hi=slack/(n/2);
 for(int j=1;j<n;j++){
   if(a[j]>slack)return false;
   int lb=max(0,(-a[j]-slack+n/2-1)/(n/2)),ub=(slack-a[j])/(n/2);
   if(lb>ub)return false;
   lo+=lb;hi+=ub;
 }
 return lo<=L&&hi>=L;
}
void go(int n){
 cnt[__builtin_ctz(n)]++;
 if(n==128){for(int a=1;a<128;a++)for(int b=a+1;b<128;b++)if(b<(a^b))for(int c=b+1;c<128;c++)if(c<(a^c)&&c<(b^c)&&c<(a^b^c)&&r[a]+r[b]+r[a^b]+r[c]+r[c^a]+r[c^b]+r[c^a^b]>4*L){cnt[7]--;return;} for(int i=1;i<128;i*=2)cerr<<u[i]<<" ";cerr<<endl;return;}
 for(int k=0;k<32;k++){
  int sum=0;
  for(int j=0;j<n;j++){
   int q=u[j+n]=k^u[j],a=A[n+j][q&15];r[n+j]=a+((a^(q>>4))&1);
   sum+=r[n+j]+r[j];
  }
  if(sum<=n*L&&(n<4||ok(n*2)))go(n*2);
 }
}
int main(int argc,char**argv){
 L=atoi(argv[1]);int i=0;
 while(cin>>A[0][0]){
 for(auto&x:A)for(auto&y:x)if(&y!=&A[0][0])cin>>y;
 memset(cnt,0,sizeof(cnt));go(1);cout<<i++<<" "; for(auto v:cnt)cout<<v<<" ";cout<<endl;
 }}
