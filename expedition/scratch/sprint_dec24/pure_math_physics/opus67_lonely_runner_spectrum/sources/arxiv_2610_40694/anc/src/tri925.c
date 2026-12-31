// All primitive triples a<=b<=c (repeats allowed) with a^2+b^2+c^2 <= A2 ; print those with ML in (lo, hi] (fractions).
// Lemma 9.8: ./tri925 24414 1 3 9 25   (expected: 278173 triples, 9 with ML in (1/3, 9/25])
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static ll gcdl(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){ ll A2=atoll(argv[1]); ll lon=atoll(argv[2]), lod=atoll(argv[3]), hin=atoll(argv[4]), hid=atoll(argv[5]);
 ll cnt=0, inr=0;
 for(ll a=1;3*a*a<=A2;a++) for(ll b=a; a*a+2*b*b<=A2; b++) for(ll c=b; a*a+b*b+c*c<=A2; c++){
  if(gcdl(gcdl(a,b),c)!=1) continue; cnt++;
  ll v[3]={a,b,c}; ll bn=0,bd=1;
  for(int i=0;i<3;i++)for(int j=i;j<3;j++){ ll D=v[i]+v[j]; for(ll m=1;2*m<=D;m++){ ll mn=D; for(int k=0;k<3;k++){ ll r=(v[k]*m)%D; if(D-r<r) r=D-r; if(r<mn) mn=r; if(mn*bd<=bn*D) break; } if(mn*bd>bn*D){bn=mn;bd=D;} } }
  ll g=gcdl(bn,bd); bn/=g; bd/=g;
  // in (lo, hi] ?
  if(bn*lod > lon*bd && bn*hid <= hin*bd){ inr++; printf("%lld %lld %lld %lld %lld\n",bn,bd,a,b,c); }
 }
 fprintf(stderr,"primitive triples with |v|^2<=%lld: %lld ; with ML in range: %lld\n",A2,cnt,inr); return 0; }
