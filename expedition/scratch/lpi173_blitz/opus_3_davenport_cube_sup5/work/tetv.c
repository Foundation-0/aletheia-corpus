#include <stdio.h>
#include <stdlib.h>
typedef long long ll; typedef struct{int x,y,z;}Pt;
static ll gcdl(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a; }
int main(int argc,char**argv){int m1=atoi(argv[1]),m2=atoi(argv[2]),m3=atoi(argv[3]); ll lo=atoll(argv[4]),hi=atoll(argv[5]);
 int n=0; Pt P[20000]; for(int x=-m1;x<=m1;x++)for(int y=-m2;y<=m2;y++)for(int z=-m3;z<=m3;z++){if(!x&&!y&&!z)continue;P[n++]=(Pt){x,y,z};}
 for(int i0=0;i0<n;i0++){Pt a=P[i0]; if(!(a.x>=0&&a.y>=0&&a.z>=0)) continue; // canonical: vertex... print all with a in octant
 for(int i1=0;i1<n;i1++)for(int i2=i1+1;i2<n;i2++)for(int i3=i2+1;i3<n;i3++){ if(i1==i0||i2==i0||i3==i0)continue; Pt b=P[i1],c=P[i2],d=P[i3];
  #define DET(p,q,r) ((ll)p.x*((ll)q.y*r.z-(ll)q.z*r.y)-(ll)p.y*((ll)q.x*r.z-(ll)q.z*r.x)+(ll)p.z*((ll)q.x*r.y-(ll)q.y*r.x))
  ll Da=DET(b,c,d),Db=-DET(a,c,d),Dc=DET(a,b,d),Dd=-DET(a,b,c); int s=Dd>0?1:-1; if(!Dd)continue;
  if(s*Da<=0||s*Db<=0||s*Dc<=0)continue; ll v=s*(Da+Db+Dc+Dd); if(v<lo||v>hi)continue;
  ll g=gcdl(gcdl(Da,Db),gcdl(Dc,Dd));
  printf("vol=%lld g=%lld (%d,%d,%d)(%d,%d,%d)(%d,%d,%d)(%d,%d,%d) a=%lld,%lld,%lld,%lld\n",v,g,a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z,d.x,d.y,d.z,s*Da,s*Db,s*Dc,s*Dd);}}}
