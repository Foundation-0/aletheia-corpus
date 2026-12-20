// for each box, among 4-point sets (any, not nec. containing 0) with each axis having an interior coordinate, report the largest |vol6| values
#include <stdio.h>
#include <stdlib.h>
typedef long long ll; typedef struct{int x,y,z;}Pt;
int main(int argc,char**argv){int M=atoi(argv[1]);
 for(int m1=2;m1<=M;m1++)for(int m2=m1;m2<=M;m2++)for(int m3=m2;m3<=M;m3++){
  ll C=8LL*m1*m2*m3+(ll)(2*m1-1)*(2*m2-1)*(2*m3-1);
  int n=0; Pt*P=malloc(sizeof(Pt)*(2*m1+1)*(2*m2+1)*(2*m3+1));
  for(int x=-m1;x<=m1;x++)for(int y=-m2;y<=m2;y++)for(int z=-m3;z<=m3;z++)P[n++]=(Pt){x,y,z};
  ll cnt[8]={0};
  #pragma omp parallel for schedule(dynamic) reduction(+:cnt[:8])
  for(int i0=0;i0<n;i0++){Pt a=P[i0];
   for(int i1=i0+1;i1<n;i1++){Pt b=P[i1];
    for(int i2=i1+1;i2<n;i2++){Pt c=P[i2];
     ll ux=b.x-a.x,uy=b.y-a.y,uz=b.z-a.z,vx=c.x-a.x,vy=c.y-a.y,vz=c.z-a.z;
     ll nx=uy*vz-uz*vy,ny=uz*vx-ux*vz,nz=ux*vy-uy*vx;
     ll na=nx*a.x+ny*a.y+nz*a.z;
     ll bnd=llabs(nx)*m1+llabs(ny)*m2+llabs(nz)*m3+llabs(na);
     if(bnd<C-1)continue;
     for(int i3=i2+1;i3<n;i3++){Pt d=P[i3];
      ll v=nx*(d.x-a.x)+ny*(d.y-a.y)+nz*(d.z-a.z); if(v<0)v=-v;
      if(v<C-1) continue;
      int ix=(abs(a.x)<m1)||(abs(b.x)<m1)||(abs(c.x)<m1)||(abs(d.x)<m1);
      int iy=(abs(a.y)<m2)||(abs(b.y)<m2)||(abs(c.y)<m2)||(abs(d.y)<m2);
      int iz=(abs(a.z)<m3)||(abs(b.z)<m3)||(abs(c.z)<m3)||(abs(d.z)<m3);
      if(!(ix&&iy&&iz))continue;
      if(v>C) cnt[0]++; else if(v==C) cnt[1]++; else cnt[2]++;
     }}}}
  printf("(%d,%d,%d) C=%lld  >C:%lld  =C:%lld  =C-1:%lld\n",m1,m2,m3,C,cnt[0],cnt[1],cnt[2]); fflush(stdout); free(P);
 }}
