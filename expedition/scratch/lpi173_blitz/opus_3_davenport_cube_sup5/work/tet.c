// enumerate tetrahedra in box with 0 strictly inside, vol6/g >= thr; histogram of L (and vol6)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
typedef struct { int x, y, z; } Pt;
static ll gcdl(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a; }
#define MAXL 200000
int main(int argc, char**argv){
  int m1=atoi(argv[1]), m2=atoi(argv[2]), m3=atoi(argv[3]); ll thr=atoll(argv[4]);
  int verbose = argc>5 ? atoi(argv[5]) : 0;
  int cap=(2*m1+1)*(2*m2+1)*(2*m3+1); Pt*P=malloc(sizeof(Pt)*cap); int n=0;
  for(int x=-m1;x<=m1;x++)for(int y=-m2;y<=m2;y++)for(int z=-m3;z<=m3;z++){ if(!x&&!y&&!z)continue; P[n++]=(Pt){x,y,z}; }
  static ll cntL[MAXL]; static ll cntV[MAXL];
  ll C3 = 8LL*m1*m2*m3 + (ll)(2*m1-1)*(2*m2-1)*(2*m3-1);
  // ordered by index i0<i1<i2<i3; symmetry: require the lexicographically... just do all with i0<i1<i2<i3 but restrict i0 to have the max-index? Use sign-flip: require P[i0] first octant? Not canonical. Do full enumeration with pruning.
  #pragma omp parallel for schedule(dynamic,1)
  for(int i0=0;i0<n;i0++){
    ll lL[MAXL]; // too big for stack? use heap
  }
  ll *gL = calloc(MAXL,sizeof(ll)), *gV=calloc(MAXL,sizeof(ll));
  #pragma omp parallel
  {
    ll *cL = calloc(MAXL,sizeof(ll)), *cV=calloc(MAXL,sizeof(ll));
    #pragma omp for schedule(dynamic,1)
    for(int i0=0;i0<n;i0++){
      Pt a=P[i0];
      for(int i1=i0+1;i1<n;i1++){
        Pt b=P[i1];
        // bound: vol6 <= |det(b-a, c-a, d-a)|; crude pair bound: |b-a| ... skip
        for(int i2=i1+1;i2<n;i2++){
          Pt c=P[i2];
          ll ux=b.x-a.x, uy=b.y-a.y, uz=b.z-a.z, vx=c.x-a.x, vy=c.y-a.y, vz=c.z-a.z;
          ll nx=uy*vz-uz*vy, ny=uz*vx-ux*vz, nz=ux*vy-uy*vx;
          ll na = nx*a.x+ny*a.y+nz*a.z;
          ll bnd = (nx<0?-nx:nx)*m1 + (ny<0?-ny:ny)*m2 + (nz<0?-nz:nz)*m3 + (na<0?-na:na);
          if(bnd<thr) continue;
          // d_abc = det(a,b,c)
          ll dabc = a.x*(b.y*c.z-b.z*c.y) - a.y*(b.x*c.z-b.z*c.x) + a.z*(b.x*c.y-b.y*c.x);
          if(dabc==0) continue;
          // cross products
          ll bcx=b.y*c.z-b.z*c.y, bcy=b.z*c.x-b.x*c.z, bcz=b.x*c.y-b.y*c.x;
          ll cax=c.y*a.z-c.z*a.y, cay=c.z*a.x-c.x*a.z, caz=c.x*a.y-c.y*a.x;
          ll abx=a.y*b.z-a.z*b.y, aby=a.z*b.x-a.x*b.z, abz=a.x*b.y-a.y*b.x;
          for(int i3=i2+1;i3<n;i3++){
            Pt d=P[i3];
            // coefficients: alpha_a = det(b,c,d), alpha_b = -det(a,c,d)=det(c,a,d)... use: det(b,c,d)a - det(a,c,d) b + det(a,b,d) c - det(a,b,c) d = 0
            ll Da = bcx*d.x+bcy*d.y+bcz*d.z; // det(b,c,d)
            ll Db = cax*d.x+cay*d.y+caz*d.z; // det(c,a,d) = -det(a,c,d)
            ll Dc = abx*d.x+aby*d.y+abz*d.z; // det(a,b,d)
            ll Dd = -dabc;
            int s = Dd>0?1:-1;
            if(s*Da<=0||s*Db<=0||s*Dc<=0) continue;
            ll A=s*Da,B=s*Db,Cc=s*Dc,D=s*Dd; ll vol=A+B+Cc+D;
            if(vol<thr) continue;
            ll g=gcdl(gcdl(A,B),gcdl(Cc,D)); ll L=vol/g;
            if(L>=thr){ cL[L]++; if(verbose && L>=thr) {
              #pragma omp critical
              printf("L=%lld vol=%lld g=%lld v=(%d,%d,%d)(%d,%d,%d)(%d,%d,%d)(%d,%d,%d) a=(%lld,%lld,%lld,%lld)\n",L,vol,g,a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z,d.x,d.y,d.z,A/g,B/g,Cc/g,D/g);
            }}
            cV[vol]++;
          }
        }
      }
    }
    #pragma omp critical
    for(int k=0;k<MAXL;k++){gL[k]+=cL[k];gV[k]+=cV[k];}
  }
  printf("box %d %d %d C3=%lld 16M=%lld thr=%lld\n",m1,m2,m3,C3,16LL*m1*m2*m3,thr);
  printf(" L-values (L:count:C3-L):"); for(ll k=MAXL-1;k>=thr;k--) if(gL[k]) printf(" %lld:%lld:%lld",k,gL[k],C3-k); printf("\n");
  printf(" vol-values (vol:count:C3-vol):"); int shown=0; for(ll k=MAXL-1;k>=thr&&shown<40;k--) if(gV[k]){ printf(" %lld:%lld:%lld",k,gV[k],C3-k); shown++;} printf("\n");
  return 0;
}
