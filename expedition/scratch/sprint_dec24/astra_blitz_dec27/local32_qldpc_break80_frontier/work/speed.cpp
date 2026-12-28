// Repeat the successful cyclic searches from their integer shift forms.
#include "fast.hpp"
#include <set>
using Point=vector<int>;
struct Edge {int row,block; Point form;};

int main() {
    int cols,rx,rz,edges,freeVars,p,d,limit,seed,unit;
    if (!(cin>>cols>>rx>>rz>>edges>>freeVars>>p>>d>>limit>>seed>>unit))return 1;
    if (p<2 || p>82 || cols<1 || cols>640/p || min(rx,rz)<1 || max(rx,rz)>320/p ||
        edges<1 || edges>8*(rx+rz) || freeVars<1 || freeVars>edges || d<8)return 2;
    vector<Edge> a(edges);
    for(auto& e:a) {
        if(!(cin>>e.row>>e.block) || e.row<0 || e.row>=rx+rz || e.block<0 || e.block>=cols)return 3;
        e.form.resize(freeVars);
        for(int& q:e.form)if(!(cin>>q) || q>10000 || q< -10000)return 4;
    }
    mt19937 rng(seed);
    Point u(freeVars);
    vector<Point> shift(rx+rz,Point(cols,-1));
    set<Point> used;
    long long xnodes=0;int tested=0, passed=0;
    for(int draw=1;draw<=limit;draw++) {
        for(int& q:u)q=rng()%p;
        if(unit==1)u.front()=1;
        // Multiplication by a unit relabels every point of a cyclic block.
        if(freeVars<=5) {
            if(!used.insert(u).second)continue;
            if(unit!=1)for(int h=2;h<p;h++)if(gcd(h,p)==1) {
                Point key=u;
                for(int& v:key)v=v*h%p;
                used.insert(key);
            }
        }
        tested++;
        for(auto& e:a) {
            int dot=inner_product(u.begin(),u.end(),e.form.begin(),0);
            shift[e.row][e.block]=(dot%p+p)%p;
        }
        // Two checks on the same side must not meet twice in this search.
        bool good=true;
        for(int i=0;i<rx+rz;i++)for(int j=i+1;j<(i<rx?rx:rx+rz);j++) {
            __uint128_t seen=0;
            for(int r=0;r<cols;r++)if(shift[i][r]>=0 && shift[j][r]>=0) {
                __uint128_t bit=__uint128_t(1)<<((p+shift[i][r]-shift[j][r])%p);
                if(seen&bit)good=false;
                seen|=bit;
            }
        }
        if(!good)continue;
        if(cols==8)for (int r=0;r<6;r+=3) {
            __uint128_t dd=0;
            for(int l=0;l<8;l++)dd|=__uint128_t(1)<<((shift[r+2][l]-shift[r][l]+p)%p);
            for(int j=0;j<8;j++)for(int k=0;k<8;k++)if(j!=k)
             if(dd>>((shift[r+1][j]-shift[r][j]+shift[r+2][k]-shift[r+1][k]+2*p)%p)&1)good=false;
        }
        if(!good)continue;
        int cycles=0;
        if(cols==8) {
          int diff[3][90]{};
          for(int i=0;i<3;i++) {
            int a[8];
            for(int j=0;j<8;j++)a[j]=(shift[i][j]-shift[(i+1)%3][j]+p)%p;
            for(int j:a)for(int h:a)if(j!=h)diff[i][(j+p-h)%p]++;
          }
          for(int i=1;i<p;i++) {
            int v=diff[0][i]+diff[1][i]+diff[2][i];
            cycles+=v*(v-1);
          }
          cycles/=4;
          if(cycles>unit)continue;
        }
        passed++; if(passed%50==0)cerr<<"testing "<<draw<<" "<<passed<<" "<<xnodes<<endl;
        Code c(p*cols,p*rx);
        c.h[1].resize(p*rz);
        for(auto& e:a) {
            int t=e.row>=rx;
            for(int i=0;i<p;i++)c.h[t][p*(e.row-t*rx)+i].push_back(
                p*e.block+(i+shift[e.row][e.block])%p);
        }
        Sector x(c,0);
        if((d>8 && x.through(6,p)) || (d>10 && x.through(8,p)) || (d>12 && x.through(11,p)) || (d>14 && x.through(13,p)) || (d>16 && x.through(14,p)) || x.through(d-1,p)){xnodes+=x.nodes;continue;}
        Sector z(c,1);
        if(z.through(d-1,p))continue;
        c.check(c.h[0][0].size());
        cout<<draw<<" "<<tested<<" "<<passed<<" "<<dimension(c)<<" "<<cycles;
        for(int j:u)cout<<" "<<j;
        cout<<endl;
        return 0;
    }
    cerr<<"girth8 "<<passed<<endl;return 5;
}
