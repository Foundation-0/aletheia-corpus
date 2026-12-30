// Two-plane Tanner search. DFS left-right test after Brandes.
// A second check and rotation-system construction use NetworkX.
#include <algorithm>
#include <cstdio>
#include <numeric>
#include <random>
#include <utility>
#include <vector>
using namespace std;
constexpr int V=3072,E=32768;
struct Link{int u,v;};
Link edges[E];
int n,m;
struct Interval {int hi=0, lo=0;};
struct Fork {Interval a,b;};
struct Planarity {
    vector<int> adj[V],out[V];
    int height[V],depth[E],dst[E],lo[E],second[E],below[E];
    Fork stack[E];
    int size;
    void orient(int v,int parent) {
        for (int e:adj[v]){
            int w=edges[e].u ^ edges[e].v ^ v;
            if(e==parent || height[w] >= height[v]) continue;
            dst[e]=w; below[e]=0;
            out[v].push_back(e);
            lo[e]=second[e]=height[v];
            if(height[w]<0){
                height[w]=height[v]+1;
                orient(w,e);
            } else lo[e]=height[w];
            depth[e]=2*lo[e]+int(second[e]<height[v]);
            if(parent){
                if (lo[e]<lo[parent]){
                    second[parent]=min(lo[parent],second[e]);
                    lo[parent]=lo[e];
                } else second[parent]=min(second[parent],lo[e]==lo[parent]?second[e]:lo[e]);
            }
        }
        for(int i=1;i<(int)out[v].size();i++){
            int j=i,e=out[v][i];
            while(j>0&&depth[out[v][j-1]]>depth[e]){
                out[v][j]=out[v][j-1]; j--;
            }
            out[v][j]=e;
        }
    }
    void append(Interval &a,Interval b) {
        if(!b.hi) return;
        if(a.lo) below[a.lo]=b.hi;
        else a.hi=b.hi;
        a.lo=b.lo;
    }
    bool integrate(int marker,int e,int p) {
        Fork f;
        while(size>marker) {
            auto g=stack[--size];
            if(g.a.hi && g.b.hi) return false;
            Interval h=g.a.hi?g.a:g.b;
            if(lo[h.lo]>lo[p]) append(f.b,h);
        }
        auto conflicts=[&](Interval a) {return a.hi && lo[a.hi]>lo[e];};
        while(size) {
            auto g=stack[size-1];
            if(!conflicts(g.a)) swap(g.a,g.b);
            if(!conflicts(g.a)) break;
            if(conflicts(g.b)) return false;
            size--;
            append(f.a,g.a);
            append(f.b,g.b);
        }
        if(f.a.hi || f.b.hi) stack[size++]=f;
        return true;
    }
    void trim(Interval &a,int h){
        while(a.hi&&lo[a.hi]==h) a.hi=below[a.hi];
        if(!a.hi) a.lo=0;
    }
    bool check(int v,int p){
        for (int e:out[v]){
            int w=dst[e], marker=size;
            if (height[w]<height[v]){
                stack[size++]=Fork{{},{e,e}};
            } else if(!check(w,e)) return false;
            if (lo[e]<height[v] && e!=out[v][0] && !integrate(marker,e,p)) return false;
        }
        int h=height[v]-1;
        while(size && min(lo[stack[size-1].a.lo],lo[stack[size-1].b.lo])==h) size--;
        if(size){
            trim(stack[size-1].a,h);trim(stack[size-1].b,h);
        }
        return true;
    }
    bool planar(const vector<int> &color,int plane) {
        for(int i=0;i<n;i++) {adj[i].clear();out[i].clear();height[i]=-1;}
        size=0;lo[0]=n;
        for(int i=1;i<=m;i++) if(color[i]==plane) {
            adj[edges[i].u].push_back(i);
            adj[edges[i].v].push_back(i);
        }
        for(int i=0;i<n;i++) if(height[i]<0) {
            height[i]=0; orient(i,0);
            if(!check(i,0)) return false;
        }
        return true;
    }
} lr;
mt19937 gen;
using Colors=vector<int>;
vector<int> ids;
int best;
Colors answer;
bool update(const Colors &a) {
    int holes=count(a.begin()+1,a.end(),-1);
    if (holes<best) {
        best=holes; answer=a;
        fprintf(stderr,"unassigned=%d\n",best);
    }
    return best==0;
}
bool insert(Colors &a,int e,int color){
    int was=a[e];
    a[e]=color;
    if(lr.planar(a,color)) return true;
    a[e]=was;
    return false;
}
void run(int budget){
    best=m+1;
    ids.resize(m);
    iota(ids.begin(),ids.end(),1);
    for(int trial=0;trial<budget;trial++) {
        shuffle(ids.begin(),ids.end(),gen);
        Colors a(m+1,-1);
        if(trial && trial%8!=0){
            a=answer;
            int removed=1+gen()%(m/10+1);
            for(int j=0;j<removed;j++) a[ids[j]]=-1;
        }
        for(int e:ids) if(a[e]<0){
            int side=gen()%2;
            if(!insert(a,e,side)) insert(a,e,1-side);
        }
        if(update(a)) return;
        int remain=count(a.begin()+1,a.end(),-1);
        for(int step=0;step<3*m;step++){
            shuffle(ids.begin(),ids.end(),gen);
            int e=0;
            if (gen()%5==0) {
                e=ids[0];if(a[e]>=0) insert(a,e,1-a[e]);
                continue;
            }
            for(int x:ids) if(a[x]<0){e=x;break;}
            int side=gen()%2;
            bool moved=false;
            for(int target:{side,1-side}){
                a[e]=target;
                if(lr.planar(a,target)) {remain--;moved=true;break;}
                for(int f:ids) if(f!=e&&a[f]==target){
                    a[f]=-1;
                    if(lr.planar(a,target)) {
                        if(insert(a,f,1-target)) remain--;
                        moved=true; break;
                    }
                    a[f]=target;
                }
                if(moved) break;
                a[e]=-1;
            }
            if(!remain) {update(a); return;}
            if(remain<best) update(a);
        }
    }
}
int main(){
    int seed=0,budget=0;
    while(scanf("%d%d%d%d",&n,&m,&seed,&budget)==4){
        if(n>=V || m>=E || n<1 || m<1) return 2;
        for(int i=1;i<=m;i++) if(scanf("%d%d",&edges[i].u,&edges[i].v)!=2 || min(edges[i].u,edges[i].v)<0 || max(edges[i].u,edges[i].v)>=n) return 2;
        if(!budget) printf("%d\n",lr.planar(Colors(m+1,0),0));
        else{
            gen.seed(seed);
            run(budget);
            for(int i=1;i<=m;i++) printf("%d ",answer[i]);
            printf("\n");
        }
        fflush(stdout);
    }
}
