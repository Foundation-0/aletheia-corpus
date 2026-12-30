// Two-block CSS explorer. Build and run from project root, see sweep_notes.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
#include <set>
#include <map>
#include <string>
using namespace std;
using S=__uint128_t;
using U=uint64_t;
using T=array<int,3>;
int lo(S x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
int wt(S x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
S unit(int i){return S(1)<<i;}
struct W{
    S x,y;
    W operator^(W b)const{return {x^b.x,y^b.y};}
    int bit()const{return x?lo(x):90+lo(y);}
    bool nz()const{return x||y;}
};
W marker(int i){return i<90?W{unit(i),0}:W{0,unit(i-90)};}
struct Span{
    W b[180]{};
    int rank=0;
    W rem(W v)const{
        while(v.nz()){
            int j=v.bit();
            if(!b[j].nz())break;
            v=v^b[j];
        }
        return v;
    }
    void add(W v){v=rem(v);if(v.nz()){b[v.bit()]=v;rank++;}}
};
struct Search {
    vector<U> tail2,tail3;
    static unsigned hashword(S v){
        return unsigned((U(v)*0xc6a4a7935bd1e995ULL ^ U(v>>64)*0x9e3779b97f4a7c15ULL)>>36);
    }
    static void mark(vector<U>&t,S v){
        unsigned h=hashword(v);
        t[(h>>6)&(t.size()-1)]|=1ULL<<(h&63);
    }
    static bool absent(vector<U>const&t,S v){
        if(t.empty())return false;
        unsigned h=hashword(v);
        return !(t[(h>>6)&(t.size()-1)]>>(h&63)&1);
    }
    void prepare(int cap){
        if(cap>=7&&size>180){
            tail2.assign(1<<15,0);
            if(cap>=10)tail3.assign(1<<22,0);
            for(int i=0;i<size;i++){
                mark(tail2,sy[i]);
                if(!tail3.empty())mark(tail3,sy[i]);
                for(int j=0;j<i;j++){
                    S s=sy[i]^sy[j];
                    mark(tail2,s);
                    if(!tail3.empty()){
                        mark(tail3,s);
                        for(int k=0;k<j;k++)mark(tail3,s^sy[k]);
                    }
                }
            }
        }
    }
#ifdef PATHS
    int path[32];
    vector<vector<int>> found;
#endif
    int size=0,degree=0;
    int cover[90][32]{},count[90]{};
    bool blocked[450]{};
    S sy[450]{},neighbors[90]{};
    W dat[450]{};
    int used[450]{},limit=0;
    Span stab;
    void append(S s,W d) {
        int i=size++;
        sy[i]=s;dat[i]=d;
        degree=max(degree,wt(s));
        while(s){
            int j=lo(s);s&=s-1;
            cover[j][count[j]++]=i;
            neighbors[j]|=sy[i];
        }
    }
    bool dfs(S s,W d,int r) {
        if(!s){
#ifdef PATHS
            if(stab.rem(d).nz())found.emplace_back(path+r,path+path[31]);
            return false;
#else
            return stab.rem(d).nz();
#endif
        }
        if((r==2&&absent(tail2,s))||(r==3&&absent(tail3,s)))return false;
        if(!r||wt(s)>degree*r)return false;
        int row=lo(s),packing=0;
        for(S t=s;t;){
            int j=lo(t);
            if(++packing>r)return false;
            if(count[j]<count[row])row=j;
            t&=~neighbors[j];
        }
        int save=limit;
        for(int i=0;i<count[row];i++){
            int c=cover[row][i];
            if(blocked[c])continue;
            blocked[c]=true;used[limit++]=c;
#ifdef PATHS
            path[r-1]=c;
#endif
            if(dfs(s^sy[c],d^dat[c],r-1))return true;
        }
        while(limit>save)blocked[used[--limit]]=false;
        return false;
    }
    bool shortLogical(int cap,vector<int> const &orbits,int g) {
        prepare(cap);
        for(int i=0;i<size;i++){
#ifdef PATHS
            path[31]=cap;
            path[cap-1]=i;
#endif
            blocked[i]=true;
            if(orbits[i%g]==i%g && dfs(sy[i],dat[i],cap-1))return true;
        }
        return false;
    }
};
struct Support {T a;vector<S> null;};
struct Family {
    int l,m,t,r,g;
    int mul[90][90]{},inv[90]{};
    bool ab;
    Family(int L,int M,int T,int R):l(L),m(M),t(T),r(R),g(L*M),ab(R==1){
        // Normal form y^v x^u, x^l=y^t, xyx^-1=y^r, y^m=1.
        for(int i=0,s=1;i<g;i++){
            if(i&&i%m==0)s=s*r%m;
            for(int j=0;j<g;j++){
                int u=i/m+j/m;
                int k=u%l*m+((i%m)+s*(j%m)+(u/l)*t)%m;
                mul[i][j]=k;
                if(!k)inv[i]=j;
            }
        }
    }
    int act(int h,int a,bool left)const{return left?mul[a][h]:mul[h][a];}
    vector<S> dependencies(T a,bool left)const{
        S b[90]{},aux[90]{};
        vector<S> basis;
        for(int i=0;i<g;i++){
            S v=0,u=unit(i);
            for(int j:a)if(j>=0)v|=unit(act(i,j,left));
            while(v){
                int j=lo(v);
                if(!b[j]){b[j]=v;aux[j]=u;break;}
                v^=b[j];u^=aux[j];
            }
            if(!v)basis.push_back(u);
        }
        return basis;
    }
    static int common(vector<S> const &a,vector<S> const &b){
        S piv[90]{};
        int dep=0;
        for(auto list:{&a,&b})for(S v:*list){
            while(v){
                int j=lo(v);if(!piv[j]){piv[j]=v;break;}
                v^=piv[j];
            }
            if(!v)dep++;
        }
        return dep;
    }
    bool connected(T a,T b)const{
        int q[90]={},tail=1;
        bool hit[90]={true};
        for(int h=0;h<tail;h++){
            for(int v:a)if(v>0){
                int j=mul[v][q[h]];
                if(!hit[j]){hit[j]=true;q[tail++]=j;}
            }
            for(int v:b)if(v>0){
                int j=mul[q[h]][v];
                if(!hit[j]){hit[j]=true;q[tail++]=j;}
            }
        }
        return tail==g;
    }
    vector<int> symmetry(T a,T b)const{
        vector<int> orbit(g);
        if(ab)return orbit;
        iota(orbit.begin(),orbit.end(),0);
        vector<int> L,R;
        for(int p=0;p<g;p++){
            bool ok=true;
            for(int u:a)if(u>=0&&mul[u][p]!=mul[p][u])ok=false;
            if(ok)L.push_back(p);
            ok=true;
            for(int v:b)if(v>=0&&mul[v][p]!=mul[p][v])ok=false;
            if(ok)R.push_back(p);
        }
        for(int i=0;i<g;i++)if(orbit[i]==i)for(int p:L)for(int q:R)orbit[mul[p][mul[i][q]]]=i;
        return orbit;
    }
    // Term indices (0..2 for A, 3..5 for B), used for both check types.
    int site(int h,int a,bool A,bool X)const{
        return int(A!=X)*g+act(h,X?a:inv[a],A);
    }
    bool shortBound(T a,T b,vector<int> const&orbit,int d,bool X,vector<int> const&order={})const{
        Search f;
        int terms[]={a[0],a[1],a[2],b[0],b[1],b[2]};
        S syn[180]{};
        for(int h=0;h<g;h++){
            W v{};
            for(int j=0;j<6;j++)if(terms[j]>=0){
                int q=site(h,terms[j],j<3,X);
                v=v^marker(q);
                syn[site(h,terms[j],j<3,!X)]|=unit(h);
            }
            f.stab.add(v);
        }
        for(int i=0;i<2*g;i++)f.append(syn[i],marker(i));
        for(int k=2;k+1<(int)order.size();k++)for(int h=0;h<g;h++){
            S s=0;W v{};
            for(int i=0;i<k;i++){
                int j=order[i],q=site(h,terms[j],j<3,X);
                s^=syn[q];v=v^marker(q);
            }
            f.append(s,v);
        }
        return f.shortLogical(d-1,orbit,g);
    }
    T normal(T a,bool left)const{
        T best=a;
        for(int z:a)if(z>=0){
            T v=a;
            for(int &x:v)if(x>=0)x=act(x,inv[z],left);
            sort(v.begin(),v.end());
            best=min(best,v);
        }
        return best;
    }
    bool canonical(T a)const{
        if(ab){
            T tmp=a;
            for(int u=2;u<g;u++){
                for(int i=0;i<3;i++)if(a[i]>=0)tmp[i]=mul[tmp[i]][a[i]];
                if(gcd(g,u)==1&&normal(tmp,true)<a)return false;
            }
        }else{
            for(int i=1;i<g;i++){
                T tmp=a;
                for(int &x:tmp)if(x>=0)x=mul[i][mul[x][inv[i]]];
                if(normal(tmp,true)<a)return false;
            }
        }
        return true;
    }
    vector<Support> catalog(bool binomial,bool left,int need)const{
        vector<Support> out;
        for(int i=binomial?-1:1;i<(binomial?0:g);i++)
        for(int j=max(i,0)+1;j<g;j++){
            T a=binomial?T{-1,0,j}:T{0,i,j};
            if(normal(a,left)!=a)continue;
            auto dep=dependencies(a,left);
            if((int)dep.size()<need)continue;
            if((left||!ab)&&!canonical(a))continue;
            out.push_back({a,dep});
        }
        return out;
    }
    void run(bool five,bool nonabelian,int cap,int seed)const{
        int need=five?2:6;
        auto A=catalog(five,true,need),B=catalog(false,false,need);
        long pairs=0,qualified=0,joined=0,ntrials=0,hits=0;
        mt19937 rng(seed);
        vector<array<int,3>> candidates;
        for(int i=0;i<(int)A.size();i++)for(int j=0;j<(int)B.size();j++){
            auto&a=A[i];auto&b=B[j];pairs++;
            int d=common(a.null,b.null);
            if(d<need)continue;
            qualified++;
            if(!connected(a.a,b.a))continue;
            joined++;
            candidates.push_back({i,j,d});
        }
        if(nonabelian)for(int i=int(candidates.size())-1;i>0;i--)swap(candidates[i],candidates[rng()%(i+1)]);
        for(auto candidate:candidates){
            auto [i,j,d]=candidate;
            auto a=A[i].a,b=B[j].a;
            int k=2*d;
            if(nonabelian){
                T c=a,e=b;
                for(int &v:c)if(v>=0)v=inv[v];
                for(int &v:e)if(v>=0)v=inv[v];
                k=d+common(dependencies(c,true),dependencies(e,false));
                if(k<2*need)continue;
            }
            if(cap&&ntrials>=cap)break;
            ntrials++;
            auto orb=symmetry(a,b);
            if(shortBound(a,b,orb,10,true)||(!ab&&shortBound(a,b,orb,10,false)))continue;
            ++hits;
            cout<<2*g<<","<<k<<","<<(five?5:6)<<","<<l<<","<<m<<","<<t<<","<<r<<","<<a[0]<<","<<a[1]<<","<<a[2]<<","<<b[0]<<","<<b[1]<<","<<b[2]<<endl;
        }
        cerr<<2*g<<","<<(five?5:6)<<","<<l<<","<<m<<","<<t<<","<<r<<","<<A.size()<<","<<B.size()<<","<<pairs<<","<<qualified<<","<<joined<<","<<ntrials<<","<<hits<<"\n";
    }
};
#ifndef LIBRARY
int main(int argc,char**argv){
    if(argc<2)return 2;
    int mode=stoi(argv[1]); // 0: abelian, 1: twists, 2: semidirect.
    cout<<"n,k,w,l,m,t,r,a0,a1,a2,b0,b1,b2\n";
    cerr<<"n,w,l,m,t,r,acount,bcount,pairs,xdefect,connected,tested,dge10\n";
    int seed=17019;
    for(int g=90;g>=48;g--)for(int m=g;m>=2;m--)if(g%m==0){
        int l=g/m;
        for(int r=1;r<m;r++){
            if((mode==2)!=(r!=1))continue;
            int z=1;for(int j=0;j<l;j++)z=z*r%m;
            if(z!=1)continue;
            for(int t=0;t<=(mode==1?min(m-1,2):0);t++){
                if(mode==0&&(m%l!=0))continue;
                if(mode==1&&(!t||l==1||l>m))continue;
                if(mode==2&&l>m)continue;
                Family f(l,m,t,r);
                for(bool five:{true,false})f.run(five,mode==2,mode==2?1024:0,seed++);
            }
        }
    }
}
#endif
