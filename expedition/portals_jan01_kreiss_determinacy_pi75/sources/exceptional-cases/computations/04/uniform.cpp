// Direct finite verification of the two-face theorem, C++17.
// All cases. No external input, hints, SAT library or proof stream.
// Compile with assertions enabled. Use ranks 2,4,6,7,8 (G2,F4,E6,E7,E8).
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
ofstream results;
using Vector=array<int,8>;
int n;
Vector basis(int i){ Vector v{}; v[i]=1; return v; }
int pairwith(Vector a,Vector b){ return inner_product(a.begin(),a.end(),b.begin(),0); }
Vector plusv(Vector a,Vector b,int m=1){
    for(int j=0;j<8;j++)a[j]+=m*b[j];
    return a;
}
Vector C[8]; // row i, column j = <simple coroot i, simple root j>
int lengths[8]={1,1,1,1,1,1,1,1}; // squared lengths up to a common factor
int label(Vector a,int i){return pairwith(a,C[i]);}
Vector fliproot(Vector a,int i){a[i]-=label(a,i);return a;}
Vector flipnormal(Vector a,int i){return plusv(a,C[i],-a[i]);}
vector<Vector> roots,normals;
int H;
using Triple=array<int,3>;
vector<Triple> triples;
int neg(int r){return (r+H)%(2*H);}
int T(int r){return r<H?r+1:-(neg(r)+1);}
int X(int w,int r){return 1+H+w*4*H+r;}
int L(int w,int r){return X(w,r)+2*H;}

// Start with simple roots and fundamental coweights. Use both directions
// of every reflection. Keep all roots and record every additive relation.
void data(){
    for(int i=0;i<n;i++)C[i][i]=2;
    if(n==2){
        C[0][1]=-3;C[1][0]=-1;lengths[1]=3;
    }else if(n==4){
        for(int i=0;i<3;i++)C[i][i+1]=C[i+1][i]=-1;
        C[2][1]=-2;lengths[0]=lengths[1]=2;
    }else{
        for(auto edge: vector<pair<int,int>>{{1,3},{2,4},{3,4},{4,5},{5,6},{6,7},{7,8}})
            if(edge.second<=n)C[edge.first-1][edge.second-1]=C[edge.second-1][edge.first-1]=-1;
    }
    for(bool dual:{false,true}){
        set<Vector> seen;
        vector<Vector> q;
        for(int seed=0;seed<n;seed++){
        if(!seen.insert(basis(seed)).second)continue;
        size_t first=q.size();q.push_back(basis(seed));
        for(size_t k=first;k<q.size();k++)for(int j=0;j<n;j++){
            auto v=dual?flipnormal(q[k],j):fliproot(q[k],j);
            if(seen.insert(v).second)q.push_back(v);
        }
        }
        if(!dual){
            for(auto v:seen)if(v>Vector{}){
                assert(*min_element(v.begin(),v.end())>=0);
                roots.push_back(v);
            }
            H=roots.size();
            for(int i=0;i<H;i++)roots.push_back(plusv({},roots[i],-1));
            assert(set<Vector>(roots.begin(),roots.end())==seen);
        }else normals=move(q);
    }
    for(int i=0;i<2*H;i++)for(int j=0;j<2*H;j++){
        auto v=plusv(roots[i],roots[j]);
        auto it=find(roots.begin(),roots.end(),v);
        if(it!=roots.end())triples.push_back({i,j,int(it-roots.begin())});
    }
}


// Signed facts T, X, L. T is shared across two tangent spaces.
// Fact 0 is permanently true. Only the positive system T is branched on.
struct Row{
    int cap;
    struct Implication{int b,c,d,out;};
    vector<vector<Implication>> after;
    vector<int> stated, known;
    vector<int> test;
    vector<vector<int>> required;
    unsigned long long nodes=0;
    explicit Row(int m):cap(m),after(2*m+1),stated(2*m+1){stated[cap]=1;}
    bool has(int i)const{return stated[cap+i];}
    bool free(int i)const{return !has(i)&&!has(-i);}
    bool take(int i){
        if(has(-i))return false;
        if(!has(i)){stated[cap+i]=1;known.push_back(i);}
        return true;
    }
    void back(size_t m){
        while(known.size()>m){stated[cap+known.back()]=0;known.pop_back();}
    }
    void implies(int out,int a,int b=0,int c=0,int d=0){
        // Fire when all the hypotheses hold. Each can be the last learned.
        for(int i:{out,a,b,c,d})assert(abs(i)<=cap);
        assert(out&&a);
        after[cap+a].push_back({b,c,d,out});
        if(b)after[cap+b].push_back({a,c,d,out});
        if(c)after[cap+c].push_back({a,b,d,out});
        if(d)after[cap+d].push_back({a,b,c,out});
    }
    bool close(size_t m){
        do {
            while(m<known.size()){
                for(auto r:after[cap+known[m++]])
                    if(has(r.b)&&has(r.c)&&has(r.d)&&!take(r.out))return false;
            }
            // Every required set contains at least one true fact.
            for(auto &S:required){
                int choices=0,last=0;
                for(int u:S)if(!has(-u)){++choices;last=u;if(choices==2)break;}
                if(!choices)return false;
                if(choices==1&&!take(last))return false;
            }
        }while(m<known.size());
        return true;
    }
    bool ruledout(){
        ++nodes;
        int best=0;bool changed;
        do{
            changed=false;size_t high=0;
            for(int i:test)if(free(i)){
                size_t m=known.size(),score=1;
                // Test both signs for T, only inclusion for tangent
                // roots. A contradiction under t proves -t in the current row.
                for(int t:{i,-i}){
                    if(t< -H)break;
                    bool ok=take(t)&&close(m);
                    score*=1+known.size()-m;
                    back(m);
                    if(!ok){
                        if(!take(-t)||!close(m))return true;
                        changed=true;break;
                    }
                }
                if(i<=H&&free(i)&&score>high){high=score;best=i;}
            }
            if(!high)best=0;
        }while(changed);
        if(!best)return false; // no proof if a full T survives
        size_t m=known.size();
        for(int t:{best,-best}){
            if(take(t)&&close(m)&&!ruledout())return false;
            back(m);
        }
        return true;
    }
};
unsigned long long maxnodes=0,totalnodes=0;
int total=0,paircount=0,intervals=0,kept=0,meet=0,mids=0;
struct Chord{
    int i,h,r,s,m,l,gap;
    Vector a,b,alpha;
    int lower(Vector D)const{
        Vector R=alpha;
        while(true){
            int j=min_element(D.begin(),D.end())-D.begin();
            if(D[j]>=0)break;
            D=flipnormal(D,j);R=fliproot(R,j);
        }
        int result=0;
        for(int j=0;j<n;j++){
            int k=R[j];
            int ray=k<=0?max(1,(-s*k+l-1)/l):-(r*k/m);
            result+=D[j]*ray;
        }
        return result;
    }
    // Restriction of an arbitrary mod 2 linear form on Q to the facet.
    void span(Row &P,Vector D,int w)const{
        set<vector<int>> escapes;
        for(int t=1;t<(1<<n);t++){
            vector<int> c;
            for(int j=0;j<2*H;j++)if(!pairwith(roots[j],D)){
                int z=0;
                for(int k=0;k<n;k++)if((t>>k)&1)z+=roots[j][k];
                if(z%2!=0)c.push_back(L(w,j));
            }
            if(!c.empty())escapes.insert(c);
        }
        for(auto &c:escapes)P.required.push_back(c);
    }
    // Y = 2(z-x)+alpha is in the tangent semigroup.  Its class modulo
    // two must be in the span of roots with compatible face distances.
    void midpoint(Row &P,int w,int D)const{
        int A=m-2*r, B=2*s-l;
        if(w)swap(A,B);
        if(A<0||B<0)return;
        if(!w)++mids;
        set<vector<int>> required;
        for(int mask=1;mask<(1<<n);mask++){
            Vector lin{};
            for(int t=0;t<n;t++)lin[t]=(mask>>t)&1;
            if(pairwith(lin,alpha)%2==0)continue;
            vector<int> available;
            for(int t=0;t<2*H;t++){
                int e=pairwith(roots[t],a), f=pairwith(roots[t],b);
                if(w)swap(e,f);
                if(0<=e && e<=A && f+D*e>=0 && f<=B+D*max(0,A-e-2)
                   && pairwith(lin,roots[t])%2!=0) available.push_back(L(w,t));
            }
            required.insert(available);
        }
        for(auto &c:required)P.required.push_back(c);
    }
    void verify(int da,int db)const{
        ++total;
        Row P(9*H);
        assert(P.take(T(h)));
        for(int j=0;j<H;j++){
            int d=0;
            for(int k=0;k<n;k++)d+=roots[j][k]*label(alpha,k)*lengths[k];
            if(!d&&!pairwith(a,roots[j])&&!pairwith(b,roots[j]))assert(P.take(T(j)));
        }
        for(auto [u,v,z]:triples){
            if(u<v)P.implies(T(z),T(u),T(v));
            if(z==h)P.implies(-T(v),T(u));
        }
        for(int w=0;w<=1;w++){
            int d=w?db:da;
            vector<bool> can(2*H,true);
            for(int j=0;j<2*H;j++){
                int A=pairwith(a,roots[j]),B=pairwith(b,roots[j]);
                if(w)swap(A,B);
                if(A<0||B< -d||(!A&&B<0)){
                    can[j]=false; assert(P.take(-L(w,j)));
                }
                int x=X(w,j),t=T(j),l=L(w,j);
                P.implies(X(w,neg(j)),-x);
                P.implies(-x,l); P.implies(-l,x);
                P.implies(l,t,-x); P.implies(x,t,-l); P.implies(-t,-x,-l);
            }
            for(auto [u,v,z]:triples){
                if(can[u]&&!can[v]&&!can[neg(v)]&&!can[z]&&!can[neg(z)]){
                    // Both signs of v,z are forbidden. L_u implies T_v=T_z.
                    P.implies(T(z),L(w,u),T(v));P.implies(-T(v),L(w,u),-T(z));
                    P.implies(T(v),L(w,u),T(z));P.implies(-T(z),L(w,u),-T(v));
                    P.implies(-L(w,u),T(v),-T(z));P.implies(-L(w,u),-T(v),T(z));
                }
                if(u<v)P.implies(X(w,z),X(w,u),X(w,v));
                P.implies(-X(w,u),X(w,v),-X(w,z));
                if(can[u]){
                    P.implies(X(w,z),L(w,u),T(v),X(w,v),-L(w,z));
                    if(can[z])P.implies(L(w,z),L(w,u),T(v),X(w,v),-X(w,z));
                }
            }
        }
        span(P,a,0);span(P,b,1);
        midpoint(P,0,da);midpoint(P,1,db);
        for(int j=1;j<=H;j++)P.test.push_back(j);
        for(int w=0;w<=1;w++)for(int j=0;j<2*H;j++)P.test.push_back(L(w,j));
        if(P.close(0)&&!P.ruledout()){
            cerr<<"Survivor "<<kept<<endl;
            exit(1);
        }
        maxnodes=max(maxnodes,P.nodes);totalnodes+=P.nodes;
        results<<i+1;
        for(auto z:{alpha,b})for(int j=0;j<n;++j)results<<'\t'<<z[j];
        results<<'\t'<<r<<'\t'<<m<<'\t'<<s<<'\t'<<l<<'\t'
               <<da<<'\t'<<db<<'\t'<<P.nodes<<'\n';
    }

    void go(){
        for(i=0;i<n;i++)for(h=0;h<H;h++){
            alpha=roots[h]; m=alpha[i]; a=basis(i);
            if(m<2)continue;
            bool dom=true,isequal=true;
            for(int j=0;j<n;j++){
                if(j!=i&&label(alpha,j)<0)dom=false;
                if(j!=i&&label(alpha,j)!=0)isequal=false;
            }
            if(!dom||isequal)continue;
            for(auto d:normals){
                b=d;l=-pairwith(alpha,b);
                if(l<2||plusv(a,b)==Vector{})continue;
                bool good=true;
                for(int j=0;j<n;j++)if(i!=j&&!label(alpha,j)&&b[j]<0)good=false;
                if(!good)continue;
                paircount++;
                set<pair<int,int>> ratios{{1,1},{l,m}};
                for(auto t:roots){
                    int u=-pairwith(t,b),v=pairwith(t,a);
                    if(u>0&&v>0){int g=gcd(u,v);ratios.emplace(u/g,v/g);}
                }
                for(r=1;r<m;r++)for(s=1;s<l;s++){
                    gap=m*s-l*r;
                    if(gap<=0)continue;
                    ++intervals;
                    bool retain=true;
                    int da=gap/m,db=gap/l;
                    for(auto [p,q]:ratios){
                        Vector D=plusv(plusv({},a,p),b,q);
                        int margin=q*s-p*r-lower(D);
                        if(margin<0){retain=false;break;}
                        if(margin<p)da=min(da,margin/q);
                        if(margin<q)db=min(db,margin/p);
                    }
                    if(!retain)continue;
                    if(!da||!db){da=db=0;++meet;}
                    ++kept;
                    verify(da,db);
                }
            }
        }
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    n=stoi(argv[1]);assert(n==2||n==4||(n>=6&&n<=8));
    results.open("rows"+to_string(n)+".tsv");
    results.exceptions(ios_base::badbit|ios_base::failbit);
    results<<"i";
    for(auto prefix:{"alpha","b"})for(int j=1;j<=n;++j)results<<'\t'<<prefix<<j;
    results<<"\tp1\tm1\tp2\tm2\tM_a\tM_b\tnodes\n";
    data();
    Chord test{};
    test.go();
    results.close();
    cout<<(n==2?"G":n==4?"F":"E")<<n<<" roots "<<roots.size()<<" normals "<<normals.size()
        <<" pairs "<<paircount<<" intervals "<<intervals<<" retained "<<kept
        <<" refuted "<<total<<" forced meets "<<meet<<" midpoints "<<mids<<" branch nodes "<<totalnodes
        <<" max "<<maxnodes<<endl;
}
