#include "common.hpp"
// Lift a dual circuit from the tensor product of three quotients.
// The quotient annihilates each slice with one constrained vector fixed.
using Planes=array<vector<int>,3>;
struct Chart{
    int space[16],map[16];
    void build(const vector<int>& vectors){
        fill(space,space+16,0);
        for(int x:vectors)while(x){
            int i=countr_zero((unsigned)x);if(space[i])x^=space[i];else{space[i]=x;break;}
        }
        for(int i=15;i>=0;i--){
            if(space[i]){int x=space[i]^(1<<i);map[i]=image(x);}else map[i]=1<<i;
        }
        for(int x:vectors)check(!image(x));
    }
    int image(int x)const{int r=0;MASKBIT(i,x)r^=map[i];return r;}
};
struct Solver {
    static constexpr int L=64;
    struct alignas(64) Row{Word v[L];};
    Row A[4096];int b[4096],pivot[L*64],order[4096];
    vector<int> log[4096];
    Chart Q[3];
    Scheme s=readscheme(47);vector<int> rhs;
    array<vector<Term>,3> pairs;
    vector<vector<int>> delta;
    bool batched=false;
    Word dual[4096],residual=0;
    int mn=4096,mx=0,certs=0;
    Solver(){
        sort(s.begin(),s.end());int values[4096]={};
        for(auto t:s)cells(t,[&](int u){values[u]++;});
        for(int u=0;u<4096;u++){check((values[u]&1)==target(u));if(values[u]&2)rhs.push_back(u);}
    }
    Term image(Term t){for(int a=0;a<3;a++)t[a]=Q[a].image(t[a]);return t;}
    Term unit(int u){return Term{uint16_t(1<<(u>>8)),uint16_t(1<<((u>>4)&15)),uint16_t(1<<(u&15))};}
    // Test J plus all tangent directions of the active product of spans.
    template<class F> void columns(const Planes&active,F add){
        int h=0;
        if(batched){
            for(int k=0;k<3;k++)for(Term t:pairs[k])for(int i=0;i<16;i++){
                t[k]=1<<i;add(t,h++);
            }
        }else derivatives(s,[&](Term t,int){add(t,h++);});
        for(int k=0;k<3;k++){
            int a=(k+1)%3,d=(k+2)%3;
            for(int x:active[a])for(int y:active[d])for(int i=0;i<16;i++){
                Term t;t[a]=x;t[d]=y;t[k]=1<<i;add(t,h++);
            }
        }
    }
    void batch(const vector<Scheme>&G,int l,int r){
        batched=true;delta.clear();rhs.clear();pairs={};
        bitset<256> basis[3][256];bitset<4096> b0;
        set<Term> all;
        for(int j=l;j<r;j++){
            int v[4096]={};for(auto t:G[j]){all.insert(t);cells(t,[&](int u){v[u]++;});}
            bitset<4096> b;
            for(int u=0;u<4096;u++){check((v[u]&1)==target(u));if(v[u]&2)b.set(u);}
            if(j==l){b0=b;for(int u=0;u<4096;u++)if(b[u])rhs.push_back(u);}
            else{auto &d=delta.emplace_back();for(int u=0;u<4096;u++)if(b[u]!=b0[u])d.push_back(u);}
        }
        for(int k=0;k<3;k++)for(auto t:all){
            bitset<256> vec;MASKBIT(i,t[(k+1)%3])MASKBIT(j,t[(k+2)%3])vec.set(i*16+j);
            for(int i=0;i<256;i++)if(vec[i]){
                if(basis[k][i].none()){basis[k][i]=vec;pairs[k].push_back(t);break;}
                vec^=basis[k][i];
            }
        }
    }
    vector<int> solve(const Planes&fixed,const Planes&active={},bool packed=false){
        for(int k=0;k<3;k++)Q[k].build(fixed[k]);
        int n=48*s.size();
        for(int a=0;a<3;a++)n+=16*active[a].size()*active[(a+1)%3].size();
        if(batched){n=delta.size();for(auto &v:pairs)n+=16*v.size();}
        if(n>64*L)return {};
        int W=(n+63)/64;
        memset(A,0,sizeof(A));memset(b,0,sizeof(b));
        for(int u:rhs)cells(image(unit(u)),[&](int i){b[i]^=1;});
        columns(active,[&](Term t,int j){
            cells(image(t),[&](int u){A[u].v[j/64]^=1ull<<(j%64);});
        });
        for(int j=0;j<int(delta.size());j++){
            int h=n-delta.size()+j;
            for(int u:delta[j])cells(image(unit(u)),[&](int i){A[i].v[h/64]^=1ull<<(h%64);});
        }
        int used=0;
        for(int i=0;i<4096;i++){
            int weight=0;for(int w=0;w<W;w++)weight+=popcount(A[i].v[w]);
            if(weight||b[i]||packed){order[used++]=weight*4096+i;log[i].clear();}
        }
        sort(order,order+used);fill(pivot,pivot+n,-1);
        Word lam[4096]={};mt19937_64 random(48947);
        for(int z=0;z<used;z++){
            int i=order[z]%4096;Word *row=A[i].v;
            for(int w=0;w<W;w++)while(row[w]){
                int j=w*64+countr_zero(row[w]);int q=pivot[j];
                if(q<0){pivot[j]=i;goto next;}
                for(int h=w;h<W;h++)row[h]^=A[q].v[h];
                b[i]^=b[q];log[i].push_back(q);
            }
            if(packed){lam[i]=random();continue;}
            if(b[i]){
                bitset<4096> y;y.set(i);
                for(int r=z;r>=0;r--){int u=order[r]%4096;if(y[u])for(int q:log[u])y.flip(q);}
                // Pull back, verify on the original Jacobian, all extra
                // directions, all coordinate slices, and the original carry.
                bitset<4096> lambda;vector<int> support;
                for(int u=0;u<4096;u++){
                    bool v=false;cells(image(unit(u)),[&](int i){v^=y[i];});
                    if(v){lambda.set(u);support.push_back(u);}
                }
                bool ok=false;for(int u:rhs)ok^=lambda[u];check(ok);
                auto test=[&](Term t,int){bool p=false;cells(t,[&](int u){p^=lambda[u];});check(!p);};
                columns(active,test);
                for(auto &d:delta){bool r=false;for(int u:d)r^=lambda[u];check(!r);}
                for(int k=0;k<3;k++)for(int x:fixed[k])for(int a=0;a<16;a++)for(int d=0;d<16;d++){
                    Term t;t[k]=x;t[(k+1)%3]=1<<a;t[(k+2)%3]=1<<d;test(t,0);
                }
                certs++;mn=min(mn,(int)support.size());mx=max(mx,(int)support.size());
                return support;
            }
            next:;
        }
        if(packed){
            for(int z=used-1;z>=0;z--){
                int i=order[z]%4096;for(int j:log[i])lam[j]^=lam[i];
            }
            fill(dual,dual+4096,0);
            for(int i=0;i<4096;i++)cells(image(unit(i)),[&](int u){dual[i]^=lam[u];});
            residual=0;for(int u:rhs)residual^=dual[u];
            auto test=[&](Term t,int){Word x=0;cells(t,[&](int u){x^=dual[u];});check(!x);};
            columns(active,test);
            for(auto &d:delta){Word r=0;for(int u:d)r^=dual[u];check(!r);}
            for(int k=0;k<3;k++)for(int x:fixed[k])for(int a=0;a<16;a++)for(int d=0;d<16;d++){
                Term t;t[k]=x;t[(k+1)%3]=1<<a;t[(k+2)%3]=1<<d;test(t,0);
            }
        }
        return {};
    }
    // Every rejection uses only linear images of original equations. Keeping
    // a survivor invokes an uncompressed fallback or a second projected pass.
    vector<int> scan(Term t,int k){
        vector<int> alive;
        Word Y[15][30],cur[30]={};
        int rows=0,element[15];
        for(int bit=0;bit<16;bit++)if(bit!=countr_zero(t[k])){
            int a=0;element[rows]=1<<bit;
            for(int side=1;side<=2;side++){
                int m=(k+side)%3;
                for(int j=0;j<16;j++)if(j!=countr_zero(t[m])){
                    Term w=t;w[k]=1<<bit;w[m]=1<<j;
                    Word z=0;cells(w,[&](int u){z^=dual[u];});Y[rows][a++]=z;
                }
            }
            check(a==30);rows++;
        }
        int x=0;
        for(int r=1;r<32768;r++){
            int h=countr_zero((unsigned)r);x^=element[h];Word B[64]={};
            for(int j=0;j<30;j++){
                Word w=(cur[j]^=Y[h][j]);
                while(w){int p=countr_zero(w);if(!B[p]){B[p]=w;break;}w^=B[p];}
            }
            Word z=residual;
            while(z&&B[countr_zero(z)])z^=B[countr_zero(z)];
            if(!z)alive.push_back(x);
        }
        return alive;
    }
};
Solver L;
int extra[8]={215,142,184,79,176,236,121,35};
int mix(int x){
    MASKBIT(i,x&255)x^=extra[i]<<8;
    return x;
}
void printcert(const vector<int>&r);
// Cover restricted affine families of split directions by adding the
// derivatives of terms with the split leg replaced by generators.
struct Vary {Term t;int k,freebits,value;};
Vary start(Term t,int k){return Vary{t,k,65535^(t[k]&-t[k]),0};}
// Invertible transvections mix the fifteen independent split directions.
// Omit the pivot of the unsplit vector to represent complements once.
int scramble(Vary v,int value){
    int omit=countr_zero(v.t[v.k]);mt19937 rng(142106);
    for(int step=0;step<96;step++){
        int a=rng()%16,b=rng()%16;
        if(a!=b&&a!=omit&&b!=omit&&((value>>a)&1))value^=1<<b;
    }
    return value;
}
void refine(int i,int j,Vary a,Vary b){
    if((!a.freebits&&!a.value&&j>=0)||(!b.freebits&&!b.value))return;
    auto add=[&](Vary v){
        MASKBIT(h,v.freebits){auto t=v.t;t[v.k]=(j>=0?scramble(v,1<<h):1<<h);L.s.push_back(t);}
        if(v.value){auto t=v.t;t[v.k]=(j>=0?scramble(v,v.value):v.value);L.s.push_back(t);}
    };
    add(a);add(b);auto r=L.solve({});L.s.resize(47);
    if(!r.empty()){
        cout<<"[\"refine\","<<i<<','<<j<<','<<a.k<<','<<b.k<<','<<a.freebits<<','<<a.value<<','<<b.freebits<<','<<b.value<<',';
        printcert(r);return;
    }
    if(!(a.freebits|b.freebits)){
        if(j>=0){a.value=scramble(a,a.value);b.value=scramble(b,b.value);}
        cerr<<"individual candidate "<<i<<" "<<j<<" "<<a.k<<" "<<a.value<<" "<<b.k<<" "<<b.value<<endl;
        cout<<"[\"hit\","<<i<<','<<j<<','<<a.k<<','<<b.k<<','<<a.value<<','<<b.value<<"]\n";return;
    }
    Vary &v=popcount((unsigned)a.freebits)>popcount((unsigned)b.freebits)?a:b;
    int x=v.freebits&-v.freebits;v.freebits^=x;refine(i,j,a,b);v.value^=x;refine(i,j,a,b);
}
void nested(int i,int mode,int free_mask,int constant,ostream&out,int fixed=-1){
    Planes p;
    for(int j=0;j<3;j++)if(j!=mode&&(fixed<0||j==fixed))p[j].push_back(L.s[i][j]);
    MASKBIT(h,free_mask)p[mode].push_back(mix(1<<h));
    if(constant)p[mode].push_back(mix(constant));
    auto r=L.solve(p);
    if(!r.empty()){
        out<<"["<<i<<','<<mode<<','<<fixed<<','<<free_mask<<','<<constant<<',';
        array<int,1024> nibble{};
        for(int v:r)nibble[v/4]|=1<<(v%4);
        out<<'\"';for(int z:nibble)out<<"0123456789abcdef"[z];out<<"\"]\n";return;
    }
    if(fixed<0){
        nested(i,mode,free_mask,constant,out,(mode+1)%3);
        nested(i,mode,free_mask,constant,out,(mode+2)%3);return;
    }
    if(!free_mask){
        auto t=L.s[i];int x=mix(constant);if(!x||x==t[mode])return;
        t[mode]=x;refine(i,-1,{L.s[i],mode,0,x},start(t,3-mode-fixed));return;
    }
    int x=free_mask&-free_mask;
    nested(i,mode,free_mask^x,constant,out,fixed);
    nested(i,mode,free_mask^x,constant|x,out,fixed);
}
void all_nested(){
    constexpr int low=255,high=65535^low;
    for(int i=0;i<47;i++)for(int k=0;k<3;k++){
        for(int x=high;x;x=(x-1)&high)nested(i,k,low,x,cout);
        // Zero high part is handled explicitly, including after fallback.
        nested(i,k,low,0,cout);
        cerr<<i<<" "<<k<<" "<<L.certs<<endl;
    }
}
void printcert(const vector<int>&r){
    array<int,1024> nibble{};
    for(int v:r)nibble[v/4]|=1<<(v%4);
    cout<<'"';for(int z:nibble)cout<<"0123456789abcdef"[z];cout<<"\"]\n";
}
Planes anchors(vector<int> index){
    Planes p;for(int i:index)for(int k=0;k<3;k++)p[k].push_back(L.s[i][k]);return p;
}
void hardpair(int i,int j,int k,int h){
    auto first=[&](int a,int b,int m,int n){
        Planes F;for(int l=0;l<3;l++)if(l!=n)F[l]={L.s[b][l]};
        L.solve(F,{},true);return L.scan(L.s[a],m);
    };
    auto X=first(i,j,k,h),Y=first(j,i,h,k);
    if(Y.size()<X.size()){swap(X,Y);swap(i,j);swap(k,h);}
    cerr<<"hardpair "<<i<<" "<<j<<" "<<k<<" "<<h<<" "<<X.size()<<" "<<Y.size()<<endl;
    cout<<"[\"packed\","<<i<<','<<j<<','<<k<<','<<h<<',';
    numarr(cout,X);cout<<',';numarr(cout,Y);cout<<"]\n";
    for(int x:X){
        Term t=L.s[i];t[k]=x;L.s.push_back(t);L.solve({}, {},true);auto z=L.scan(L.s[j],h);
        L.s.pop_back();
        for(int y:z)if(find(Y.begin(),Y.end(),y)!=Y.end()){
            auto v=L.s[j];v[h]=y;L.s.push_back(t);L.s.push_back(v);auto w=L.solve({});L.s.resize(47);
            if(w.empty()){cerr<<"joint candidate "<<x<<" "<<y<<endl;abort();}
            cout<<"[\"joint\","<<i<<','<<j<<','<<k<<','<<h<<','<<x<<','<<y<<',';printcert(w);
        }
    }
}
void independent(){
    int failed=0;
    for(int i=0;i<47;i++)for(int j=0;j<i;j++){
        auto r=L.solve(anchors({i,j}));
        if(!r.empty()){
            cout<<"["<<i<<','<<j<<",-1,-1,";printcert(r);continue;
        }
        failed++;
        for(int k=0;k<3;k++)for(int h=0;h<3;h++){
            Planes p;
            for(int m=0;m<3;m++){if(m!=k)p[m].push_back(L.s[i][m]);if(m!=h)p[m].push_back(L.s[j][m]);}
            r=L.solve(p);
            if(r.empty()){hardpair(i,j,k,h);continue;}
            cout<<"["<<i<<','<<j<<','<<k<<','<<h<<',';printcert(r);
        }
    }
    cerr<<"pairs needing split by mode "<<failed<<endl;
}
void blockrefine(int id,int lo,Vary v){
    if(!v.freebits&&!v.value)return;
    MASKBIT(h,v.freebits){auto t=v.t;t[v.k]=scramble(v,1<<h);L.s.push_back(t);}
    if(v.value){auto t=v.t;t[v.k]=v.value;L.s.push_back(t);}
    auto r=L.solve({});L.s.resize(48);
    if(!r.empty()){
        cout<<"[\"refine\","<<id<<','<<lo<<',';numarr(cout,v.t);cout<<','<<v.k<<','<<v.freebits<<','<<v.value<<',';
        printcert(r);return;
    }
    if(!v.freebits){
        cerr<<"individual candidate "<<id<<" "<<lo<<" ";numarr(cerr,v.t);cerr<<" "<<v.k<<" "<<v.value<<endl;
        cout<<"[\"hit\","<<id<<','<<lo<<',';numarr(cout,v.t);cout<<','<<v.k<<','<<v.value<<"]\n";return;
    }
    int x=v.freebits&-v.freebits;v.freebits^=x;blockrefine(id,lo,v);v.value^=x;blockrefine(id,lo,v);
}
void verifyblock(int id,const vector<Scheme>&G,int lo,int hi,set<Term> targets){
    if(targets.empty())return;
    L.batch(G,lo,hi);
    set<Term> retry;
    for(auto t:targets){
        Planes E;for(int k=0;k<3;k++)E[k]={t[k]};
        auto r=L.solve(E);
        if(!r.empty()){
            cout<<"["<<id<<','<<lo<<','<<hi<<',';numarr(cout,t);cout<<",-1,";printcert(r);
        }else if(hi-lo>1)retry.insert(t);
        else for(int m=0;m<3;m++){
            auto P=E;P[m].clear();r=L.solve(P);
            if(r.empty()){
                check(L.delta.empty());L.solve({}, {},true);auto z=L.scan(t,m);
                cout<<"[\"packed\","<<id<<','<<lo<<',';numarr(cout,t);cout<<','<<m<<',';numarr(cout,z);cout<<"]\n";
                for(int x:z){
                    L.batched=false;L.s=G[lo];blockrefine(id,lo,{t,m,0,x});L.batched=true;
                }
                continue;
            }
            cout<<"["<<id<<','<<lo<<','<<hi<<',';numarr(cout,t);cout<<','<<m<<',';printcert(r);
        }
    }
    if(!retry.empty()){
        int m=(lo+hi)/2;
        for(auto [a,b]:{pair{lo,m},pair{m,hi}}){
            set<Term> wanted;
            for(int i=a;i<b;i++)for(auto t:G[i])if(retry.count(t))wanted.insert(t);
            verifyblock(id,G,a,b,wanted);
        }
    }
}
void descendants(){
    ifstream f("graph_terms.txt");map<int,vector<Scheme>> groups;
    int c,n=0;
    while(f>>c){
        Scheme s(48);for(auto&t:s)for(auto&x:t){f>>x;check(f.good()&&x);}check(is_sorted(s.begin(),s.end()));
        groups[c].push_back(s);n++;
    }
    check(groups.size()==971&&n==19050);
    for(auto&[id,G]:groups){
        for(int lo=0;lo<int(G.size());lo+=96){
            int hi=min(int(G.size()),lo+96);
            set<Term> t;
            for(int i=lo;i<hi;i++)for(auto x:G[i])t.insert(x);
            verifyblock(id,G,lo,hi,t);
        }
        if(id%50==0)cerr<<id<<" "<<L.certs<<endl;
    }
}
int main(int argc,char**argv){
    if(argc==1)all_nested();else if(string(argv[1])=="independent")independent();else descendants();
    cerr<<"certs "<<L.certs<<" min "<<L.mn<<" max "<<L.mx<<endl;
}
