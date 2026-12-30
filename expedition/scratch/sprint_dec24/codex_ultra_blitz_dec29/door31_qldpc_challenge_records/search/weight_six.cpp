// Screen two-block abelian CSS codes around the length-21 target.
// A and B each include 0 by independent translations. Transposing a
// circulant negates its offsets. Repeated isomorphism classes are retained.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using Word = uint64_t;
constexpr int cap = 16;
struct Basis {
    array<Word, 2*cap> row{};
    int rank = 0;
    Word reduce(Word v) const {
        while(v) {
            auto j=63-__builtin_clzll(v);
            if(!row[j]) break;
            v ^= row[j];
        }
        return v;
    }
    void add(Word v) {
        if((v=reduce(v))) {
            row[63-__builtin_clzll(v)]=v;
            ++rank;
        }
    }
};
int plus_g[cap][cap],negative[cap];
bool short_logical(const Basis& own,const array<Word,2*cap>& syndrome,int n) {
    for(int i=0;i<n;++i) {
        if(!syndrome[i] && own.reduce(Word(1)<<i)) return true;
        for(int j=0;j<i;++j)
            if(syndrome[i]==syndrome[j] && own.reduce((Word(1)<<i)|(Word(1)<<j))) return true;
    }
    return false;
}
void screen(const vector<int>& factors,int m) {
    for(int i=0;i<m;++i) for(int j=0;j<m;++j) {
        int s=0,size=1;
        for(int q:factors) {s+=((i/size+j/size)%q)*size;size*=q;}
        plus_g[i][j]=s;
        if(!s)negative[i]=j;
    }
    string label;
    for(int f:factors)label+=(label.empty()?"":"x")+to_string(f);
    for(int a:{2,3}) {
        int b=6-a;
        if(m<b)continue;
        vector<int>A,B;
        for(int i=1;i<(1<<m);i+=2) {
            if(__builtin_popcount(i)==a)A.push_back(i);
            if(__builtin_popcount(i)==b)B.push_back(i);
        }
        int count=0,positive=0,connected=0,high=0,ok=0,best=0;
        for(int i:A)for(int j:B) {
            if(a==3 && j<i)continue;
            ++count;
            // A common identity offset on both sides connects the four vertex
            // types. Components correspond to cosets of the generated subgroup.
            int seen=1;
            for(int g=1;g<m;++g) if(((i|j)>>g)&1) {
                int order=g;
                while(order) {
                    for(int h=0;h<m;++h)
                        if(seen&(1<<h))seen|=1<<plus_g[h][order];
                    order=plus_g[order][g];
                }
            }
            if(seen!=(1<<m)-1)continue;
            ++connected;
            Basis hx,hz;
            Word first=0;
            array<Word,2*cap> xs{},zs{};
            for(int t=0;t<m;++t) {
                Word x=0,z=0;
                for(int v=0;v<m;++v) {
                    int f=plus_g[t][v],r=plus_g[t][negative[v]];
                    if((i>>v)&1) {x|=Word(1)<<f;z|=Word(1)<<(m+r);}
                    if((j>>v)&1) {x|=Word(1)<<(m+f);z|=Word(1)<<r;}
                }
                if(!t)first=x;
                if(__builtin_parityll(first&z))throw logic_error("orthogonality");
                hx.add(x);hz.add(z);
                for(int v=0;v<2*m;++v) {
                    xs[v]|=((x>>v)&1)<<t;
                    zs[v]|=((z>>v)&1)<<t;
                }
            }
            int k=2*m-hx.rank-hz.rank;
            if(!k)continue;
            ++positive;
            if(k>=9)++high;
            if(short_logical(hx,zs,2*m)||short_logical(hz,xs,2*m))continue;
            best=max(k,best);
            if(k>=9)++ok;
        }
        cout<<label<<','<<2*m<<','<<a<<'+'<<b<<','<<count<<','<<connected<<','<<positive<<','<<high<<','<<ok<<','<<best<<'\n';
    }
}
void enumerate(vector<int> f,int n,int least) {
    if(n>=3)screen(f,n);
    for(int a=least;a*n<=cap;++a) {auto v=f;v.push_back(a);enumerate(v,n*a,a);}
}
int main() {
    cout<<"group,n,split,normalized,connected,positive_connected,k9_connected,k9_dge3_connected,max_k_dge3_connected\n";
    enumerate({},1,2);
}
