#include <cstdio>
// Multi-cycle depolarizing memory. Single-round trace and GF(2) routines
// adapted from the prior circuit study by the same project.
#include <iomanip>
#include <tuple>
#ifdef __AVX512BW__
#include <immintrin.h>
#endif
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;

static void require(bool ok, const char* what) {
    if (!ok) throw runtime_error(what);
}
struct Word {
    array<U,3> w{};
    void flip(int i) { w[i/64] ^= U(1)<<(i%64); }
    bool bit(int i) const { return (w[i/64]>>(i%64))&1; }
    bool empty() const { return !(w[0]|w[1]|w[2]); }
    int top() const {
        for (int t=2;t>=0;--t) {
            if (w[t]) return t*64+63-__builtin_clzll(w[t]);
        }
        return -1;
    }
    Word& operator^=(const Word& b) {
        for (int i=0;i<3;++i) w[i]^=b.w[i];
        return *this;
    }
    bool operator==(const Word& v) const { return w==v.w; }
};
struct Hash {
    size_t operator()(const Word& d) const {
        return (d.w[0]*0x0348dbc383b12ec3ULL + d.w[1])*0x9e3779b97f4a7c15ULL + d.w[2];
    }
};
struct Effect {
    Word det, data;
    Effect& operator^=(const Effect& other) {
        det ^= other.det; data ^= other.data; return *this;
    }
    bool operator==(const Effect& other) const {
        return data==other.data && det==other.det;
    }
};
using Event = array<Effect,2>;
using Rows = vector<vector<int>>;
struct Location {
    int a,b,m; // m outcomes conditional on a fault
    vector<Event> channel;
};
struct Circuit {
    int n, r[2], depth;
    Rows rows[2];
    Word piv[2][192];
    vector<Location> loc;
    Circuit() {
        cin>>n>>r[0]>>r[1]>>depth;
        require(cin && n>0 && n<=192 && r[0]>0 && r[1]>0 &&
                max(r[0],r[1])<=96 && depth>0, "unsupported size");
        for (int s:{0,1}) {
            rows[s].resize(r[s]);
            for (auto& row:rows[s]) {
                int k; cin>>k;
                require(cin && k>0 && k<=n,"check weight");
                row.resize(k);
                Word v;
                for (int& i:row) {
                    cin>>i;
                    require(cin && i>=0 && i<n && !v.bit(i),"check support");
                    v.flip(i);
                }
                while (!v.empty()) {
                    int p=v.top();
                    if (piv[s][p].empty()) { piv[s][p]=v; break; }
                    v ^= piv[s][p];
                }
            }
        }
        int wires=n+r[0]+r[1];
        for (int t=0;t<=depth+1;t++) {
            vector<bool> used(wires,false);
            if (t==0 || t==depth+1) {
                for (int a=n;a<wires;a++) {
                    loc.push_back({a,-1,1,{}}); used[a]=true;
                }
            } else {
                int g; cin>>g;
                require(cin && g>0 && g<=wires/2, "layer size");
                vector<pair<int,int>> gates;
                for (int i=0;i<g;i++) {
                    int a,b; cin>>a>>b;
                    require(cin && a>=0 && a<wires && b>=0 && b<wires &&
                            a!=b && !used[a] && !used[b], "bad gate");
                    used[a]=used[b]=true; gates.emplace_back(a,b);
                }
                sort(gates.begin(),gates.end());
                for (auto [a,b]:gates) loc.push_back({a,b,15,{}});
            }
            for (int a=0;a<wires;a++) if (!used[a]) loc.push_back({a,-1,3,{}});
        }
        for (int j=0;j<int(loc.size());j++) {
            for (int b=1;b<=loc[j].m;b++)
                loc[j].channel.push_back(trace({{j,b}}));
        }
    }
    // Direct chronological Pauli-frame propagation. Same-site multiple
    // alternatives are mutually exclusive in trace and in random sampling.
    Event trace(const vector<pair<int,int>>& faults) const {
        array<unsigned,384> q{};
        auto f=faults.begin();
        for (int j=0;j<int(loc.size());j++) {
            const auto& l=loc[j];
            if (l.m==15) {
                q[l.b]^=q[l.a]&1U;
                q[l.a]^=q[l.b]&2U;
            }
            if (f!=faults.end() && f->first==j) {
                int b=f++->second;
                if (l.m==1) b=(l.a<n+r[0]?2:1);
                q[l.a]^=b&3;
                if (l.m==15) q[l.b]^=b>>2;
            }
        }
        require(f==faults.end(),"fault order");
        Event out{};
        for (int s:{0,1}) {
            auto& [det,data]=out[s];
            unsigned mask=1U<<s;
            for (int i=0;i<n;i++) if (q[i]&mask) data.flip(i);
            int start=n+(s==0?r[0]:0), h=r[1-s];
            for (int i=0;i<h;i++) {
                unsigned b=q[start+i];
                if (b&mask) det.flip(i);
                for (int j:rows[1-s][i]) b^=q[j];
                if (b&mask) det.flip(i+h);
            }
            // Take the unique reduced representative modulo same-type rows.
            for (int j=n-1;j>=0;--j) if (data.bit(j)) data^=piv[s][j];
        }
        return out;
    }
};

// Pack one signed 16-bit belief per independent shot. The fallback has
// exactly the same semantics and requires only C++17.
#ifdef __AVX512BW__
constexpr int N=32;
struct alignas(64) Batch {
    __m512i x;
    Batch()=default;
    Batch(__m512i v): x(v) {}
    Batch(int v): x(_mm512_set1_epi16(short(v))) {}
    Batch operator+(Batch b) const { return _mm512_add_epi16(x,b.x); }
    Batch operator-(Batch b) const { return _mm512_sub_epi16(x,b.x); }
    Batch operator^(Batch b) const { return _mm512_xor_si512(x,b.x); }
    Batch magnitude() const { return _mm512_abs_epi16(x); }
    unsigned negative() const { return _mm512_movepi16_mask(x); }
    int at(int i) const {
        alignas(64) int16_t y[N];
        _mm512_store_si512(y,x);
        return y[i];
    }
    Batch scale() const {
        return _mm512_srli_epi16(_mm512_mullo_epi16(_mm512_min_epi16(x,Batch(2730).x),Batch(3).x),2);
    }
    Batch signedBy(Batch a) const { return _mm512_mask_sub_epi16(x,a.negative(),Batch(0).x,x); }
    static Batch parity(unsigned x) { return _mm512_movm_epi16(x); }
    static Batch smaller(Batch a,Batch b) { return _mm512_min_epi16(a.x,b.x); }
    static Batch larger(Batch a,Batch b) { return _mm512_max_epi16(a.x,b.x); }
    Batch choose(Batch lo,Batch a,Batch b) const {
        return _mm512_mask_blend_epi16(_mm512_cmpeq_epi16_mask(x,lo.x),b.x,a.x);
    }
};
#else
constexpr int N=1;
struct Batch {
    int x;
    Batch()=default;
    Batch(int v):x(v) {}
    Batch operator+(Batch b) const {return x+b.x;}
    Batch operator-(Batch b) const {return x-b.x;}
    Batch operator^(Batch b) const {return x^b.x;}
    Batch magnitude() const {return abs(x);}
    unsigned negative() const {return x<0;}
    int at(int) const {return x;}
    Batch scale() const {return min(2047,x*3/4);}
    Batch signedBy(Batch a) const {return a.x<0?-x:x;}
    static Batch parity(unsigned x) {return x?-1:0;}
    static Batch smaller(Batch a,Batch b) {return min(a.x,b.x);}
    static Batch larger(Batch a,Batch b) {return max(a.x,b.x);}
    Batch choose(Batch lo,Batch a,Batch b) const {return x==lo.x?a:b;}
};
#endif

template<int L> struct Full {
    array<U,L> det{};
    Word data;
    Full()=default;
    Full(const Effect& e,int shift):data(e.data) {
        for (int i=0;i<3;i++) if (U v=e.det.w[i]) {
            int j=i+shift/64,k=shift%64;
            if(j<L) det[j]^=v<<k;
            if(k && j+1<L) det[j+1]^=v>>(64-k);
        }
    }
    bool bit(int j) const {return (det[j/64]>>(j%64))&1;}
    Full& operator^=(const Full& b) {
        for(int i=0;i<L;i++) det[i]^=b.det[i];
        data^=b.data;
        return *this;
    }
    int top() const {
        for(int i=L-1;i>=0;i--) if(det[i]) return i*64+63-__builtin_clzll(det[i]);
        return -1;
    }
};
struct Correction { Word data; bool osd=false; };
template<int L> struct Decoder {
    using Col=Full<L>;
    int h;
    vector<Col> cols,basis;
    vector<int> prior,starts,edge,order,count;
    vector<Batch> belief,msg,tmp;
    vector<unsigned> target,hard;
    Decoder(const Circuit& c,int s,int u,int rounds) : h((rounds+1)*c.r[1-s]) {
        require(h<=L*64,"detector overflow");
        map<array<U,L>,int> index;
        vector<long double> bias;
        for(int t=0;t<rounds;t++) for(const auto& site:c.loc) {
            map<int,int> count;
            for(const auto& event:site.channel) {
                Col v(event[s],t*c.r[1-s]);
                if(v.top()<0) {
                    require(v.data.empty(),"single logical");
                    continue;
                }
                auto [it,added]=index.emplace(v.det,int(cols.size()));
                if(added) {cols.push_back(v); bias.push_back(1);}
                require(cols[it->second].data==v.data,"ambiguous trajectory");
                count[it->second]++;
            }
            for(auto [i,m]:count) bias[i]*=1-2.0L*u*m/(1000*site.m);
        }
        for(long double b:bias) prior.push_back(lround(64*log((1+b)/(1-b))));
        vector<int> degree(cols.size());
        size_t mx=0;
        for(int j=0;j<h;j++) {
            starts.push_back(int(edge.size()));
            for(int i=0;i<int(cols.size());i++) if(cols[i].bit(j)) {
                edge.push_back(i); degree[i]++;
            }
            require(edge.size()>starts.back()+1u,"small detector degree");
            mx=max(mx,edge.size()-starts.back());
        }
        starts.push_back(int(edge.size()));
        int bound=*max_element(prior.begin(),prior.end())+2047*(*max_element(degree.begin(),degree.end()));
        require(bound<32767 && *min_element(prior.begin(),prior.end())>0,"belief overflow");
        basis.resize(h); belief.resize(cols.size()); msg.resize(edge.size());
        target.resize(h); hard.resize(cols.size()); tmp.resize(mx);
        order.resize(cols.size()); count.resize(bound+1);
    }
    void sweep() {
        for(int j=0;j<h;j++) {
            int a=starts[j],b=starts[j+1];
            Batch sign=Batch::parity(target[j]),lo=32767,next=32767;
            for(int t=a;t<b;t++) {
                Batch v=belief[edge[t]]-msg[t];
                tmp[t-a]=v;
                sign=sign^v;
                Batch mag=v.magnitude();
                next=Batch::smaller(next,Batch::larger(lo,mag));
                lo=Batch::smaller(lo,mag);
            }
            Batch sm=lo.scale(),lg=next.scale();
            for(int t=a;t<b;t++) {
                Batch v=tmp[t-a];
                Batch m=v.magnitude().choose(lo,lg,sm).signedBy(sign^v);
                belief[edge[t]]=v+m;
                msg[t]=m;
            }
        }
    }
    Correction osd(int lane,Col rem) {
        fill(count.begin(),count.end(),0);
        for(auto& b:belief) ++count[abs(b.at(lane))];
        partial_sum(count.begin(),count.end(),count.begin());
        for(int i=int(cols.size())-1;i>=0;i--) order[--count[abs(belief[i].at(lane))]]=i;
        fill(basis.begin(),basis.end(),Col{});
        for(int i:order) {
            Col v=cols[i];
            while(true) {
                int k=v.top();
                if(k<0) break;
                if(!basis[k].bit(k)) {
                    basis[k]=v;
                    while(true) {
                        int j=rem.top();
                        if(j<0) return {rem.data,true};
                        if(!basis[j].bit(j)) break;
                        rem^=basis[j];
                    }
                    break;
                }
                v^=basis[k];
            }
        }
        throw runtime_error("unspanned syndrome");
    }
    void decode(const Col* actual,Correction* out) {
        unsigned remaining=0;
        for(int j=0;j<h;j++) {
            unsigned mask=0;
            for(int i=0;i<N;i++) if(actual[i].bit(j)) mask|=1u<<i;
            remaining|=mask;
            target[j]=mask;
        }
        for(int i=0;i<int(prior.size());i++) belief[i]=prior[i];
        fill(msg.begin(),msg.end(),Batch(0));
        for(int step=0;remaining && step<12;step++) {
            sweep();
            for(int i=0;i<int(cols.size());i++) hard[i]=belief[i].negative();
            unsigned inconsistent=0;
            for(int j=0;j<h;j++) {
                unsigned parity=target[j];
                for(int t=starts[j];t<starts[j+1];t++) parity^=hard[edge[t]];
                inconsistent|=parity;
            }
            unsigned done=remaining&(step==11?~0u:~inconsistent);
            if(!done) continue;
            remaining^=done;
            Col rem[N]{};
            for(int i=0;i<N;i++) rem[i].det=actual[i].det;
            for(int i=0;i<int(cols.size());i++)
                for(unsigned b=hard[i]&done;b;b&=b-1) rem[__builtin_ctz(b)]^=cols[i];
            for(unsigned b=done;b;b&=b-1) {
                int j=__builtin_ctz(b);
                if(rem[j].top()<0) out[j].data=rem[j].data;
                else out[j]=osd(j,rem[j]);
            }
        }
    }
};
template<U m> static inline U draw(mt19937_64& rng) {
    U v;
    do { v=rng(); } while (v < (-m)%m);
    return v%m;
}
template<typename V> void json(ostream& os,const V& v) {
    os<<"[";
    bool first=true;
    for(auto x:v) { if(!first) os<<","; os<<x; first=false; }
    os<<"]";
}

template<int L> void simulate(const Circuit& c,int rounds,int u,int shots,U seed) {
    require(shots%N==0,"partial batch");
    Decoder<L> dec[]={Decoder<L>(c,0,u,rounds),Decoder<L>(c,1,u,rounds)};
    mt19937_64 rng(seed);
    int fail[2]{},osd[2]{},both=0,sites[3]{},hits[3]{};
    for(const auto& site:c.loc) sites[site.m==1?0:site.m==3?1:2]+=rounds;
    ostringstream audit;
    vector<pair<int,int>> faults[N];
    vector<pair<int,int>> local;
    for(int base=0;base<shots;base+=N) {
        Full<L> actual[2][N]{};
        Correction ans[2][N]{};
        for(int i=0;i<N;i++) {
            faults[i].clear();
            for(int t=0;t<rounds;t++) {
                Event event{};
                local.clear();
                for(int j=0;j<int(c.loc.size());j++) {
                    if(draw<1000>(rng)>=U(u)) continue;
                    const auto& site=c.loc[j];
                    int k=site.m==1?0:site.m==3?1:2;
                    int b=k==0?0:k==1?draw<3>(rng):draw<15>(rng);
                    hits[k]++;
                    local.emplace_back(j,b+1);
                    faults[i].emplace_back(t*c.loc.size()+j,b+1);
                    for(int s:{0,1}) event[s]^=site.channel[b][s];
                }
                if((base+i)%1024==0) require(event==c.trace(local),"frame mismatch");
                for(int s:{0,1}) actual[s][i]^=Full<L>(event[s],t*c.r[1-s]);
            }
        }
        for(int s:{0,1}) dec[s].decode(actual[s],ans[s]);
        for(int i=0;i<N;i++) {
            int shot=base+i;
            bool save=shot<2,bad[2]{};
            for(int s:{0,1}) {
                bad[s]=!(ans[s][i].data==actual[s][i].data);
                save|=(bad[s]&&!fail[s])||(ans[s][i].osd&&!osd[s]);
                fail[s]+=bad[s]; osd[s]+=ans[s][i].osd;
            }
            both+=bad[0]&&bad[1];
            std::fputc(unsigned(bad[0]) | (unsigned(bad[1])<<1) |
                       (unsigned(ans[0][i].osd)<<2) | (unsigned(ans[1][i].osd)<<3),stderr);
            if(!save) continue;
            if(shot) audit<<",";
            audit<<"{\"shot\":"<<shot<<",\"faults\":[";
            bool first=true;
            for(auto [a,b]:faults[i]) {
                if(!first) audit<<",";
                audit<<"["<<a<<","<<b<<"]"; first=false;
            }
            audit<<"],\"sectors\":[";
            for(int s:{0,1}) {
                if(s) audit<<",";
                audit<<"{\"det\":"; json(audit,actual[s][i].det);
                audit<<",\"data\":"; json(audit,actual[s][i].data.w);
                audit<<",\"correction\":"; json(audit,ans[s][i].data.w);
                audit<<",\"osd\":"<<ans[s][i].osd<<",\"failure\":"<<bad[s]<<"}";
            }
            audit<<"]}";
        }
    }
    cout<<"{\"u\":"<<u<<",\"cycles\":"<<rounds<<",\"shots\":"<<shots<<",\"seed\":"<<seed
        <<",\"x\":"<<fail[0]<<",\"z\":"<<fail[1]<<",\"both\":"<<both
        <<",\"fail\":"<<fail[0]+fail[1]-both<<",\"osd\":"; json(cout,osd);
    cout<<",\"sites\":"; json(cout,sites);
    cout<<",\"hits\":"; json(cout,hits);
    cout<<",\"priors\":["; json(cout,dec[0].prior); cout<<","; json(cout,dec[1].prior);
    cout<<"],\"audit\":["<<audit.str()<<"]}\n";
}
int main(int argc,char** argv) {
    require(argc==5,"usage: memory cycles u shots seed < circuit");
    Circuit c;
    int r=stoi(argv[1]),u=stoi(argv[2]),shots=stoi(argv[3]);
    U seed=stoull(argv[4]);
    require(r>0 && r<=15 && u>0 && u<=5 && shots>0,"invalid inputs");
    if(r<=3) simulate<6>(c,r,u,shots,seed);
    else simulate<24>(c,r,u,shots,seed);
}
