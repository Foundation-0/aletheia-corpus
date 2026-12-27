from pathlib import Path
p=Path("sim.cpp"); s=p.read_text()
s=s[:s.index('// Coincident')]+'''// Combinational cells see coincident arrivals together. Storage sees them in issue order.
// All transitions use transport delay. The simulator does not model analog resolution.
#include <cmath>
#include <array>
'''+s[s.index('#include <algorithm>'):]
s=s.replace('priority_queue<Ev> q;', '''// Heap of time buckets. The cache only coalesces identical times. On a cache
// collision both buckets survive, ordered by time and then first issue number.
struct Calendar {
    struct Group { vector<Ev> events; size_t head = 0; };
    vector<Group> groups;
    vector<int> freeids;
    array<int,8191> cache;
    priority_queue<pair<u64,int>, vector<pair<u64,int>>, greater<pair<u64,int>>> heap;
    void clear() {
        cache.fill(-1); heap = {}; freeids.clear();
        for (int i=0; i<int(groups.size()); ++i) freeids.push_back(i);
    }
    bool empty() const { return heap.empty(); }
    const Ev &top() const {
        const auto &g=groups[heap.top().second];
        return g.events[g.head];
    }
    void push(Ev e) {
        u64 t=e.key>>27;
        int &i=cache[t%cache.size()];
        if (i<0 || (groups[i].events.front().key>>27)!=t) {
            if (freeids.empty()) { i=groups.size(); groups.emplace_back(); }
            else { i=freeids.back(); freeids.pop_back(); }
            groups[i].events.clear(); groups[i].head=0;
            heap.emplace(e.key,i);
        }
        groups[i].events.push_back(e);
    }
    void pop() {
        int i=heap.top().second;
        auto &g=groups[i];
        if (++g.head==g.events.size()) {
            int &slot=cache[(g.events.front().key>>27)%cache.size()];
            if (slot==i) slot=-1;
            heap.pop(); freeids.push_back(i);
        }
    }
};
Calendar q;''')
s=s.replace('vector<int> A, B, Y, YT, YF, X0, X1;', 'vector<int> A, B, Y, YT, YF, X0, X1, ACCIN;\nvector<u64> claims;')
s=s.replace('settled, pendt, pendid; vector<char> dead;', 'settled;').replace('bool counting, checks;', 'bool counting, isolate;')
a=s.index('        if (arc[a].scope == 0)')
b=s.index('        q.push(ev',a)
s=s[:a]+'''        if (isolate && arc[a].scope == 0) continue;
'''+s[b:]
s=s.replace('dead.push_back(0); ','').replace('        if (dead[e.key & ((1 << 27) - 1)]) continue;\n','').replace('    pendt.assign(arc.size(), -1); pendid.assign(arc.size(), 0); dead.clear();\n    q = {};','    isolate = false; q.clear();')
s=s.replace('checks && ','').replace(' && checks','').replace('    case SAFF:\n','''    case SAFF:
        if (pin == 1 && p[1] && !old) { edge_[ci]=now_; if (now_-lastd[ci]<1000) viol++; }
        if (pin == 0 && now_-edge_[ci]<1000) viol++;
''')
a=s.index('// The environment sees')
b=s.index('template <class P>',a)
s=s[:a]+'''// Bench supplies independent receiving buffers, even for aliased output ports.
int see(int n) { return net[n]; }
'''+s[b:]
s=s.replace(' envpin.assign(nn, -1);','').replace(' if (a.scope == 2) envpin[a.net] = 4 * c + p;','').replace('X1 = vec();','X1 = vec(); ACCIN = vec();')
s=s.replace('    for (size_t i = 0; i < cell.size(); i++) pull(i);','    if (ch) { cerr << "unstable initial state\\n"; exit(3); }\n    for (size_t i = 0; i < cell.size(); i++) pull(i);')
s=s.replace('    } else if (what & 8) {','''    } else if (what & 32) {
        y=claims;
        if (int(y.size())!=n) exit(2);
        for (int i=0;i<n;++i) wrong += y[i]!=bt.gold[i];
    } else if (what & 8) {''')
s=s.replace('    if ((what & 2) && !hang) {','''    // A trusted supervisor abandons a nonresponding producer. Do not
    // charge arbitrary continued oscillation of an isolated producer to recovery.
    isolate = hang;
    bool canonical = all_of(y.begin(), y.end(), [](u64 v){return v < M31;});
    if ((what & 2) && !hang && (what & 64)) {
        // Exact mode: a separate residue for every row. No gold value in the decision.
        t0=now_;
        bool ok=true;
        verdict=canonical;
        for (int i=0; i<n && ok && verdict; ++i) {
            for (int e=7; e>=0 && ok; --e) {
                if (e<7) ok=vop(1,0);
                for (int k=0;k<8*bt.T && ok;++k)
                    if (xbit(k,e)) ok=vop(0, bt.a[i][k/8] >> (8*(k%8)) & 255);
            }
            if (ok) ok=vop(0,M31 ^ y[i]);
            for (int j=0;j<31 && ok;++j) { ok=vop(1,0); verdict &= digit_==1; }
        }
        if (!ok) { broken=1; verdict=-1; }
        algebra=wrong==0;
        tv=now_-t0;
    } else if ((what & 2) && !hang) {''').replace('        verdict = 1;', '        verdict = canonical;').replace('        algebra = s == 0;', '        algebra = canonical && s == 0;')
s=s.replace('        pops = 0;', '        cap_ = pops + CAP;').replace('        bool ok = true;', '        cap_ = pops + CAP;\n        bool ok = true;').replace('        bool ok=true;', '        cap_=pops+CAP;\n        bool ok=true;')
s=s.replace('            if (ok) ok = vop(0, M31 ^ v);','            v %= M31;  // canonical output, including a row of zeros\n            if (ok) ok = vop(0, M31 ^ v);').replace('v % M31 != bt.gold[i]', 'v != bt.gold[i]')
s=s.replace('    counting = false;\n    cout << hang','    if (slowenv && !hang && !broken) rest();\n    counting = false;\n    cout << hang')
s=s.replace('    cout << 0 << " " << wrong', '    cout << (pops > cap_) << " " << wrong')
s=s.replace('int main() {','''// One-of-four reference. Drive each token only from done and the observed
// result/spacer. Independent branch delays can strand an unacknowledged input.
void dual() {
    power_on(); cap_=pops+CAP; counting=true;
    auto code=[](unsigned x,int n) {
        u64 v=0;
        for(int j=0; j<n; ++j) v |= 1ULL << (4*j+((x>>(2*j))&3));
        return v;
    };
    int wrong=0; bool hang=false; unsigned acc=0; ll start=now_;
    for (int i=0;i<bt.n && !hang;i++) for(int t=0;t<bt.T && !hang;t++)
      for (int k=0;k<8 && !hang;k++) {
        unsigned a=(bt.a[i][t]>>(8*k))&255, b=(bt.b[t]>>(8*k))&255;
        put(now_,A,code(a,4)); put(now_,B,code(b,4)); put(now_,ACCIN,code(acc,8));
        acc=(acc+a*b)&65535;
        hang=!wait([&]{
            if (!see(ACKF)) return false;
            u64 y=rd(Y);
            for (int j=0;j<8;j++) if (!(y>>(4*j)&15)) return false;
            return true;
        });
        if(hang) break;
        wrong+=rd(Y)!=code(acc,8);
        put(now_,A,0); put(now_,B,0); put(now_,ACCIN,0);
        hang=!wait([&]{return !see(ACKF) && !rd(Y);});
    }
    counting=false;
    cout<<hang<<" "<<wrong<<" -1 -1 0 0 0 0 "<<now_-start<<" 0 0 0 0 "<<pops<<" 0\\n";
}

int main() {''')
s=s.replace('    string c;', '''    string c;
    array<ll,1001> loggrid;
    for (int j=0;j<=1000;++j) loggrid[j]=llround(1000*pow(100.0,j/1000.0));
    if (loggrid[0]!=1000 || loggrid[1000]!=100000) return 2;
''')
s=s.replace('; checks = true;', ';').replace('; checks = false;', ';').replace('; checks = sc == 1000;', ';')
a=s.index('            for (size_t i = 0; i < d.size(); i++) { ll x = 1000')
b=s.index('else if (c == "R")',a)
s=s[:a]+'''            for (size_t i=0;i<d.size();++i) { ll x=loggrid[g()%1001]; d[i]=(scope>>arc[i].scope&1)?x:1000; }
        } else if (c == "G") {
            // Independent 128x gate and wire delays. One shared driver
            // delay per output, then a distinct branch delay per receiving leaf.
            u64 seed; cin >> seed; mt19937_64 g(seed);
            auto delay=[&](){return g()%2 ? 500LL : 64000LL;};
            vector<ll> common(nn,0);
            for (auto &z:cell) { ll x=delay(); for (int j=0;j<z.m;++j) common[z.out[j]]=x; }
            for(size_t i=0;i<d.size();++i) d[i]=common[arc[i].net]+delay();
        } else if (c == "Y") { claims.resize(bt.n); for(auto &x:claims) cin>>x; }
        else if (c == "D") dual();
'''+s[b:]
s=s.replace('else if (c == "R") { int w, e;', 'else if (c == "R") { if(bt.T<1 || bt.T>4128) return 2; int w, e;')
s=s.replace('        else if (c == "N")', '        else if (!cin) return 2;\n        else if (c == "N")').replace('    }\n}', '    }\n}')
s=s.replace('    }\n}', '    }\n}')
s=s.rstrip()[:-7]+'''        else return 2;
    }
}
'''
p.write_text(s)
