p='ceiling.cpp';s=open(p).read()
s=s.replace('    int mn=4096', '''    array<vector<Term>,3> pairs;
    vector<vector<int>> delta;
    bool batched=false;
    int mn=4096''')
s=s.replace('        derivatives(s,[&](Term t,int){add(t,h++);});','''        if(batched){
            for(int k=0;k<3;k++)for(Term t:pairs[k])for(int i=0;i<16;i++){
                t[k]=1<<i;add(t,h++);
            }
        }else derivatives(s,[&](Term t,int){add(t,h++);});''')
s=s.replace('        check(n<=64*L);','''        if(batched){n=delta.size();for(auto &v:pairs)n+=16*v.size();}
        if(n>64*L)return {};''')
s=s.replace('        int used=0;', '''        for(int j=0;j<int(delta.size());j++){
            int h=n-delta.size()+j;
            for(int u:delta[j])cells(image(unit(u)),[&](int i){A[i].v[h/64]^=1ull<<(h%64);});
        }
        int used=0;''')
s=s.replace('                columns(active,test);','''                columns(active,test);
                for(auto &d:delta){bool r=false;for(int u:d)r^=lambda[u];check(!r);}''')
s=s.replace('    vector<int> solve(', '''    void batch(const vector<Scheme>&G,int l,int r){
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
    vector<int> solve(''')
s=s[:s.index('int cover()')]+'''void independent(){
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
            if(r.empty()){cerr<<"fail pair "<<i<<" "<<j<<" "<<k<<" "<<h<<endl;abort();}
            cout<<"["<<i<<','<<j<<','<<k<<','<<h<<',';printcert(r);
        }
    }
    cerr<<"pairs needing split by mode "<<failed<<endl;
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
            if(r.empty()){cerr<<"fail block "<<id<<" "<<lo<<" ";numarr(cerr,t);cerr<<" "<<m<<endl;abort();}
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
'''+s[s.index('void descendants()'):]
s=s[:s.index('    map<int,int> sizes;')]+'''    for(auto&[id,G]:groups){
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
'''
open(p,'w').write(s)
