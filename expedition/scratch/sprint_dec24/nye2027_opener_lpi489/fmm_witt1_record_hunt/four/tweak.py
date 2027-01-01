p='ceiling.cpp';s=open(p).read()
s=s.replace('void nested(','''void printcert(const vector<int>&r);
// Cover restricted affine families of split directions by adding the
// derivatives of terms with the split leg replaced by generators.
struct Vary {Term t;int k,freebits,value;};
Vary start(Term t,int k){return Vary{t,k,65535^(t[k]&-t[k]),0};}
void refine(int i,int j,Vary a,Vary b){
    if((!a.freebits&&!a.value&&j>=0)||(!b.freebits&&!b.value))return;
    auto add=[](Vary v){
        MASKBIT(h,v.freebits){auto t=v.t;t[v.k]=1<<h;L.s.push_back(t);}
        if(v.value){auto t=v.t;t[v.k]=v.value;L.s.push_back(t);}
    };
    add(a);add(b);auto r=L.solve({});L.s.resize(47);
    if(!r.empty()){
        cout<<"[\\"refine\\","<<i<<','<<j<<','<<a.k<<','<<b.k<<','<<a.freebits<<','<<a.value<<','<<b.freebits<<','<<b.value<<',';
        printcert(r);return;
    }
    if(!(a.freebits|b.freebits)){
        cerr<<"individual candidate "<<i<<" "<<j<<" "<<a.k<<" "<<a.value<<" "<<b.k<<" "<<b.value<<endl;
        cout<<"[\\"hit\\","<<i<<','<<j<<','<<a.k<<','<<b.k<<','<<a.value<<','<<b.value<<"]\\n";return;
    }
    Vary &v=popcount((unsigned)a.freebits)>popcount((unsigned)b.freebits)?a:b;
    int x=v.freebits&-v.freebits;v.freebits^=x;refine(i,j,a,b);v.value^=x;refine(i,j,a,b);
}
void nested(''')
s=s.replace('if(!free_mask){cerr<<"failed "<<i<<" "<<mode<<" "<<fixed<<" "<<mix(constant)<<endl;abort();}', '''if(!free_mask){
        auto t=L.s[i];int x=mix(constant);if(!x||x==t[mode])return;
        t[mode]=x;refine(i,-1,{L.s[i],mode,0,x},start(t,3-mode-fixed));return;
    }''')
s=s.replace('if(r.empty()){cerr<<"fail pair "<<i<<" "<<j<<" "<<k<<" "<<h<<endl;abort();}', '''if(r.empty()){refine(i,j,start(L.s[i],k),start(L.s[j],h));continue;}''')
open(p,'w').write(s)
