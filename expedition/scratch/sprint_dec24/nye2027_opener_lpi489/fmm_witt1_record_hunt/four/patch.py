p='ceiling.cpp';s=open(p).read()
s=s.replace('void verifyblock(','''void blockrefine(int id,int lo,Vary v){
    if(!v.freebits&&!v.value)return;
    MASKBIT(h,v.freebits){auto t=v.t;t[v.k]=1<<h;L.s.push_back(t);}
    if(v.value){auto t=v.t;t[v.k]=v.value;L.s.push_back(t);}
    auto r=L.solve({});L.s.resize(48);
    if(!r.empty()){
        cout<<"[\\"refine\\","<<id<<','<<lo<<',';numarr(cout,v.t);cout<<','<<v.k<<','<<v.freebits<<','<<v.value<<',';
        printcert(r);return;
    }
    if(!v.freebits){
        cerr<<"individual candidate "<<id<<" "<<lo<<" ";numarr(cerr,v.t);cerr<<" "<<v.k<<" "<<v.value<<endl;
        cout<<"[\\"hit\\","<<id<<','<<lo<<',';numarr(cout,v.t);cout<<','<<v.k<<','<<v.value<<"]\\n";return;
    }
    int x=v.freebits&-v.freebits;v.freebits^=x;blockrefine(id,lo,v);v.value^=x;blockrefine(id,lo,v);
}
void verifyblock(''')
s=s.replace('if(r.empty()){cerr<<"fail block "<<id<<" "<<lo<<" ";numarr(cerr,t);cerr<<" "<<m<<endl;abort();}', '''if(r.empty()){
                check(L.delta.empty());L.batched=false;L.s=G[lo];
                blockrefine(id,lo,start(t,m));
                L.batched=true;continue;
            }''')
open(p,'w').write(s)
