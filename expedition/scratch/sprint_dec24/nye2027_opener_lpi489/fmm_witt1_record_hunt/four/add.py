p='ceiling.cpp';s=open(p).read()
s=s.replace('    int mn=4096', '''    Word dual[4096],residual=0;
    int mn=4096''')
s=s.replace('    vector<int> solve(const Planes&fixed,const Planes&active={}){','    vector<int> solve(const Planes&fixed,const Planes&active={},bool packed=false){')
s=s.replace('if(weight||b[i])','if(weight||b[i]||packed)')
s=s.replace('        for(int z=0;z<used;z++){','''        Word lam[4096]={};mt19937_64 random(48947);
        for(int z=0;z<used;z++){''')
s=s.replace('            if(b[i]){','            if(packed){lam[i]=random();continue;}\n            if(b[i]){')
s=s.replace('        return {};\n    }\n};\nSolver L;', '''        if(packed){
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
Solver L;''')
s=s.replace('void independent(){','''void hardpair(int i,int j,int k,int h){
    auto first=[&](int a,int b,int m,int n){
        Planes F;for(int l=0;l<3;l++)if(l!=n)F[l]={L.s[b][l]};
        L.solve(F,{},true);return L.scan(L.s[a],m);
    };
    auto X=first(i,j,k,h),Y=first(j,i,h,k);
    if(Y.size()<X.size()){swap(X,Y);swap(i,j);swap(k,h);}
    cerr<<"hardpair "<<i<<" "<<j<<" "<<k<<" "<<h<<" "<<X.size()<<" "<<Y.size()<<endl;
    cout<<"[\\"packed\\","<<i<<','<<j<<','<<k<<','<<h<<',';
    numarr(cout,X);cout<<',';numarr(cout,Y);cout<<"]\\n";
    for(int x:X){
        Term t=L.s[i];t[k]=x;L.s.push_back(t);L.solve({}, {},true);auto z=L.scan(L.s[j],h);
        L.s.pop_back();
        for(int y:z)if(find(Y.begin(),Y.end(),y)!=Y.end()){
            auto v=L.s[j];v[h]=y;L.s.push_back(t);L.s.push_back(v);auto w=L.solve({});L.s.resize(47);
            if(w.empty()){cerr<<"joint candidate "<<x<<" "<<y<<endl;abort();}
            cout<<"[\\"joint\\","<<i<<','<<j<<','<<k<<','<<h<<','<<x<<','<<y<<',';printcert(w);
        }
    }
}
void independent(){''')
s=s.replace('refine(i,j,start(L.s[i],k),start(L.s[j],h));continue;', 'hardpair(i,j,k,h);continue;')
s=s.replace('check(L.delta.empty());L.batched=false;L.s=G[lo];\n                blockrefine(id,lo,start(t,m));\n                L.batched=true;continue;', '''check(L.delta.empty());L.solve({}, {},true);auto z=L.scan(t,m);
                cout<<"[\\"packed\\","<<id<<','<<lo<<',';numarr(cout,t);cout<<','<<m<<',';numarr(cout,z);cout<<"]\\n";
                for(int x:z){
                    L.batched=false;L.s=G[lo];blockrefine(id,lo,{t,m,0,x});L.batched=true;
                }
                continue;''')
s=s.replace('blockrefine(id,lo,{t,m,0,x});', 'blockrefine(id,lo,{t,m,0,x});').replace('t[v.k]=scramble(v,v.value);','t[v.k]=v.value;').replace('if(!v.freebits){v.value=scramble(v,v.value);','if(!v.freebits){')
open(p,'w').write(s)
