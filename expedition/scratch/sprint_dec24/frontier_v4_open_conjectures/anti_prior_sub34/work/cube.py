s=open("deliverable/box.cpp").read()
s=s.replace('void center(Layers p){','''// A constant number of quick necessary tests for the half-integral slopes.
// Eliminate center bits for fixed outer layers. Each dependent equation
// records an XOR of at most 56 slope tests on the inner pair.
struct Rule{U select=0; int rhs=0;};
vector<Rule> rules;
U symmetric_pairs,symmetric_inners,filtered;
bool cube;
void prepare(U a,U d){
    rules.clear();
    U rows[32]{},masks[32]{};
    int rhs[32]{};
    Layers base{a,0,0,0,d};
    // [-4,4]^2 minus the even-even shifts comprises 56 slopes.
    for(int i=0;i<56;i++){
        const auto &s=slopes[i];
        U v=s.extra(base),mask=U(1)<<i;
        int val=s.loss(base);
        while(v){
            int k=countr_zero(v);
            if(!rows[k]){rows[k]=v;masks[k]=mask;rhs[k]=val;break;}
            v^=rows[k];mask^=masks[k];val^=rhs[k];
        }
        if(!v)rules.push_back({mask,val});
    }
    sort(rules.begin(),rules.end(),[](Rule x,Rule y){
        return popcount(x.select)<popcount(y.select);
    });
}
bool quick(U b,U c){
    for(auto [mask,val]:rules){
        for(;mask;mask&=mask-1)val^=popcount(slopes[countr_zero(mask)].s[6](b)&c);
        if(val&1)return false;
    }
    return true;
}
void center(Layers p){''')
s=s.replace('if(n>32)return;\n    Linear l;', 'if(n>32)return;\n    if(cube&&!quick(p[1],p[3]))return;\n    filtered++;\n    Linear l;')
s=s.replace('void inner(U a,U d){','''// When all three opposite face pairs are central reflections, write
// the third layer as reverse(B) XOR E. E is interior and nonempty.
// Gap-three equations are linear on E. For odd half-integral shifts
// B against reverse(B) contributes zero, so the quick tests are linear too.
void symmetric(U a,U d){
    symmetric_pairs++;
    Linear l;
    U eq[128]{};
    for(int j=0;j<M;j++){
        if(X[j]==0||Y[j]==0||X[j]==4||Y[j]==4)l.add(U(1)<<j,M);
        for(U s=a;s;s&=s-1){
            int i=countr_zero(s),x=X[j]-X[i],y=Y[j]-Y[i];
            if(x%3 || y%3)eq[64+x+9*y]^=U(1)<<j;
        }
    }
    for(U r:eq)l.add(r,M);
    l.run(M,[&](U e){
        if(!e)return;
        symmetric_inners++;
        prepare(a,d);
        Linear innerbits;
        for(auto [mask,val]:rules){
            U r=U(val)<<M;
            for(;mask;mask&=mask-1)r^=slopes[countr_zero(mask)].s[2](e);
            if(!innerbits.add(r,M))return;
        }
        innerbits.run(M,[&](U b){
            center({a,b,0,transform(b,3)^e,d});
        });
    });
}
void inner(U a,U d){''')
s=s.replace('    systems++;','''    if(cube && transform(a,3)==d){symmetric(a,d);return;}
    if(cube)prepare(a,d);
    systems++;''')
s=s.replace('    init();','    cube=W==5 && H==5 && G==4;\n    init();')
s=s.replace('    cout<<W', '''    if(cube)cout<<"opposite="<<symmetric_pairs<<" interior_patterns="<<symmetric_inners
                <<" quick_pass="<<filtered<<"\\n";
    cout<<W''')
open('deliverable/box.cpp','w').write(s)
