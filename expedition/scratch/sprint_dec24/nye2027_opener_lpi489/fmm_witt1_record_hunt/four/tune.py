p='ceiling.cpp';s=open(p).read()
s=s.replace('void refine(int i,int j,Vary a,Vary b){','''// Invertible transvections mix the fifteen independent split directions.
// Omit the pivot of the unsplit vector to represent complements once.
int scramble(Vary v,int value){
    int omit=countr_zero(v.t[v.k]);mt19937 rng(142106);
    for(int step=0;step<96;step++){
        int a=rng()%16,b=rng()%16;
        if(a!=b&&a!=omit&&b!=omit&&((value>>a)&1))value^=1<<b;
    }
    return value;
}
void refine(int i,int j,Vary a,Vary b){''')
s=s.replace('auto add=[](Vary v){','auto add=[&](Vary v){')
s=s.replace('t[v.k]=1<<h;L.s.push_back(t);','t[v.k]=(j>=0?scramble(v,1<<h):1<<h);L.s.push_back(t);',1)
s=s.replace('t[v.k]=v.value;L.s.push_back(t);','t[v.k]=(j>=0?scramble(v,v.value):v.value);L.s.push_back(t);',1)
s=s.replace('        cerr<<"individual candidate "<<i','        if(j>=0){a.value=scramble(a,a.value);b.value=scramble(b,b.value);}\n        cerr<<"individual candidate "<<i')
open(p,'w').write(s)
