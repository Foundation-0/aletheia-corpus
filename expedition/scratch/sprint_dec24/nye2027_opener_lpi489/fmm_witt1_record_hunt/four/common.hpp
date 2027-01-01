#pragma once
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using Word=uint64_t;
using Term=array<uint16_t,3>;
using Scheme=vector<Term>;
#define MASKBIT(i,x) for(unsigned _##i=(x),i; _##i && (i=countr_zero(_##i),true); _##i&=_##i-1)
constexpr int stride[]={256,16,1};
void check(bool cond){if(!cond) {cerr<<"check failed"<<endl;abort();}}
Scheme readscheme(int r){
    ifstream f("seed"+to_string(r)+".txt");
    Scheme s(r);
    for(auto &t:s)for(auto &x:t){f>>x;check(f.good()&&x);}
    for(int i=0;i<r;i++)for(int j=0;j<i;j++)for(int k=0;k<3;k++)check(s[i][k]!=s[j][k]);
    return s;
}
int target(int z){
    int i=z>>8,j=(z>>4)&15,k=z&15;
    return (i%4==j/4&&i/4==k/4&&j%4==k%4);
}
template<class F> void cells(const Term &t,F f){
    MASKBIT(i,t[0])MASKBIT(j,t[1])MASKBIT(k,t[2]) f(i*256+j*16+k);
}
template<class F> void derivatives(const Scheme &s,F f){
    int h=0;
    for(Term t:s) for(int k=0;k<3;k++){
        unsigned x=t[k];
        for(int i=0;i<16;i++){t[k]=1u<<i;f(t,h++);}
        t[k]=x;
    }
}
template<class Range> void numarr(ostream&o,const Range&x){bool b=false;o<<'[';for(auto a:x){if(b)o<<',';b=true;o<<a;}o<<']';}
template<class Map> void histogram(ostream&o,const Map&m){bool b=false;o<<'{';for(auto [a,c]:m){if(b)o<<',';b=true;o<<'"'<<a<<"\":"<<c;}o<<'}';}
void terms(ostream&o,const Scheme &s){bool b=false;o<<'[';for(auto t:s){if(b)o<<',';b=true;numarr(o,t);}o<<']';}
