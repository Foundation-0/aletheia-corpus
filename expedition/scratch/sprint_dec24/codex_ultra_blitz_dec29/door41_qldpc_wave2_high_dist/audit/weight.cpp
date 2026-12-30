// Count phase-free Pauli stabilizers by their unique ordered support split.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=__uint128_t;
struct Half { U label; int first, last; };
int n;
U atom[128][3];
void words(int pos,int remaining,int first,U value,vector<Half>& list) {
    if(!remaining) {list.push_back({value,first,pos-1});return;}
    for(int q=pos;q<=n-remaining;++q)
        for(int a=0;a<3;++a) words(q+1,remaining-1,first==-1?q:first,value^atom[q][a],list);
}
int main(){
    int w;
    if(!(cin>>n>>w) || n>128 || w<2 || w>8) return 1;
    for(int q=0;q<n;++q) for(int a=0;a<3;++a) {
        uint64_t hi,lo;
        if(!(cin>>hi>>lo)) return 2;
        atom[q][a]=(U(hi)<<64)|lo;
    }
    vector<Half> L,R;
    auto size=[&](int t){ size_t count=1;for(int j=1;j<=t;++j) count=count*(n-j+1)*3/j; return count; };
    L.reserve(size(w/2)); if(w%2) R.reserve(size(w-w/2));
    words(0,w/2,-1,0,L);
    auto cmp=[](const Half&a,const Half&b){return a.label<b.label;};
    sort(L.begin(),L.end(),cmp);
    if(w%2){ words(0,w-w/2,-1,0,R);sort(R.begin(),R.end(),cmp); }
    const auto& T=w%2?R:L;
    uint64_t count=0;
    size_t i=0;
    for(const auto& a:L) {
        while(i<T.size() && T[i].label<a.label) ++i;
        for(auto j=i;j<T.size() && T[j].label==a.label;++j)
            count+=a.last<T[j].first;
    }
    cout<<count<<endl;
}
