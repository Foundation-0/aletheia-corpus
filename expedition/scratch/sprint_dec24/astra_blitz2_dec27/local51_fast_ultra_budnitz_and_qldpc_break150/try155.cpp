#define CUSTOM_SOLVER
#define LARGE_SOLVER
#include "distance.cpp"

// A character of order 31 supplies five extra dependencies.
// Fix coordinates modulo 31, then quotient by negation modulo 3.
int main(){
 w=6; p=155;
 for(int i=1;i<=312;i++){
    int t=i;
    int a[4]={25,23,1,18};
    for(int& x:a){x+=31*((t%5-x%5+5)%5);t/=5;}
    build(a[0],a[1],a[2],a[3]);
    int k=check();assert(k==320);
    set<pair<int,int>> met;
    bool linear=true;
    vector<vector<int>> col(n);
    for(int j=0;j<m;j++)for(int q:X[j])col[q].push_back(j);
    for(auto &r:col)for(int u:r)for(int v:r)if(u<v && !met.emplace(u,v).second)linear=false;
    if(!linear)continue;
    auto s=make_unique<Solver>();
    bool ok=s->run(22);
    cout<<i;
    for(int x:a)cout<<" "<<x;
    cout<<" "<<s->nodes<<" "<<(ok?s->best:-1);
    if(ok)for(int j=0;j<n;++j)if(s->answer[j])cout<<" "<<j;
    cout<<endl;
    if(!ok)return 0;
 }
}
