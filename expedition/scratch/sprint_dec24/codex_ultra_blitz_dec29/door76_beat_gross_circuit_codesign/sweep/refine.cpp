#define LIBRARY
#include "search.cpp"
#include <sstream>
// Labelled action after translating both supports to contain identity at their specified first terms.
// Equal signatures imply equivalence under common fibre relabelling and the displayed term permutations.
string key(Family const& f,T aa,T bb){
    string best;
    const int g=f.g;
    for(int swapBlocks=0;swapBlocks<=(aa[0]!=-1);swapBlocks++){
        T a=aa,b=bb;
        if(swapBlocks){
            swap(a,b);
            for(int &i:a)i=f.inv[i];
            for(int &j:b)j=f.inv[j];
            sort(a.begin(),a.end());sort(b.begin(),b.end());
        }
        int off=a[0]==-1;
        do{do{
            int ids[90]={},q[90]={},len=1;ids[0]=1;
            string k;
            for(int i=0;i<len;i++){
                for(int h=off+1;h<6;h++){
                    if(h==3)continue;
                    int w=h<3?f.mul[f.mul[f.inv[a[off]]][a[h]]][q[i]]:f.mul[q[i]][f.mul[b[h-3]][f.inv[b[0]]]];
                    if(!ids[w]){q[len++]=w;ids[w]=len;}
                    k+=char(ids[w]);
                }
            }
            if(len!=g)abort();
            if(best.empty()||k<best)best=k;
        }while(next_permutation(b.begin(),b.end()));}while(next_permutation(a.begin()+off,a.end()));
    }
    return best;
}
int main(){
    string line;
    set<string> seen;
    cout<<"n,k,w,l,m,t,r,a0,a1,a2,b0,b1,b2,d\n";
    while(getline(cin,line)){
        if(line.empty()||line[0]=='n')continue;
        string orig=line;
        replace(line.begin(),line.end(),',',' ');
        istringstream is(line);
        int n,k,w,l,m,t,r;T a,b;
        is>>n>>k>>w>>l>>m>>t>>r;
        for(int &v:a)is>>v;
        for(int &v:b)is>>v;
        if(!is)return 1;
        Family f(l,m,t,r);
        if(!seen.insert(key(f,a,b)).second)continue;
        auto orb=f.symmetry(a,b);
        int d=10;
        for(;d<19;d++)if(f.shortBound(a,b,orb,d+1,true)||(!f.ab&&f.shortBound(a,b,orb,d+1,false)))break;
        if(d==19)return 2;
        cout<<orig<<","<<d<<endl;
    }
}
