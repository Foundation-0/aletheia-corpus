#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
#include <stdexcept>
#include <string>
using namespace std;
using Wide=__int128_t;
using Mono=array<int,5>;
constexpr Mono dims{26,16,20,20,26};
constexpr int sizeP=26*16*20*20*26;
int idx(Mono x){
    int r=0;
    for(int k=4;k>=0;k--)r=r*dims[k]+x[k];
    return r;
}
Mono decode(int i){
    Mono a{};
    for(int k=0;k<5;k++){a[k]=i%dims[k]; i/=dims[k];}
    return a;
}
struct Poly{
    vector<pair<int,long long>> p;
    Mono degree{};
    Wide sum=0;
    Poly(){
        int n=0;
        if(!(cin>>n)||n<1||n>500000)throw runtime_error("length");
        for(int i=0;i<n;i++){
            Mono a;
            for(int k=0;k<5;k++){
                if(!(cin>>a[k])||a[k]<0||a[k]>=dims[k])throw runtime_error("degree");
                degree[k]=max(degree[k],a[k]);
            }
            long long v;
            if(!(cin>>v))throw runtime_error("coeff");
            sum+=(v<0?-Wide(v):Wide(v));
            p.emplace_back(idx(a),v);
        }
        sort(p.begin(),p.end());
        if(sum>=(Wide(1)<<61))throw runtime_error("unsafe bound");
    }
};
vector<Wide> ans(sizeP);
void multiply(const Poly& a,const Poly& b){
    for(int k=0;k<5;k++)if(a.degree[k]+b.degree[k]>=dims[k])throw runtime_error("overflow");
    for(auto [i,u]:a.p){
        auto base=ans.data()+i;
        for(auto [j,v]:b.p)base[j]+=Wide(u)*v;
    }
}
int main(){
    string s;
    for(int i=0;i<3;i++)getline(cin,s);
    Poly a,b,c,d;
    multiply(a,b);
    multiply(c,d);
    int n=0,m=0;
    for(int i=0;i<sizeP;i++)if(ans[i]){
        n++;
        if(ans[i]<0){
            if(++m<15){for(int x:decode(i))cout<<x<<" "; cout<<": "<<(long long)ans[i]<<"\n";}
        }
    }
    cout<<"support "<<n<<" negative "<<m<<endl;
    for(int i=sizeP-1;i>=0;--i){}
    for(int k=dims[0]-1;k>0;--k){
        for(int i=k;i<sizeP;i+=dims[0])if(ans[i]<0){
            int j=i-1+idx({0,0,0,0,1});
            if(false)throw runtime_error("out of range");
            ans[i-1]+=2*ans[i];ans[i]=0;
        }
    }
    n=0;m=0;for(int i=0;i<sizeP;i++)if(ans[i]){n++;if(ans[i]<0){if(++m<12){for(int x:decode(i))cout<<x<<" ";cout<<": "<<(long long)ans[i]<<"\n";}}}
    cout<<"after "<<n<<" negative "<<m<<endl;
}
