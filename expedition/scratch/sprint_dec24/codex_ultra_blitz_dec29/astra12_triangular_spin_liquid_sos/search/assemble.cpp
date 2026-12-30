// Offline fast generator. The checker derives the matrix in pure Python.
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using Z=int64_t;
template<class T> vector<T> readvec(int n) {
    vector<T> a(n);
    if(fread(a.data(),sizeof(T),n,stdin)!=size_t(n)) throw 1;
    return a;
}
struct edge {int a,b;};
struct word {Z coef;edge e[4];};
int main() {
    auto header=readvec<Z>(3);
    int n=header[0],m=header[1];
    Z z=header[2];
    auto v=readvec<int>(n),q=readvec<int>(n),index=readvec<int>(65536),sgn=readvec<int>(65536);
    auto words=readvec<word>(m);
    for(int i=0;i<n;i++){
        vector<Z> row(n+1);
        int s=v[i];
        for(auto &w:words){
            int u=s;
            for(auto [a,b]:w.e) u^=(((s>>a)^(s>>b))&1)*((1<<a)|(1<<b));
            row[index[u]]+=sgn[u]*w.coef;
        }
        row[i]-=z;
        for(int j=0;j<=i;j++)row[j]*=q[i];
        if(fwrite(row.data(),8,i+1,stdout)!=size_t(i+1))return 2;
    }
}
