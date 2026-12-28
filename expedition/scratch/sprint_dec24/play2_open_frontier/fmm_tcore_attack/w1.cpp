// Independent support test using intersections of translated Hamming balls.
// On a prefix of the domain, equal columns are consecutive. Split each
// block into zeros followed by ones when appending a row.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Word=uint64_t;
int bound[256], imageRow[256], length, dimension;
Word allowed[10][64][1024];
long long counts[9];
void extend(int depth, int size, unsigned equalNext) {
    ++counts[depth];
    if(depth==dimension) return;
    vector<int> q(size);
    for(int i=0;i<size;++i) q[i]=i;
    sort(q.begin(),q.end(),[&](int a,int b){return bound[size+a]>bound[size+b];});
    // For length 16, after five rows, build lists for three independent
    // cosets, then test their sums directly.
    bool join=(depth==5 && dimension==8);
    vector<int> list[3];
    for(int h=0;h<(join?3:1);++h) {
        int start=size<<h;
        if(h) sort(q.begin(),q.end(),[&](int a,int b){return bound[start+a]>bound[start+b];});
        for(int j=0;j<(1<<(length-6));++j) {
            Word bits=~Word(0);
            for(int i:q) {
                int offset=imageRow[i];
                bits &= allowed[bound[start+i]][offset&63][j^(offset>>6)];
                if(!bits) break;
            }
            while(bits) {
                int x=(j<<6)+__builtin_ctzll(bits);
                bits &= bits-1;
                if(!h && (x & ~(x>>1) & equalNext)) continue;
                if(join) list[h].push_back(x);
                else {
                    for(int i=0;i<size;++i) imageRow[size+i]=x^imageRow[i];
                    extend(depth+1,2*size,equalNext & ~(x^(x>>1)));
                }
            }
        }
        if(join && list[h].empty()) return;
    }
    if(!join) return;
    auto fits=[&](int coset,int x) {
        for(int i=0;i<size;++i)
            if(__builtin_popcount(x^imageRow[i])<bound[coset+i]) return false;
        return true;
    };
    for(int x:list[0]) for(int y:list[1]) {
        if(!fits(96,x^y)) continue;
        for(int z:list[2])
            if(fits(160,x^z)&&fits(192,y^z)&&fits(224,x^y^z)) ++counts[8];
    }
}
int main() {
    for(int w=0;w<=9;++w) for(int u=0;u<64;++u)
        for(int v=0;v<65536;++v) if(__builtin_popcount(u^v)>=w)
            allowed[w][u][v/64] |= Word(1)<<(v%64);
    while(cin>>length>>dimension) {
        if(!((length==16 && dimension==8)||(length==12 && dimension==7))) return 2;
        for(int i=0;i<(1<<dimension);++i)
            if(!(cin>>bound[i]) || bound[i]<0 || bound[i]>9) return 3;
        fill(counts,counts+9,0);
        extend(0,1,(1u<<(length-1))-1);
        for(int i=0;i<=dimension;++i) cout<<counts[i]<<' ';
        cout<<endl;
        if(counts[dimension]) return 1;
    }
}
