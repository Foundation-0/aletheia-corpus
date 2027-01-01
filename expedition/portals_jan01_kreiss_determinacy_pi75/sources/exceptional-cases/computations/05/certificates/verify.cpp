// E7 certificate reader. g++ -O3 -std=c++17 -march=native verify.cpp -o verify
// Feed uncompressed 42-byte records on standard input. Optional argument:
// file of uint16_t[21] sorted inputs for this chunk, in native byte order.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#if defined(__AVX512VNNI__)
#include <immintrin.h>
#endif
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using P=std::array<unsigned char,21>;
using I=std::array<short,21>;
using R=std::array<P,2>;
static bool lattice(P const&v) {
    int t=0;
    for(int j:{1,4,6}) t+=v[j]+v[7+j]+v[14+j];
    return (t%2==0);
}
// Check inequalities for 16 *points* at once, by contrast with the
// writer, which vectorizes across rows. No preliminary slack filter.
static void checkCone(std::vector<I> const&rows,std::vector<P> const&pts,bool onFace) {
#if defined(__AVX512VNNI__)
    std::vector<std::array<uint32_t,6>> coeff(rows.size());
    for(size_t i=0;i<rows.size();i++)for(int j=0;j<21;j++)
        coeff[i][j/4]|=uint32_t(uint8_t(rows[i][j]))<<(8*(j%4));
#endif
    for(size_t start=0;start<pts.size();start+=16) {
        size_t n=std::min<size_t>(pts.size()-start,16);
#if defined(__AVX512VNNI__)
        alignas(64) unsigned char trans[6][16][4]{};
        for(size_t t=0;t<n;t++)for(int j=0;j<21;j++)
            trans[j/4][t][j%4]=pts[start+t][j];
        __m512i X[6];
        for(int j=0;j<6;j++) X[j]=_mm512_load_si512(trans[j]);
        unsigned zeros=0;
        for(auto const& c:coeff) {
            __m512i d=_mm512_setzero_si512();
            #pragma GCC unroll 6
            for(int j=0;j<6;j++) {
                d=_mm512_dpbusd_epi32(d,X[j],_mm512_set1_epi32(c[j]));
            }
            assert(!_mm512_cmplt_epi32_mask(d,_mm512_setzero_si512()));
            if(onFace) zeros|=_mm512_cmpeq_epi32_mask(d,_mm512_setzero_si512());
        }
        if(onFace)assert((zeros & ((1u<<n)-1))==((1u<<n)-1));
#else
        for(size_t t=0;t<n;t++) {
            bool zero=false;
            for(auto const&a:rows) {
                int u=std::inner_product(a.begin(),a.end(),pts[start+t].begin(),0);
                assert(u>=0);
                zero|=(u==0);
            }
            assert(!onFace||zero);
        }
#endif
    }
}
int main(int argc,char**argv) {
    std::ifstream f("E7"); std::vector<I> rows; I a;
    while(f>>a[0]){
        for(int j=1;j<21;j++) f>>a[j];
        assert(f);for(auto v:a)assert(-24<=v && v<=24);
        rows.push_back(a);
    }
    assert(f.eof() && rows.size()==396120);
    std::vector<P> all,bdy,left,right,residue; R rec;
    P blank{},tag{}; tag.fill(255);
    const P target={0,3,0,0,0,0,3, 2,0,0,1,0,0,0, 2,0,0,1,0,0,0};
    for(;;){
        size_t k=fread(&rec,1,42,stdin);
        if(k==0){assert(feof(stdin));break;}
        assert(k==42);
        auto x=rec[0],y=rec[1];
        assert(x!=blank && lattice(x)); all.push_back(x);
        if(y==blank){bdy.push_back(x); continue;}
        if(y==tag){assert(x==target);residue.push_back(x);continue;}
        P z=x;for(int j=0;j<21;j++){assert(z[j]>=y[j]);z[j]-=y[j];}
        assert(z!=blank && lattice(y)&&lattice(z));
        left.push_back(y);right.push_back(z);
    }
    assert(!all.empty());std::sort(all.begin(),all.end());
    assert(std::adjacent_find(all.begin(),all.end())==all.end());
    if(argc==2){
        std::ifstream input(argv[1],std::ios::binary);
        for(auto const&pt:all){
            uint16_t v[21];input.read((char*)v,sizeof(v));assert(input);
            assert(std::equal(pt.begin(),pt.end(),v));
        }
        assert(input.peek()==EOF);
    }
    size_t decomposed=right.size();
    for(auto list:{&left,&right}){
        std::sort(list->begin(),list->end());
        list->erase(std::unique(list->begin(),list->end()),list->end());
        checkCone(rows,*list,false);
    }
    checkCone(rows,bdy,true);checkCone(rows,residue,false);
    std::cout<<all.size()<<" "<<bdy.size()<<" "<<decomposed<<" "<<residue.size()<<std::endl;
}
