#include "codec.hpp"
#include <cassert>
#include <iostream>
#include <chrono>

using namespace codec;
template <class F> void rejects(F f) {
    bool failed=false;
    try { f(); } catch (const std::invalid_argument&) {failed=true;}
    assert(failed);
}
int main() {
    assert(kurtosis({-1,1})==1);
    assert(kurtosis({0,0})==0);
    assert(kurtosis({1.0,1.0})==0);
    assert(kurtosis({1.,0.,-1.})==1.5);
    rejects([]{pack({},3,false);});
    rejects([]{pack({1},3,false);});
    rejects([]{pack({1,3},3,false);});
    rejects([]{pack({1,2},8,true);});
    rejects([]{pack({1,NAN},3,true);});
    rejects([]{unpack({});});
    std::mt19937 rng(42);
    for (int bits : {3,4}) for (bool vq : {false,true}) for (int n : {12,6048,80640}) {
        std::vector<double> x(n);
        auto zeros=unpack(pack(x,bits,vq));assert(zeros==x);
        for (int i=0;i<n;++i) {
            x[i]=i%2?-.5:1.;
            if (i%4<2) x[i]*=-1.;
        }
        auto exact=unpack(pack(x,bits,vq));
        for(int i=0;i<n;++i) assert(std::abs(x[i]-exact[i])<1e-4);
        for (auto& y : x) y=std::normal_distribution<>(0,.2)(rng);
        auto start=std::chrono::steady_clock::now();
        auto p=pack(x,bits,vq);
        auto y=unpack(p);
        auto end=std::chrono::steady_clock::now();
        assert(y.size()==x.size());
        double mse=0;
        for (int i=0;i<n;++i) mse+=(x[i]-y[i])*(x[i]-y[i])/n;
        assert(mse < .025);
        std::cout<<bits<<" "<<vq<<" "<<n<<" "<<p.bytes.size()<<" "<<mse<<" "<<std::chrono::duration<double>(end-start).count()<<std::endl;
        if (n>12) continue;
        for (std::size_t i=0;i<p.bytes.size();i++) {
            p.bytes[i]^=1;
            rejects([&]{unpack(p);});
            p.bytes[i]^=1;
        }
        if(!vq) {
            auto bad=p;
            bad.bytes[336]=255;
            detail::Writer out{bad,(bad.bytes.size()-4)*8};
            out.put(detail::checksum(bad),32);
            rejects([&]{unpack(bad);});
        }
        p.bytes.pop_back(); rejects([&]{unpack(p);});
    }
}
