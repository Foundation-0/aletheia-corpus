#include "spheremap.hpp"
#include "codec.hpp"
#define main projection_test_main
#include "projection.cpp"
#undef main

int main() {
  std::mt19937 rng(23951);
  std::size_t count=0;
  unsigned cases=0;
  double worst=0;
  for(unsigned bits:{3,4}) for(unsigned i=0;i<8;++i) {
    unsigned rows=12+(i%4)*24, cols=192;
    std::vector<double> x(rows*cols);
    for(auto &v:x) v=(int(rng()%100001)-50000)/32768.;
    if(i>=4) x[1]*=100;
    const auto sm=sm4::quantize(x,rows,cols,bits,false,rng());
    sphere::Bytes ids;
    for(std::size_t g=0;g<sm.meta.size();++g) {
      auto z=sm4::unpack(sm.data.data()+8*g*bits,8*bits,bits);
      ids.insert(ids.end(),z.begin(),z.end());
    }
    auto bytes=sphere::pack_lut(rows,cols,bits,sm.seed,sm.meta,ids);
    auto p=sphere::parse_lut(bytes);
    expect(p.meta()==sm.meta && p.data()==sm.data,"lut bytes");
    double abs_max=0;
    auto check64=[&](auto a,auto b){
      expect(a.size()==b.size(),"shape");
      for(std::size_t j=0;j<a.size();++j) {
        abs_max=std::max(std::abs(a[j]-b[j]),abs_max);
        ++count;
      }
      expect(abs_max<1.e-11,"precision");
      ++cases;
    };
    check64(decode64(bytes,p),sm4::dequantize(sm));
    const auto w=codec::pack(x,bits,false);
    auto m=sphere::parse_w80(w.bytes,rows,cols);
    check64(decode64(w.bytes,m),codec::unpack(w));
    worst=std::max(worst,abs_max);
  }
  std::cout << "independent_encoder_packets=" << cases << " weights=" << count << " max_abs_diff=" << worst << '\n';
}
