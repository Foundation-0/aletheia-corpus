#include "spheremap.hpp"
#include "codec.hpp"
#include <cstdio>
void show(const std::vector<unsigned char>& bytes, const std::vector<double>& w) {
    std::printf("  {\n");
    unsigned i=0;
    for(auto v:bytes) {
        if(i%32==0) std::printf("    \"");
        std::printf("%02x",unsigned(v));
        if(++i%32==0) std::printf("\"\n");
    }
    if(i%32)std::printf("\"");
    std::printf(",\n    {");
    for (unsigned i=0;i<4;++i) {
        double s=0;
        for(unsigned k=0;k<w.size()/4;++k)s+=w[i*(w.size()/4)+k]*(int(k%19)-7)/16.;
        std::printf("%.17g%s",s,i==3?"":", ");
    }
    std::printf("}\n  },\n");
}
int main() {
    std::mt19937 rng(7105);
    for(unsigned bits : {3,4}) {
        sm4::Packed p{4,64,(int)bits,123456789u,false,{},{}};
        std::vector<unsigned char> bytes={'S','M','4','A',(unsigned char)bits,0,64,0,4,0,0,0,64,0,0,0,21,205,91,7,0,0,0,0};
        for(unsigned i=0;i<4;++i) {
            sm4::Codes ids;
            for(auto &id:ids) id=rng()%(1<<bits);
            sm4::pack(ids,bits,p.data);
            auto m=sm4::Word((i<<14)|sm4::gain_code(.25+i*.09375,9));
            p.meta.push_back(m);
            bytes.push_back(m&255);
            bytes.push_back(m>>8);
        }
        bytes.insert(bytes.end(),p.data.begin(),p.data.end());
        unsigned crc=~0U;
        for(std::size_t i=0;i<bytes.size();++i) {
            if(i>=20 && i<24) continue;
            crc ^= bytes[i]; for(int k=0;k<8;++k) crc=(crc>>1)^((crc&1)?0xedb88320:0);
        }
        for(int k=0;k<4;++k) bytes[20+k]=(~crc)>>(8*k);
        show(bytes,sm4::dequantize(p));
    }
    for(unsigned bits : {3,4}) {
        std::vector<double> w(bits==3?972:492);
        for(auto& x:w) x=(int(rng()%10000)-5000)/1024.;
        auto p=codec::pack(w,bits,false);
        show(p.bytes, codec::unpack(p));
    }
}
