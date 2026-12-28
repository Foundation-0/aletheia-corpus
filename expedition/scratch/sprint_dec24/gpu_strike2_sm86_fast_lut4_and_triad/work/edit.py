from pathlib import Path
p=Path('src/cuda/bench.cu')
s=p.read_text().replace('#include <cstdlib>','#include <cstdlib>\n#include <chrono>')
s=s.replace('namespace {','''namespace {
using Callback=void(*)(const char*,int,double,double,double,std::size_t);
Callback report;
double e32, e64;
void diff(float out,float single,double wide) {
    e32=std::max(e32,std::abs(double(out)-single));
    e64=std::max(e64,std::abs(double(out)-wide));
}''')
s=s.replace('name, Run','name, std::size_t bytes, Run').replace('constexpr int reps=96;', 'e32=e64=0; constexpr int reps=256;').replace('i<8;', 'i<50;')
s=s.replace('float us[7];\n    for (float& r : us) {','''std::vector<double> us;
    auto start=std::chrono::steady_clock::now();
    report(name.c_str(),0,0,0,0,0);
    do {''').replace('r=ms*1000/reps;\n    }','''us.push_back(double(ms)*1000/reps);
    } while (std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<1.25);
    std::sort(us.begin(),us.end());
    report(name.c_str(),int(us.size()*reps),us[us.size()/2],e32,e64,bytes);''')
s=s[:s.index('    std::sort(us,us+7)')]+'}\n\n'+s[s.index('void projection'):]
s=s.replace('    for (unsigned batch','    const auto w=sphere::detail::unpack(p);\n    for (unsigned batch')
s=s.replace('measure(desc,[&]', '''const auto bytes=(p.data().size()+2*p.meta().size())*batch/Trial::experts+
            4ull*batch*(rows+cols+1);
        measure(desc,bytes,[&]''')
s=s.replace('for (unsigned i=0; i<rows*batch; ++i)','''for (std::size_t i=0; i<std::size_t(rows)*batch; ++i) {
                const auto b=i/rows, r=std::size_t(f.route[b])*rows+i%rows;
                double ref=0;
                for (std::size_t k=0;k<cols;++k) ref+=double(w[r*cols+k])*f.x[b*cols+k];
                diff(out[i],f.expected[i],ref);
            }
            for (std::size_t i=0; i<std::size_t(rows)*batch; ++i)''')
s=s.replace('"dense",[&]', '''"dense",4ull*(4*a.q.size()+a.beta.size()+a.omega.size()+
        (gated?a.clock.size():0)+a.n),[&]''')
s=s.replace('        if (label.read()', '''        for (std::size_t j=0;j<out.size();++j) diff(out[j],float(expected.y[j]),expected.y[j]);
        if (label.read()''')
s=s.replace('int main() try {','extern "C" int original(Callback cb) try {\n    report=cb;').replace('warmup=8 rounds=7 launches=96','warmup=50 launches=256 per round')
p.write_text(s)
