#!/usr/bin/env python3
"""Exploratory native replay. Build only in a temporary campaign subdirectory."""
import bz2
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
src = root / "dssc_stage2_neural_cpp20"
dest = root / "stage2_surprise_replay"
code = (src / "dssc_stage2_neural.cpp").read_text()


def change(before, after):
    global code
    if code.count(before) != 1:
        raise ValueError(before)
    code = code.replace(before, after)


# Preserve private candidates and the boundary between row and soft requests.
change('Tokens final{};', '''Tokens final{};
    std::array<Tokens,K> candidate{};
    std::array<unsigned,K> hard{};''')
change('std::vector<int> requests;', '''result.candidate[tick]=next.x;
        std::vector<int> requests;''')
change('if(mode==1 || mode==2 || full)', '''size_t hard=requests.size();
            if(mode==1 || mode==2 || full)''')
change('int p=requests[j];','''int p=requests[j];
                if(size_t(j)<hard) result.hard[tick]|=1u<<p;''')
change('time=Clock::now();\n    for(size_t j=0;j<test.size();++j)', '''time=Clock::now();
    std::array<DStats,4> extra{};
    std::ofstream log("discrete"+std::to_string(seed));
    log.exceptions(std::ios::badbit|std::ios::failbit);
    for(size_t j=0;j<test.size();++j)''')
change('for(int arm=0;arm<3;++arm) accumulate(res.arm[arm],decode(model,a,arm,rs));',r'''
        for(int b:a.parity) log<<b;
        for(int arm=0;arm<3;++arm) {
            auto d=decode(model,a,arm,rs);
            accumulate(res.arm[arm],d);
            if(!arm) for(int c:d.final) log<<c;
            if(arm==1) for(auto *r:{&d,&dense}) for(int k=0;k<K;++k) {
                log<<' ';
                for(int c:r->candidate[k]) log<<c;
                for(int c:r->states[k].x) log<<c;
                unsigned latch=0;
                for(int p=0;p<L;++p) if(r->states[k].latch[p]) latch|=1u<<p;
                log<<' '<<latch<<' '<<r->hard[k];
            }
        }
        log<<'\n';''')

# Full without soft requests, its own matched null, Full without bans, U with bans.
change('mode==3 || mode==5','mode==3 || mode==5 || mode==6 || mode==7')
change('if(relay) next.banned[p]', 'if((relay && mode!=7) || mode==8) next.banned[p]')
change('full || mode==1)', 'full || mode==1 || mode==8)')
change('if(mode==1) for', 'if(mode==1 || mode==8) for')
change('if(mode==1 || mode==2 || full)', 'if(mode==1 || mode==2 || mode==8 || (full && mode!=6))')
change('accumulate(res.arm[3],dense);', '''auto h=decode(model,a,6,rs);
        accumulate(extra[0],h);
        accumulate(extra[1],decode(model,a,4,rs,h.budget));
        accumulate(extra[2],decode(model,a,7,rs));
        accumulate(extra[3],decode(model,a,8,rs));
        accumulate(res.arm[3],dense);''')
change('res.eval_seconds=elapsed(time); return res;\n}\n\nstruct Pair',r'''
    std::ofstream ab("ab"+std::to_string(seed));
    ab.exceptions(std::ios::badbit|std::ios::failbit);
    int id=0;
    for(const auto& s:extra) ab<<seed<<','<<id++<<','<<s.violations<<','<<s.flips<<','
        <<s.resets<<','<<s.released<<','<<s.wrong<<','<<s.exact<<'\n';
    res.eval_seconds=elapsed(time); return res;
}

struct Pair''')

# Bit 1 Honeycomb, 2 Reynolds-Orr, 4 Hone. Probe the unguarded network.
change('FlowStats flow_eval(',r'''
struct Extra {
    double first=0,last=0,arc=0,zero=0;
    double skew[2]{},jac[2]{};
    void measure(const Velocity& net,const FCache& f,int b) {
        std::array<Vec,D> columns{};
        for(int i=0;i<D;++i) {
            Vec e{}; e[i]=1; columns[i]=net.jvp(f,e);
        }
        for(int i=0;i<D;++i) for(int j=0;j<D;++j) {
            double x=columns[i][j], y=columns[j][i];
            skew[b]+=(x-y)*(x-y)/4; jac[b]+=x*x;
        }
    }
    // Equal-length intervals on the accepted polygon. Score chord angles.
    void resample(const std::array<Vec,17>& points,int n) {
        double l[17]{};
        for(int i=1;i<=n;++i)
            l[i]=l[i-1]+std::sqrt(norm2(shifted(points[i],points[i-1],-1)));
        if(!(l[n]>0)) throw std::runtime_error("zero path");
        Vec prev=points[0],d{};
        for(int k=1,j=1;k<=n;++k) {
            double u=l[n]*k/n;
            while(j<n && l[j]<u) ++j;
            if(l[j]==l[j-1]) throw std::runtime_error("zero segment");
            Vec v=shifted(points[j-1],shifted(points[j],points[j-1],-1),
                          (u-l[j-1])/(l[j]-l[j-1]));
            Vec step=shifted(v,prev,-1);
            if(!(norm2(step)>0)) throw std::runtime_error("zero chord");
            if(k>1) arc+=(1-std::clamp(dot(step.data(),d.data(),D)/
                std::sqrt(double(norm2(step))*norm2(d)),-1.,1.))/(n-1);
            prev=v; d=step;
        }
    }
};
FlowStats flow_eval(''')
change('bool laminar,float beta) {','bool laminar,float beta,int bits=7,Extra* ex=nullptr) {')
change('Vec x=a.z, previous{}','std::array<Vec,17> points{a.z}; Vec x=a.z, previous{}')
change('if(laminar && k &&', '''if(ex && k==nfe/2) {
                ex->measure(net,f,0);
                Vec mid{};
                for(int i=0;i<D;++i) mid[i]=(a.z[i]+a.y[i])/2;
                FCache oracle; net.forward(mid,t,oracle); ex->measure(net,oracle,1);
            }
            if(laminar && (bits&3) && k &&''')
change('if(q>1e-10f)', 'if((bits&2) && q>1e-10f)')
change('if(laminar) {\n                // Hone','if(laminar && (bits&4)) {\n                // Hone')
change('curvature+=1-std::clamp(cosine,-1.0,1.0);', '''double turn=1-std::clamp(cosine,-1.0,1.0);
                curvature+=turn;
                if(ex && k==1) ex->first+=turn;
                if(ex && k==nfe-1) ex->last+=turn;''')
change('path+=length;', '''if(ex) { points[k+1]=candidate; ex->zero+=length<=1e-10; }
            path+=length;''')
change('endpoints.push_back(x);','if(ex) ex->resample(points,nfe);\n        endpoints.push_back(x);')
change('const Ring& ring,bool train_only)', 'const Ring& ring,bool train_only,bool swap_loss=false)')
change('lambda=laminar?', 'lambda=(laminar!=swap_loss)?')
change('res.eval_seconds=elapsed(time); return res;\n}\n\ntemplate',r'''
    int id=2*int(laminar)+int(laminar!=swap_loss);
    std::ofstream out("flow"+std::to_string(id)+std::to_string(seed));
    out.exceptions(std::ios::badbit|std::ios::failbit);
    out<<std::setprecision(17);
    for(int n:{8,16}) for(int bits=0;bits<8;++bits) {
        if(id!=3 && bits!=0 && bits!=7) continue;
        Extra ex;
        auto s=flow_eval(model,test,ring,seed,n,true,(bits&1)?0.2f:0.f,bits,&ex);
        out<<seed<<','<<id<<','<<n<<','<<bits<<','<<res.final<<','<<s.mse<<','
           <<s.curvature<<','<<s.excess<<','<<s.curl_rms<<','<<ex.first/N2Test
           <<','<<ex.last/N2Test<<','<<ex.arc/N2Test<<','<<ex.zero;
        for(int i=0;i<2;++i) out<<','<<std::sqrt(ex.skew[i]/N2Test)
                               <<','<<std::sqrt(ex.jac[i]/N2Test)
                               <<','<<std::sqrt(ex.skew[i]/ex.jac[i]);
        out<<'\n';
    }
    res.eval_seconds=elapsed(time); return res;
}

template''')
change('double seconds2=elapsed(phase);','''#pragma omp parallel for schedule(dynamic,1) num_threads(8)
        for(int j=0;j<Seeds*2;++j) n2(j/2,j%2,ft[j/2],fe[j/2],ring,false,true);
        double seconds2=elapsed(phase);''')

with tempfile.TemporaryDirectory(dir=root) as name:
    tmp = Path(name)
    (tmp/'probe.cpp').write_text(code)
    flags = '-std=c++20 -O3 -march=native -fopenmp -ffp-contract=off -Wall -Wextra -Werror'
    subprocess.run(['g++', *flags.split(), 'probe.cpp', '-o', 'probe'], cwd=tmp,
                   env=dict(os.environ, TMPDIR=name), check=True)
    subprocess.run(['./probe', 'replica'], cwd=tmp, check=True)
    for ext in ['json','splits']:
        if (tmp/f'replica.{ext}').read_bytes() != (src/f'run1.{ext}').read_bytes():
            raise ValueError(f'W19 {ext} mismatch')
    dest.mkdir(exist_ok=True)
    data = b''.join((tmp/f'discrete{i}').read_bytes() for i in range(5))
    (dest/'scans.txt.bz2').write_bytes(bz2.compress(data))
    (dest/'discrete.csv').write_text('seed,id,violations,flips,resets,released,wrong,exact\n' +
                                     ''.join((tmp/f'ab{i}').read_text() for i in range(5)))
    header = ('seed,id,nfe,bits,weights,mse,turn,excess,curl,first,last,arc,zero,'
              'omega,jac,ratio,teacher_omega,teacher_jac,teacher_ratio\n')
    (dest/'flow.csv').write_text(header + ''.join(f.read_text() for f in sorted(tmp.glob('flow*'))))
    print('PASS W19 science and manifest byte parity')
