#pragma once
#include "happhase.hpp"

namespace hap {
// Which observations teach the repeat law is decided entirely by the
// reported lengths. Keep their exact values and a fragment index until the
// ranks are known. A phase calculation belongs to the selected site, not
// to every possible rank. All state here is local to one original tile.
struct RepeatRanks {
    struct Site {
        int lo, hi;
        uint8_t u, base, cp, group;
        std::array<uint8_t, 24> cx;
        size_t first, end;
    };
    struct Evidence { float error; int read; };
    struct Track { float weight; int signed_id; uint8_t machine,mapq; };
    struct Span { int lo, hi, rank, reach; };
    std::vector<Site> sites;
    std::deque<Evidence> obs;
    std::deque<uint8_t> status;
    std::vector<Track> read;
    std::vector<Span> span;
    Phaser phase;

    void index(const ChunkData& C, const Phaser& ph) {
        phase.P = ph.P;
        phase.bk = ph.bk;
        phase.bs = ph.bs;
        phase.be = ph.be;
        phase.bn = ph.bn;
        phase.nblk = ph.nblk;
        phase.ori = ph.ori;
        // Empty fragments have p=1/2, and contribute no turns. Nonempty
        // ones keep their original order, including the floating point sum
        // over distinct molecules at a site. A read on the reverse strand
        // holds the one's complement of the index, so zero is encodable.
        std::vector<int> id(ph.ev.size());
        phase.ev.emplace_back();
        for (size_t i = 0; i < ph.ev.size(); ++i)
            if (!ph.ev[i].empty()) {
                id[i] = (int)phase.ev.size();
                phase.ev.push_back(ph.ev[i]);
            }
        read.reserve(C.rd.size());
        for (const auto& r : C.rd) {
            const int f = id[r.frag];
            read.push_back({r.w, r.rev ? ~f : f,r.mc,r.mapq});
            // A turn requires support on both sides. Include all such
            // fragments, even those not reporting a length at this site.
            if (phase.ev[f].size() > 1) span.push_back({r.from(), r.to(), f, 0});
        }
        std::sort(span.begin(), span.end(), [](const Span& a, const Span& b) {return a.lo < b.lo;});
        int peak = 0;
        for (auto& s : span) s.reach = peak = std::max(peak, s.hi);
    }

    double turn = 0, mu[2]{};
    void gather(const ChunkData& C, const Model& md, const GPrior& gp, const Phaser& ph,
                const std::vector<const Model*>& lab) {
        // Learning sees a chart before ancestry inference: every local
        // rate is then the current genome rate. Keep that generation,
        // even if a different one has been fitted by the time we select.
        turn=md.turn;mu[0]=gp.mu[0];mu[1]=gp.mu[1];
        const size_t nm=lab.size();
        std::vector<std::vector<TO>> sorted(nm);
        std::vector<std::vector<int>> source(nm);
        constexpr int range = KD + TG;
        static_assert(2 * range < 128);
        const int W = C.we - C.wb;
        for (const Tract& T : C.tr) {
            const int gs=T.s+C.wb, ge=T.e+C.wb;
            if (gs<C.beg || gs>=C.end || T.s<8 || T.e+8>=W) continue;
            const int cp=(T.e-T.s)/T.u;
            if(cp>=KC || C.rb[T.s]>3)continue;
            for(auto& x:source)x.clear();
            for(int i:C.covering(gs-5,ge+5))source[C.rd[i].mc].push_back(i);
            size_t most=0;
            for(size_t m=0;m<nm;++m){
                tract_obs(C,*lab[m],nullptr,T,source[m],sorted[m]);
                most=std::max(most,sorted[m].size());
            }
            if(most<4 || most>=400)continue;
            const size_t first=obs.size();
            double n=0,d=0;
            for(const auto& rows:sorted)for(const TO& x:rows){
                obs.push_back({x.me,x.ri});
                status.push_back((uint8_t)(x.d+range+(x.cens?128:0)));
                if(!x.cens || x.d>0) ++n,d+=x.d!=0;
            }
            uint8_t group=d==0?0:d<0.1*n?1:d<0.25*n?2:3;
            sites.push_back({gs,ge,(uint8_t)T.u,(uint8_t)unit_code(C.rb.data(),T),
                             (uint8_t)cp,group,C.flanks(T),first,obs.size()});
        }
        if(!sites.empty())index(C,ph);
    }

    void append(const Site& s,const std::vector<const Model*>& lab,
                std::vector<std::vector<TLoc>>& rows,int tile,double many,double w) const {
        const int a=s.lo,b=s.hi,block=phase.block_at(a,b);
        TLoc common;
        common.u=s.u;common.base=s.base;common.cp=s.cp;common.pos=(a+b)/2;
        common.cx=s.cx;common.chunk=tile;common.many=many;common.w=w;
        const auto z=phase.share(a,b,block,turn);
        const double h=mu[0]/(z[0]+z[1]);
        common.br={h*z[0],h*z[1],mu[1]};
        if(lab.size()==1)for(int t=0;t<NTURN;++t){
            const auto x=phase.share(a,b,block,TURN[t]);
            common.qg[t]=(float)(x[0]/(x[0]+x[1]));
        }
        std::vector<int> covering;
        auto j=std::lower_bound(span.begin(),span.end(),b+5,[](const Span& x,int y){return x.lo<y;});
        while(j!=span.begin()){
            const auto& r=*--j;
            if(r.reach<=a-5)break;
            if(r.hi>a-5)covering.push_back(r.rank);
        }
        common.turns=phase.lost(std::move(covering),phase.block_at(a-2,b+2),a-2,b+2);
        size_t next=s.first;
        for(size_t m=0;m<lab.size();++m){
            auto& L=rows[m].emplace_back(common);
            const Model& md=*lab[m];
            L.lost=md.misphased(L.turns);
            const size_t first=next;
            while(next<s.end && read[obs[next].read].machine==m)++next;
            double mapq=0;
            L.o.reserve(next-first);
            for(size_t i=first;i<next;++i){
                TO x;
                x.ri=obs[i].read;x.me=obs[i].error;
                x.d=(int)(status[i]&127)-KD-TG;
                x.cens=status[i]>>7;
                const auto r=read[x.ri];
                x.st=r.signed_id<0;
                x.cls=slip_class(s.u,s.base,x.st);x.qb=md.qbin(x.me);
                x.w=std::min<double>(r.weight,1-md.eps_map);
                const int f=x.st?~r.signed_id:r.signed_id;
                x.p=x.by=phase.p(f,block,a-2,b+2);
                L.o.push_back(x);
                mapq+=r.mapq;
            }
            if(lab.size()>1)L.mq=(uint8_t)mapq_class(L.o.empty()?60.0:mapq/L.o.size());
        }
    }
};
} // namespace hap
