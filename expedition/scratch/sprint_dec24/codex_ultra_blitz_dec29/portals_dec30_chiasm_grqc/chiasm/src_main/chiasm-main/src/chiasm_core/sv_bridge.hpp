#pragma once
#include <deque>
#include <queue>
#include "sv_fragments.hpp"

namespace chiasm::junction::fragment {

// Two paths can overlap by the same word that nominated one of them.
// For a join independent of that nomination, the two disjoint ends
// must each identify their source. With D observed copies plus the
// reference, at most (D+1)(2H+1) library starts are compared to each
// query start. The independent-base probability of either accidental
// anchor is bounded by twice that product times 4^-n. Use the same
// junction odds for spurious overlaps and for losing a real overlap.
inline int overlap(const ChannelModel& cm,bool haploid) {
    const double L=cm.mean_rlen,depth=cm.median_depth/(haploid?1.:2.);
    const double starts=(1.+cm.median_depth)*(2*halo(cm)+1);
    const double logRisk=std::log(2.*starts)+cm.junction_log_odds;
    int word=1;
    while(word<=L && logRisk+std::log(L-word+1.)>word*std::log(4.)) ++word;
    const double trials=std::log(std::max(L,cm.ins_mean));
    const auto enough=[&](int k) {
        const double mean=depth*(L-k)/L*std::pow(1.-substitution(cm),k+1);
        const double f=cm.phi_depth;
        return trials+cm.junction_log_odds<=(f?std::log1p(f*mean)/f:mean);
    };
    int a=2*word,b=std::max(a,int(std::ceil(L))-1);
    while(a<b) {
        const int k=std::midpoint(b,a);
        if(enough(k)) a=k;
        else b=k-1;
    }
    return a;
}

using Walks=std::map<std::string,double>;

// Each observed k-word start has a left and a right history. The same
// physical start serves both orientations. Split on every unknown letter:
// no edge, history or reference anchor may cross such a break.
class Starts {
public:
    static constexpr int supplied=-1;
    struct Vertex {
        int next[4]{-1,-1,-1,-1};
        int head=-1,count=0,prior=0,owner=supplied;
        bool anchor() const { return owner==-2 && prior==1; }
    };
    struct Occurrence { int part,word,link; };
    struct Run { int from,first,after,owner; };
    const int k;
    std::vector<Vertex> vertices;
    std::vector<Run> runs;
    std::vector<Occurrence> points;
    std::vector<int> guide;
    std::string text,mirror;
    Starts(const std::vector<Read>& reads,std::span<const size_t> ids,int width,std::string_view ref):k(width) {
        if(k<1)throw std::invalid_argument("Nonpositive overlap");
        size_t n=ref.size(),starts=ref.size();
        for(auto i:ids) {
            const size_t len=reads[i].bases.size();
            n+=len;
            if(len>=size_t(k))starts+=len+1-k;
        }
        if(n>=size_t(std::numeric_limits<int>::max()))throw std::length_error("Local library too long");
        text.resize(n);int written=0;
        points.reserve(starts);
        runs.reserve(ids.size()+1);
        guide.assign(ref.size(),-1);
        std::unordered_map<std::string_view,int> dictionary;
        auto append=[&](std::string_view bases,int source) {
            int first=written,a=0;
            for(int j=0;j<=int(bases.size());++j) {
                int c=j<int(bases.size())?base2idx(bases[j]):-1;
                if(c>=0) {text[written++]=idx2base(c);continue;}
                const int last=written;
                if(last-first>=k) {
                    const int part=int(runs.size());
                    runs.push_back({first,int(points.size()),int(points.size())+(last-first-k+1),source});
                    int v=-1;
                    for(int p=first;p<=last-k;++p) {
                        const int code=base2idx(text[p+k-1]);
                        int w=v<0?-1:vertices[v].next[code];
                        if(w<0) {
                            auto [it,fresh]=dictionary.try_emplace(std::string_view(text.data()+p,k),int(vertices.size()));
                            if(fresh)vertices.emplace_back();
                            w=it->second;
                            if(v>=0)vertices[v].next[code]=w;
                        }
                        auto& x=vertices[w];
                        const int t=int(points.size());
                        if(source==supplied) {guide[a+p-first]=t;++x.prior;}
                        else {
                            if(!x.count)x.owner=source;
                            else if(x.owner!=source)x.owner=-2;
                            ++x.count;
                        }
                        points.push_back({part,w,x.head});x.head=t;v=w;
                    }
                }
                a=j+1;first=last;
            }
        };
        for(auto i:ids) {
            if(reads[i].molecule>size_t(std::numeric_limits<int>::max()))
                throw std::length_error("Too many local template identities");
            append(reads[i].bases,int(reads[i].molecule));
        }
        append(ref,supplied);
        dictionary.clear();
        text.resize(written);
        mirror.assign(text.rbegin(),text.rend());
    }
    const Run& run(int i)const{return runs[points[i].part];}
    int owner(int i)const{return run(i).owner;}
    std::string_view history(int i,bool backward)const {
        const auto& x=run(i);
        const int offset=i-x.first,p=x.from+offset;
        if(backward)return {text.data()+p,size_t(k+x.after-i-1)};
        return {mirror.data()+mirror.size()-(p+k),size_t(k+offset)};
    }
    int letter(int i,bool backward)const {
        const auto& x=run(i);
        const int p=x.from+(i-x.first);
        if(backward)return x.first<i?base2idx(text[p-1]):-1;
        return i+1<x.after?base2idx(text[p+k]):-1;
    }
    int limit(int i,bool backward)const {
        if(i<0)return -1;
        const auto& x=run(i);
        return backward?x.after-i-1:i-x.first;
    }
};

// On either side of a lexicographic insertion point, common-prefix
// length cannot increase with distance. Thus the nearest neighbors
// suffice, and excluding one molecule just skips its adjacent run.
// An upper bound from available history lengths avoids sorting if the
// physical witnesses already realize the three maxima exactly.
class Histories {
    struct Rank {
        struct Distinct {int prev,next;};
        std::vector<int> guide,reads;
        std::vector<Distinct> other;
    };
    std::vector<Rank> ranks;
public:
    struct Arm {
        int count=0,any=-1,first=-1,second=-1,rank=-1;
    };
    using Fan=std::array<Arm,4>;
    struct Match {int point,all,single,repeat;};
    const Starts& index;
    const bool reverse;
private:
    std::vector<int> known;
    std::vector<Fan> built;
    int limit(int p)const{return index.limit(p,reverse);}
    std::string_view extra(int p)const{return index.history(p,reverse).substr(index.k);}
    void arrange(int v,int c,Arm& edge){
        edge.rank=int(ranks.size());
        auto& r=ranks.emplace_back();
        for(int p=index.vertices[v].head;p>=0;p=index.points[p].link)
            if(index.letter(p,reverse)==c)(index.owner(p)==Starts::supplied?r.guide:r.reads).push_back(p);
        auto order=[&](int a,int b){return extra(a)<extra(b);};
        std::sort(r.guide.begin(),r.guide.end(),order);
        std::sort(r.reads.begin(),r.reads.end(),order);
        r.other.resize(r.reads.size());
        for(int i=0;i<int(r.reads.size());) {
            int j=i+1;
            while(j<int(r.reads.size())&&index.owner(r.reads[i])==index.owner(r.reads[j]))++j;
            for(int t=i;t<j;++t)r.other[t]={i-1,j};
            i=j;
        }
    }
    template<class Consider>
    void neighbors(const std::vector<int>& positions,const std::vector<Rank::Distinct>* other,
                   std::string_view query,Consider offer) const {
        const int n=int(positions.size());
        const int j=int(std::lower_bound(positions.begin(),positions.end(),query,
            [&](int a,auto b){return extra(a)<b;})-positions.begin());
        auto check=[&](int i){
            if(i<0||i>=n)return;
            const int p=positions[i];
            auto text=extra(p);
            int k=0,h=int(std::min(query.size(),text.size()));
            while(k<h&&text[k]==query[k])++k;
            offer(p,k);
        };
        check(j-1);check(j);
        if(other){
            if(j)check((*other)[j-1].prev);
            if(j<n)check((*other)[j].next);
        }
    }
public:
    Histories(const Starts& x,bool backward):index(x),reverse(backward),known(x.vertices.size(),-1){}
    std::string_view key(int point,int length)const {
        return index.history(point,reverse).substr(0,length);
    }
    Fan& outgoing(int v){
        if(known[v]>=0)return built[known[v]];
        known[v]=int(built.size());
        auto& row=built.emplace_back();
        for(int p=index.vertices[v].head;p>=0;p=index.points[p].link) {
            const int c=index.letter(p,reverse);
            if(c<0)continue;
            auto& arm=row[c];
            ++arm.count;
            const int h=limit(p);
            if(h>limit(arm.any))arm.any=p;
            const int owner=index.owner(p);
            if(owner==Starts::supplied)continue;
            if(h>limit(arm.first)) {
                if(arm.first>=0 && owner!=index.owner(arm.first))arm.second=arm.first;
                arm.first=p;
            } else if(owner!=index.owner(arm.first) && h>limit(arm.second))arm.second=p;
        }
        return row;
    }
    Match support(int v,int c,Arm& arm,int point,int h,int horizon,bool branch) {
        const int cap=std::min(h,horizon-1)-index.k;
        const auto query=extra(point).substr(0,cap);
        auto best=[&](int p){return std::min(cap,limit(p));};
        int any=best(arm.any),first=best(arm.first),second=best(arm.second),source=arm.any;
        auto agrees=[&](int p,int length){
            return length<=0||query.substr(0,length)==extra(p).substr(0,length);
        };
        if(!agrees(arm.any,any)||(branch&&(!agrees(arm.first,first)||!agrees(arm.second,second)))) {
            if(arm.rank<0)arrange(v,c,arm);
            const auto& rank=ranks[arm.rank];
            any=first=second=-1;
            int name=Starts::supplied;
            auto observe=[&](int p,int n){
                if(n>any){any=n;source=p;}
                if(!branch)return;
                const int id=index.owner(p);
                if(id==Starts::supplied)return;
                if(n>first){
                    if(name!=id)second=first;
                    first=n;name=id;
                }else if(name!=id&&n>second)second=n;
            };
            neighbors(rank.reads,&rank.other,query,observe);
            neighbors(rank.guide,nullptr,query,observe);
        }
        const int next=index.k+1;
        return {source+(reverse?-1:1),next+any,next+first,next+second};
    }
};


// Sparse automaton on the reachable part of one orientation of the read
// library. A suffix class determines the possible continuations. It does
// NOT determine how much context has actually been traversed, so keep
// that length separately. Different visits to a repeat need not be merged.
class Bridge {
    struct Vertex {
        int state,length,suffix;
        size_t begin=0,end=0;
        int back=-1;
        double distance=INFINITY,remaining=INFINITY;
    };
    struct Edge { int from,to,previous,base;double cost; };
    using Rank=std::pair<double,size_t>;
    using Heap=std::priority_queue<Rank,std::vector<Rank>,std::greater<Rank>>;
    Histories& index;
    const int k,horizon;
    const double dispersion,target;
    std::vector<double> expected;
    std::vector<Vertex> nodes;
    std::vector<Edge> edges;
    std::unordered_map<std::string_view,int> slots;

    int anchor(int p) const {
        const auto& data=index.index;
        const int t=data.guide[p];
        if(t<0)return -1;
        int v=data.points[t].word;
        return data.vertices[v].anchor()?v:-1;
    }
    int locate(int point,int h) {
        auto [it,added]=slots.try_emplace(index.key(point,h),int(nodes.size()));
        if(added)nodes.push_back({point,h,index.index.points[point].word});
        return it->second;
    }
    // Let N1 and N2 count templates extending farther than the longest
    // single and replicated contexts. N1 is contained in N2. Conditional
    // on one Gamma-distributed start rate, require zero in N1 and at most
    // one in the complement. Integrating the shared rate avoids treating
    // every shorter word as another independent observation.
    double censored(int single,int repeat) const {
        const double a=expected[single],b=expected[repeat];
        double empty=dispersion?-std::log1p(b*dispersion)/dispersion:-b;
        return empty+std::log1p((b-a)/(1.+b*dispersion));
    }
    void expand(int id) {
        const int v=nodes[id].state,h=nodes[id].length,suffix=nodes[id].suffix;
        auto& row=index.outgoing(suffix);
        int degree=0;
        for(const auto& arm:row)degree+=(arm.count>0);
        if(!degree) return;
        // Only the longest continuation matters on an unbranched edge.
        double high=-INFINITY;
        const size_t start=edges.size();
        for(int c=0;c<4;++c) {
            auto& arm=row[c];
            if(!arm.count)continue;
            const auto p=index.support(suffix,c,arm,v,h,horizon,degree>1);
            const int to=locate(p.point,p.all);
            double weight=degree==1?0.:std::log(double(arm.count))+censored(p.single,p.repeat);
            high=std::max(high,weight);
            edges.push_back({id,to,nodes[to].back,c,weight});
            nodes[to].back=int(edges.size())-1;
        }
        double total=0.;
        for(size_t j=start;j<edges.size();++j) total+=std::exp(edges[j].cost-high);
        const double norm=std::log(total);
        for(size_t j=start;j<edges.size();++j) edges[j].cost=norm+(high-edges[j].cost);
        nodes[id].begin=start;
        nodes[id].end=edges.size();
    }

    // Exact shortest cost to each reachable exit, then back to each prefix.
    // A route may revisit any state. A first arrival ends the route, so a
    // deterministic cycle either has no exit or never needs to be followed.
    double distances(int start,int end,double limit) {
        double best=INFINITY;
        Heap open,back;
        nodes[start].distance=0.;
        open.emplace(0.,start);
        while(!open.empty()) {
            auto [d,v]=open.top(); open.pop();
            if(d>nodes[v].distance)continue;
            if(d>best+limit)break;
            if(nodes[v].suffix==end) {
                best=std::min(best,d);
                nodes[v].remaining=0.;
                back.emplace(0.,v);
                continue;
            }
            expand(int(v));
            for(size_t i=nodes[v].begin;i<nodes[v].end;++i) {
                const auto& e=edges[i];
                const double next=d+e.cost;
                if(next<nodes[e.to].distance) {
                    nodes[e.to].distance=next;
                    open.emplace(next,e.to);
                }
            }
        }
        while(!back.empty()) {
            auto [d,v]=back.top();back.pop();
            if(d>nodes[v].remaining)continue;
            for(int i=nodes[v].back;i>=0;i=edges[i].previous) {
                const auto& e=edges[i];
                const double next=d+e.cost;
                if(next<nodes[e.from].remaining) {
                    nodes[e.from].remaining=next;
                    back.emplace(next,e.from);
                }
            }
        }
        return best;
    }
public:
    Bridge(Histories& input,int width,const ChannelModel& cm,bool haploid)
        : index(input),k(width),horizon(std::max(k+1,int(std::ceil(cm.mean_rlen)))),
          dispersion(cm.phi_depth),target(cm.median_depth*(cm.mean_rlen-k+1)/cm.mean_rlen*
                                          std::pow(1.-substitution(cm),k)),expected(horizon+1) {
        for(int t=k;t<=horizon;++t)
            expected[t]=(cm.median_depth/(haploid?1.:2.))*std::max(0.,cm.mean_rlen-t)/cm.mean_rlen*
                          std::pow(1.-substitution(cm),t+1);
    }
    // The anchor must have exactly one position in the local reference and
    // at least two independent observations. Rank possible cuts by how well
    // their actual counts match the measured coverage of both chromosomes.
    int flank(std::string_view text,int cut,int direction) const {
        int answer=-1;
        double best=-INFINITY;
        for(int p=cut;p>=0 && p+k<=int(text.size());p+=direction) {
            int v=anchor(p);
            if(v<0)continue;
            double count=index.index.vertices[v].count;
            double score=count*std::log(target/count)+count-target;
            if(score>best){ answer=p;best=score; }
        }
        return answer;
    }
    Walks paths(std::string_view left,int x,int y,double limit) {
        Walks result;
        int first=anchor(x),last=anchor(y);
        if(first<0 || last<0 || first==last) return result;
        const int root=locate(index.index.guide[x],k);
        double optimum=distances(root,last,limit);
        if(!std::isfinite(optimum))return result;
        // At cost c, the finished mass is a lower bound on the mass of all
        // paths no less likely. An upper bound on the best remaining path
        // can only decrease. Count the next arrival provisionally, and
        // accept or reject an entire equal-cost set together.
        double accumulated=0.,rejected=INFINITY;
        const double pad=std::numeric_limits<double>::epsilon()*(1.+std::abs(optimum)+limit)*
                         std::max(size_t(1),edges.size());
        struct Prefix {int state,letter;size_t previous;double cost;};
        std::vector<Prefix> prefixes{{root,-1,0,0.}};
        std::vector<std::pair<size_t,double>> completed;
        Heap open;
        open.emplace(nodes[root].remaining,0);
        while(!open.empty()) {
            auto [lower,i]=open.top();open.pop();
            double relative=lower-optimum;
            if(relative>limit+pad || (accumulated>0. &&
               relative+std::log(accumulated+std::exp(-relative))>limit+pad)) {
                rejected=lower;break;
            }
            const auto& node=nodes[prefixes[i].state];
            const double cost=prefixes[i].cost;
            if(node.suffix==last) {
                accumulated+=std::exp(optimum-cost);
                completed.emplace_back(i,cost);
                continue;
            }
            for(size_t j=node.begin;j<node.end;++j) {
                const auto& e=edges[j];
                double next=cost+e.cost,bound=next+nodes[e.to].remaining;
                if(bound>optimum+limit+pad)continue;
                open.emplace(bound,prefixes.size());
                prefixes.push_back({e.to,e.base,i,next});
            }
        }
        for(auto [i,cost]:completed) if(cost+pad<rejected) {
            std::string s;
            for(;i;i=prefixes[i].previous) s+=idx2base(prefixes[i].letter);
            std::reverse(s.begin(),s.end());
            s.insert(0,left);
            result.emplace(std::move(s),cost-optimum);
        }
        return result;
    }
};

// The mapping decision belongs to a physical template. An unmapped mate
// may spell part of an extension in either orientation, but never supplies
// a second template. A pair with no mapping carries no local information.
class Evidence {
    struct Template { int quality=0;std::int64_t bases=0; };
    std::vector<Template> templates;
    storage::Sequenced pages;
    std::vector<Read> reads;
    std::vector<size_t> ids;
    storage::Letters keep(std::string_view v) {
        auto s = pages.get(v.size());
        if (!v.empty()) std::memcpy(s.data(), v.data(), v.size());
        return s;
    }
public:
    void add(std::string bases,size_t name,int quality,bool missing) {
        if(name>=templates.size())templates.resize(name+1);
        auto& t=templates[name];
        t.bases+=std::int64_t(bases.size());
        if(!missing)t.quality=std::max(t.quality,quality);
        if(missing) {
            reads.push_back({0,std::int64_t(bases.size()),name,keep(bases),false,true});
            reverse_complement(bases);
        }
        reads.push_back({0,std::int64_t(bases.size()),name,keep(bases),false,missing});
    }
    double exposure(double prior) const {
        double out=0.;
        for(auto t:templates) if(t.quality) {
            double error=std::pow(10.,-.1*t.quality);
            out+=t.bases*((1.-error)/(1.-error+error*std::exp(prior)));
        }
        return out;
    }
    double collect(double prior) {
        for(size_t i=0;i<reads.size();++i)
            if(templates[reads[i].molecule].quality) ids.push_back(i);
        return exposure(prior);
    }
    Walks assemble(std::string_view text,int& a,int& b,const ChannelModel& cm,
                   bool haploid,int k,double limit) const {
        int x=-1,y=-1;
        Walks forward,backward,merged;
        std::string left,right;
        Starts starts(reads,ids,k,text);
        {
            Histories index(starts,false);
            Bridge g(index,k,cm,haploid);
            x=g.flank(text,a-k,-1);
            y=g.flank(text,b,1);
            if(x<0 || y<0)return {};
            left=text.substr(x,k);
            right=text.substr(y,k);
            forward=g.paths(left,x,y,limit);
        }
        std::reverse(right.begin(),right.end());
        {
            Histories index(starts,true);
            Bridge g(index,k,cm,haploid);
            backward=g.paths(right,y,x,limit);
        }
        // Opposite orderings depend on the same molecules. Average their
        // relative probabilities; never multiply them as separate support.
        for(auto& [sequence,cost]:forward) merged.emplace(sequence,std::exp(-cost));
        for(auto& [sequence,cost]:backward) merged[std::string(sequence.rbegin(),sequence.rend())]+=std::exp(-cost);
        for(auto& [sequence,mass]:merged)mass=-std::log(.5*mass);
        a=x;b=y+k;
        return merged;
    }
};
}  // namespace chiasm::junction::fragment
