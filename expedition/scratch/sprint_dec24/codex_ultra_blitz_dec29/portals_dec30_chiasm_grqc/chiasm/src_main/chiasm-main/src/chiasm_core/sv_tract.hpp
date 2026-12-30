#pragma once
#include "alignment_grid.hpp"
#include <algorithm>
#include <optional>
#include <tuple>
#include <bit>
#include <array>
#include <cmath>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace chiasm::junction::tract {
using View = std::string_view;
struct Step {
    int i, j, length;  // cuts in the reference and copy; positive for insertion
    bool operator==(const Step&) const = default;
};

// Spell an inferred haplotype against the reference as an assembly, not as
// another sequencing read. Use one published coordinate convention for all
// technologies: minimap2 asm5 substitution and two-piece affine gap scores
// (-A1 -B19 -O39,81 -E3,1). These scores decide *representation*, not
// support. Skip only paths proven unable to tie the best score.
using Convention=::chiasm::paths::ContigLaw;
class Alignment:private ::chiasm::paths::Grid<Convention> {
    using Parent=::chiasm::paths::Grid<Convention>;
public:
    Alignment(View ref,View alt):Parent(ref,alt){}
    std::vector<Step> scan(int offset,int margin) const {
        std::vector<Step> out;
        walk(margin,[&](int i,int j,int sign){
            const int x=i+offset,y=j+offset;
            if(!out.empty()){
                auto& t=out.back();
                if((sign<0 && t.length<0 && t.i==x+1 && t.j==y) ||
                   (sign>0 && t.length>0 && t.j==y+1 && t.i==x)){
                    t={x,y,t.length+sign};return;
                }
            }
            out.push_back({x,y,sign});
        });
        std::reverse(out.begin(),out.end());
        return out;
    }
    // The net length imbalance is delta. A path with horizontal length
    // x has vertical length delta+x, at most m-x matches, and cannot
    // pay less than one gap opening in each direction. Its offset never
    // leaves [-x,delta+x]. Never exclude an offset that can even tie.
    std::vector<Step> trace(int offset) const {
        constexpr auto hit=Convention::hit,miss=Convention::miss;
        auto gap=Convention::gap;
        if(!m)return scan(offset,0);
        const int delta=n-m;
        auto bound=[&](int x){return std::int64_t(m-x)*hit+gap(delta+x)+gap(x);};
        auto paired=[&](int i,int j) {
            const auto a=reversed[n-1-i],b=other[j];
            return a=='N'||b=='N'?0:a==b?hit:miss;
        };
        // Score every placement of a single gap with a sliding sum.
        // If all multi-gap paths are worse, tracing pairs first from
        // the right picks the earliest maximizing cut on a tie.
        std::int64_t tail=gap(delta);
        for(int j=0;j<m;++j) tail+=paired(j+delta,j);
        auto best=tail;
        int cut=0;
        if(delta)for(int j=0;j<m;++j) {
            tail+=paired(j,j)-paired(j+delta,j);
            if(tail>best) {best=tail;cut=j+1;}
        }
        if(best>bound(1)) {
            if(!delta)return {};
            // Gap cost is concave: splitting off one letter is the
            // cheapest possible way to use two or more gaps of one sign.
            if(delta==1 || best>std::int64_t(m)*hit+gap(1)+gap(delta-1))
                return {{offset+cut,offset+cut,swap?delta:-delta}};
            return scan(offset,0);
        }
        auto width=[&](std::int64_t score) {
            int lo=0,hi=m;
            while(lo<hi) {
                const int mid=lo+(hi-lo+1)/2;
                if(bound(mid)>=score)lo=mid;else hi=mid-1;
            }
            return lo;
        };
        // The first strip is one checkpoint wide. Its actual path
        // bounds the width of a second solve when a second is needed.
        const auto margin=width(best);
        const int strip=int(std::ceil(std::sqrt(6.*(n+m))));
        if(strip>=margin)return scan(offset,margin);
        auto path=scan(offset,strip);
        std::int64_t score=0;
        int ai=0,aj=0;
        auto match=[&](int stop) {
            while(ai<stop) {score+=paired(ai,aj);++ai;++aj;}
        };
        for(auto [a,b,d]:path) {
            if(swap){std::swap(a,b);d=-d;}
            match(a-offset);
            if(aj!=b-offset)throw std::logic_error("Invalid assembly alignment");
            score+=gap(std::abs(d));
            ai+=std::max(-d,0);aj+=std::max(d,0);
        }
        match(n);
        if(aj!=m)throw std::logic_error("Incomplete assembly alignment");
        if(bound(strip+1)<score)return path;
        return scan(offset,width(score));
    }
};

// An exact shortest path over disjoint words.  Coordinate x is the
// longer string.  C=(hit+v)y-v*x-score makes a long x gap cost just
// its opening.  All costs are nonnegative and additive.
class Letters {
    using D=std::int64_t;
    using U=std::uint64_t;
    using Path=std::vector<Step>;
    static constexpr D hit=Convention::hit,miss=Convention::miss;
    static constexpr D a=Convention::a,b=Convention::b,u=Convention::u,v=Convention::v;
    static constexpr D damage=hit-miss,drift=hit+v+v;
    static constexpr int span=int((damage+drift-1)/drift);
    static_assert(u>=v && a>=damage && b>=a && a+2*drift>=2*damage);
    static D rise(int t){return t?std::min(b,a+(u-v)*t):0;}
    static D imbalance(int d){return rise(std::abs(d))+drift*std::max(0,-d);}
    // Missing a disjoint y word costs at least one mismatch unless x
    // has a neutral letter.  An x gap can break only one word.  A y
    // gap breaking r>=2 words spans at least (r-2)*span+2 letters.
    static D charge(char x,char y) {return x=='N'||y=='N'?hit:x==y?0:damage;}
    struct Vertex {
        int x,y,n,token,unknown,absent;
        int prev=-1;
        int left()const{return x-n;}
        int top()const{return y-n;}
    };
    const View x,y;
    const bool flip;
    std::vector<Vertex> words;
    struct Entry { U code=~U(0); int pos=-1,ns=0; };
    int index(){
        const int n=int(x.size()),m=int(y.size());
        // Uniform four-letter strings have at most one expected
        // accidental match across the two strings at this length.
        int k=std::max(span,int((std::bit_width(U(m)*n-1)+1)/2));
        if(m<k)return 0;
        // Leave at least one free address per word.
        const int power=std::bit_width(unsigned(m/k)*2);
        std::vector<Entry> tab(size_t(1)<<power);
        auto get=[&](U s)->Entry&{
            constexpr U gold=11400714819323198485ULL;
            size_t i=(s*gold)>>(64-power);
            while(tab[i].code!=s && tab[i].code!=~U(0))i=(i+1)&(tab.size()-1);
            return tab[i];
        };
        const auto mask=(U(1)<<(2*k))-1;
        auto scan=[&](View text,bool query,auto accept){
            U s=0;int ns=0,last=0;
            for(int i=0;i<int(text.size());++i){
                const char c=text[i];
                if(c!='A'&&c!='C'&&c!='G'&&c!='T'){ns+=c=='N';last=i+1;continue;}
                s=((s<<2)|(unsigned(c)>>1&3))&mask;
                if(i+1-last>=k && (!query||!((i+1)%k)))accept(s,i+1,ns);
            }
            return ns;
        };
        std::vector<std::pair<int,size_t>> items;items.reserve(m/k);
        scan(y,true,[&](U s,int j,int){auto& r=get(s);r.code=s;items.emplace_back(j,&r-tab.data());});
        if(items.empty())return 0;
        int un=scan(x,false,[&](U s,int i,int q){auto& r=get(s);if(r.code==s){r.pos=r.pos==-1?i:-2;r.ns=q;}});
        words.reserve(items.size()+2);
        words.push_back({0,0,0,-1,0,0});
        int rank=0,absent=0;
        for(auto [p,z]:items){
            const auto& r=tab[z];
            if(r.pos==-2)continue;
            if(r.pos==-1)++absent;
            else words.push_back({r.pos,p,k,rank,r.ns,absent});
            ++rank;
        }
        words.push_back({n,m,0,rank,un,absent});
        return int(words.size())-2;
    }
    // Best bound with one net gap, including all paired sites.  Sliding
    // from the left keeps the earliest placement on a tie.
    static D straight(View x,View y,int& pos){
        const int move=int(x.size())-int(y.size());
        if(move<0)std::swap(x,y);
        int d=std::abs(move),m=int(y.size());
        D s=imbalance(move);
        for(int j=0;j<m;++j)s+=charge(x[j+d],y[j]);
        D best=s;pos=0;
        if(d)for(int j=0;j<m;++j){s+=charge(x[j],y[j])-charge(x[j+d],y[j]);if(s<best)best=s,pos=j+1;}
        return best;
    }
    D cost(const Vertex& l,const Vertex& r)const{
        int p;
        const int n=r.left()-l.x,m=r.top()-l.y;
        return std::min(straight(x.substr(l.x,n),y.substr(l.y,m),p),imbalance(n)+imbalance(-m));
    }
    // Either an optimal path must pass through a word in this run,
    // or there is no certificate. At a used word, take the preferred
    // (paired first) trace of its prefix. The equal known preceding
    // letters always pair: slide a terminal gap across the preceding
    // pair or shorten two opposite terminal gaps. Thus every word but
    // possibly the last `lost` in the run must be matched here.
    bool solve(Path& out,int lower,int upper){
        const Vertex &l=words[lower],&r=words[upper];
        const int n=r.left()-l.x,m=r.top()-l.y;
        if(n<0 || m<0)throw std::logic_error("Incompatible certified words");
        if(n==m && x.substr(l.x,n)==y.substr(l.y,m) && x.substr(l.x,n).find('N')==View::npos)return true;
        std::vector<int> ends(1,lower);
        int possible=0;
        for(int i=lower+1;i<upper;++i){
            auto& t=words[i];
            if(t.left()<l.x || t.x>r.left())continue;
            ++possible;
            auto j=std::upper_bound(ends.begin(),ends.end(),t.left(),[&](int p,int k){return p<words[k].x;});
            t.prev=*(j-1);
            if(j==ends.end())ends.push_back(i);
            else if(words[*j].x>t.x)*j=i;
        }
        if(!possible)return false;
        D c=cost(words[ends.back()],r);
        for(int i=ends.back();i!=lower;i=words[i].prev)c+=cost(words[words[i].prev],words[i]);
        if(ends.size()>1)c=std::min(c,cost(l,r));
        const int absent=r.token-l.token-1-possible,un=r.unknown-l.unknown;
        const D lost=(c-miss*un-(n>m?rise(n-m)-damage:0))/damage-absent;
        if(lost<0)throw std::logic_error("Invalid absent-word bound");
        if(lost>=possible)return false;
        int start=lower;
        for(int i=lower+1,j;i<upper;i=j){
            j=i+1;
            if(words[i].left()<l.x || words[i].x>r.left())continue;
            while(j<upper && words[j].left()==words[j-1].x && words[j].top()==words[j-1].y && words[j].x<=r.left())++j;
            if(j-i<=lost)continue;
            gap(out,start,i);
            start=j-1-int(lost);
        }
        if(start==lower)return false;
        gap(out,start,upper);return true;
    }
    void gap(Path& out,int i,int j){
        const auto& l=words[i]; const auto& r=words[j];
        auto a=x.substr(l.x,r.left()-l.x),b=y.substr(l.y,r.top()-l.y);
        if(flip)std::swap(a,b);
        for(auto w:Alignment(a,b).trace(0)){
            w.i+=flip?l.y:l.x;w.j+=flip?l.x:l.y;
            out.push_back(w);
        }
    }
public:
    Letters(View r,View s):x(r.size()<s.size()?s:r),y(r.size()<s.size()?r:s),flip(r.size()<s.size()){}
    std::optional<Path> align(int base){
        if(!index())return {};
        Path out;
        if(!solve(out,0,int(words.size())-1))return {};
        for(auto& w:out){w.i+=base;w.j+=base;}
        return out;
    }
};

struct Core { int lo; View ref,copy; };
inline Core core(View r,View s) {
    if(r.size()>=size_t(std::numeric_limits<int>::max()/2) ||
       s.size()>=size_t(std::numeric_limits<int>::max()/2))
        throw std::length_error("Tract too long for alignment coordinates");
    // Matching equal known ends can only help: slide a leading gap past
    // the paired base or shorten two opposite gaps. Unknowns are neutral.
    size_t lo=0,hi=0,m=std::min(r.size(),s.size());
    while(lo<m && r[lo]==s[lo] && r[lo]!='N') ++lo;
    while(lo+hi<m && r[r.size()-hi-1]==s[s.size()-hi-1] && s[s.size()-hi-1]!='N') ++hi;
    return {int(lo),r.substr(lo,r.size()-lo-hi),s.substr(lo,s.size()-lo-hi)};
}
inline std::vector<Step> gaps(View r,View s) {
    auto [lo,x,y]=core(r,s);
    if(auto z=Letters(x,y).align(lo))return std::move(*z);
    return Alignment(x,y).trace(lo);
}
} // namespace chiasm::junction::tract
