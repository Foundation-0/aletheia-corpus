#pragma once
#include "api.h"
#include <cmath>
#include <cstring>
#include <memory>
#include <vector>
#include <istream>
#include <ostream>
#include <functional>

namespace learner {
using namespace go19;
using U=uint16_t;
using Byte=uint8_t;
constexpr int S=stride, N=extent;
// Search and playout options.
namespace cfg {
constexpr int focusAfter=115;
constexpr int peak=90;
constexpr float shrink=1.1f;
constexpr int early=1220, simax=3072;
constexpr int expand=7;
constexpr float cpuct=0.48f, noise=0.001f;
constexpr float bias=0.039f, temperature=0.83f;
constexpr float equiv=630, priorGames=28;
constexpr float bonus=0.26f;
constexpr float amafSlope=0.85f;
constexpr float localMix=0.89f;
constexpr float raveWeight=1.0f;
constexpr int LG=94, attacking=52, defending=61, randomWeight=19;
constexpr int ladderDepth=2;
constexpr bool reuse=true;
constexpr float learned=0.89f;
constexpr int policy=94, globalPct=64;
constexpr int radius=4;
constexpr float settled=0.048f, areaScale=1.39f;
constexpr float directLocal=0.47f;
constexpr float directWeight=1.f;
constexpr float firstBias=0.18f;
constexpr float balance=0.35f;
constexpr float disturbed=0.85f;
constexpr float plan=0.22f;
constexpr float response=1.0f;
constexpr float center=.0f;
constexpr float critical=.0f;
constexpr float priorSlope=.0f;
constexpr int priority=84, favorite=20;
constexpr float explore=.0f;
constexpr int depthPool=80;
constexpr int replies=88, nakade=85, localSkip=100;
constexpr int saveProb=99, capProb=97, globalAtari=84, bestOf=0;
constexpr int protect=80;
constexpr float rescueUrgency=0.f;
constexpr float cutUrgency=0.f;
constexpr float penalty=.0f;
constexpr int extra=-1;
constexpr int guided=0;
constexpr float tenuki=6.8f;
constexpr float detail=1.f;
constexpr float threshold=.0f;
constexpr float confidence=.0f;
constexpr float endgame=1.f;
constexpr float priorClip=12.f;
constexpr float lossPenalty=.0f;
constexpr float replyBias=0.2f;
constexpr float estimate=0.47f;
constexpr float staticBias=0.076f;
constexpr float tempo=4.f;
constexpr int shortRun=0;
constexpr int stopAfter=90;
constexpr int depthEval=96;
constexpr float keyPoints=0.f;
constexpr float tacticality=0.f;
constexpr float memory=0.f;
constexpr float memoryDecay=.55f;
constexpr int candidates=144;
constexpr float breadth=3.8f;
constexpr float puctBase=2.2f;
constexpr int updatePool=27;
constexpr float poolUrgency=1.f;
constexpr float timeWeight=0.008f;
constexpr float keyLocal=.55f;
constexpr float lateRave=.0f;
constexpr float endExplore=1.f;
constexpr bool clean=true;
constexpr int pairRate=0;
constexpr int pairRange=70;
constexpr int pairHorizon=110;
constexpr int keepFirst=182;
constexpr int shapeRate=93;
constexpr int shapeHorizon=110;
constexpr int replyRange=7;
constexpr bool punish=true;
constexpr bool checkShape=false;
constexpr float localReward=.0f;
constexpr float winBoost=1.55f;
constexpr float keepStone=0.61f;
constexpr float distDecay=.0f;
constexpr int openings=0;
constexpr int slow=0;
constexpr float variety=.89f;
constexpr float wide=.9f;
constexpr float retain=0.28f;
constexpr float priorDecay=.0f;
constexpr int openingVisits=0;
constexpr int fastTail=194;
constexpr int truncate=0;
constexpr int skipLast=0;
constexpr int boost=4;
constexpr int accel=0;
constexpr int attempts=40;
constexpr int longEnd=0;
constexpr float strategy=.0f;
constexpr float support=.0f;
constexpr float decayAMAF=.0f;
constexpr float latePolicy=.0f;
constexpr int ladderWindow=63;
constexpr float regional=0.48f;
constexpr float keepMargin=.0f;
constexpr int minSamples=620;
constexpr float runLead=0.58f;
constexpr float progressive=.0f;
constexpr float tacticalPrior=.0f;
constexpr float stateBias=.0f;
constexpr float ownRave=.0f;
constexpr float edgeBonus=.0f;
constexpr float openingBias=.0f;
constexpr float finisher=0.02f;
constexpr float sigmoid=.0f;
constexpr float policyEarly=.0f;
constexpr float variance=.0f;
constexpr float priorOpening=0.19f;
constexpr float priorLate=0.07f;
constexpr float territoryLate=0.28f;
constexpr float cover=.0f;
constexpr float linkage=.0f;
constexpr float aggressiveness=.0f;
}
struct Random {
    uint64_t x;
    uint32_t next() {
        x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
        return (x * 2685821657736338717ULL) >> 32;
    }
    int r(int n) {return (uint64_t(next()) * n) >> 32;}
    bool pct(int n) {return next() < uint32_t(n * 42949672u);}
};
constexpr int around[]={-S,1,S,-1,1-S,1+S,S-1,-1-S};
inline int line(int p) {return geo.loc[p]/10 + 1;}
inline int dist(int p,int q) {return geo.dist[p][q];}
struct Pattern {
    Byte w[3],eye[3],empty,space;
};
struct Table {
    Pattern pat[65536]{};
    Table() {
        for(int i=0;i<65536;i++){
            auto& t=pat[i];
            int a[4],d[4],border=0,empty=0;
            for(int j=0;j<4;j++){
                a[j]=(i>>(j*2))&3;d[j]=(i>>(8+j*2))&3;
                border+=a[j]==3;
                if(!a[j])empty++,t.space=j;
            }
            t.empty=empty;
            for(int s:{1,2}){
                int us=0,op=0,du=0,dv=0,cut=0,hane=0,block=0,shape=0;
                for(int j=0;j<4;j++){
                    int l=a[j],r=a[(j+1)&3],k=d[j];
                    us+=l==s;op+=l==3-s;du+=k==s;dv+=k==3-s;
                    if(l==3-s && r==3-s && k!=3-s)cut+=k==s?2:1;
                    if((l==s && r==3-s)||(r==s&&l==3-s)) {
                        if(k==3-s) hane+=2;
                        else if(k==s)block+=1;
                        else hane+=1;
                    }
                    if(!l && r==3-s && k==s)shape++;
                    if(!r && l==3-s && k==s)shape++;
                }
                t.eye[s]=us+border==4 && dv < (border ? 1:2);
                int w=0;
                if(op && us)w=5+12*hane+8*block+7*shape+4*(us>=2)+12*cut;
                else if(op>=2)w=(du?6:1)+9*cut+6*shape;
                else if(op)w=du?5+7*shape:1;
                else if(us)w=dv?(us==1?6:9):0;
                else w=du&&dv?3:0;
                if(op==2 && !cut && ((a[0]==a[2]&&a[0]==3-s) || (a[1]==a[3]&&a[1]==3-s))) w+=du?14:4;
                if(border && op && !us && du)w+=9;
                if(border && op && us)w+=9;
                if(us+border==4 || op+border==4) w=0;
                t.w[s]=std::min(250,w);
            }
        }
    }
};
inline const Table tab;
// Playout board. Chains are circular lists. Maintain both the number
// and the XOR of their distinct liberties. With two liberties, knowing
// either one then gives the other without scanning a large string.
struct Cell { U g,next,pattern,index; Byte c; };
struct Chain { int size,n,x; };
struct State;
inline int replyKey(const State&,int,int,int);
struct State {
    Cell v[N];
    Chain ch[N];
    U blanks[362], atari[2*limit+N];
    int nb,na,ko,black,white;
    int last,prev;
    int lastcap;
    int color(int p) const {return v[p].c;}
    int group(int p) const {return v[p].g;}
    int libs(int p) const {return ch[group(p)].n;}
    int sz(int p) const {return ch[group(p)].size;}
    const Pattern& pat(int p)const{return tab.pat[v[p].pattern];}
    int ne(int p)const{return pat(p).empty;}
    bool touches(int p,int g)const {
        return v[p-1].g==g || v[p+1].g==g || v[p-S].g==g || v[p+S].g==g;
    }
    void init(const Board& b) {
        nb=na=0;
        ko=0;last=b.last;prev=b.prev;lastcap=0;
        black=b.position[0].count();white=b.position[1].count();
        for(int p=0;p<N;p++){
            v[p].c=b.color[p];v[p].g=b.id[p];v[p].next=b.next[p];
            if(!b.color[p]) { v[p].index=nb;blanks[nb++]=p; }
            else if(b.id[p]==p){
                ch[p]={b.size[p],b.num[p],0};
                b.air[p].each([&](int q){ch[p].x^=q;});
                if(ch[p].n==1)atari[na++]=p;
            }
            int k=0;
            if(b.color[p]!=3)for(int j=0;j<8;j++) k|=b.color[p+around[j]]<<(j*2);
            v[p].pattern=k;
        }
        ch[0]={0,0,0};
    }
    void toggle(int p,int s){
        v[p+S].pattern^=s; v[p-1].pattern^=s<<2;
        v[p-S].pattern^=s<<4;v[p+1].pattern^=s<<6;
        v[p+S-1].pattern^=s<<8;v[p-S-1].pattern^=s<<10;
        v[p-S+1].pattern^=s<<12;v[p+S+1].pattern^=s<<14;
    }
    int combine(int g,int h){
        if(ch[g].size<ch[h].size)std::swap(g,h);
        // Relabel small chain, accumulating its new liberties exactly once.
        int p=h;
        auto& a=ch[g];a.size+=ch[h].size;
        do {
            for(int d:dirs)if(!color(p+d) && !touches(p+d,g))a.n++,a.x^=p+d;
            v[p].g=g;
            p=v[p].next;
        }while(p!=h);
        std::swap(v[g].next,v[h].next);
        return g;
    }
    void kill(int g,int s){
        int p=g;
        do {
            toggle(p,3-s);v[p].c=0;v[p].g=0;
            blanks[nb]=p;v[p].index=nb++;
            int l[4],n=0;
            for(int d:dirs)if(color(p+d)==s){
                int f=group(p+d);
                if((n>0&&l[0]==f)||(n>1&&l[1]==f)||(n>2&&l[2]==f))continue;
                l[n++]=f;
                ch[f].n++;ch[f].x^=p;
            }
            p=v[p].next;
        }while(p!=g);
    }
    void play(int p,int s) {
        lastcap=ko=0;prev=last;last=p;
        if(!p)return;
        if(s==1)++black;else ++white;
        int i=v[p].index,m=blanks[--nb];
        blanks[i]=m;v[m].index=i;
        int a[4],n=0,b[4],k=0;
        for(int d:dirs){
            int q=p+d,g=group(q);
            if(!g)continue;
            if(color(q)==s) {
                if(!n || (a[0]!=g&&(n==1||a[1]!=g)&&(n<=2||a[2]!=g)))a[n++]=g;
            }else if(!k || (b[0]!=g&&(k==1||b[1]!=g)&&(k<=2||b[2]!=g))) b[k++]=g;
        }
        toggle(p,s);v[p].c=s;
        int g;
        if(!n) {
            g=p;
            ch[p]={1,0,0};v[p].next=p;
            for(int d:dirs)if(!color(p+d))ch[p].n++,ch[p].x^=p+d;
        }else{
            g=a[0];
            auto& c=ch[g];c.n--;c.x^=p;c.size++;
            for(int d:dirs)if(!color(p+d)&&!touches(p+d,g)) c.n++,c.x^=p+d;
            v[p].next=v[g].next;v[g].next=p;
            v[p].g=g;
            for(int j=1;j<n;j++){
                int f=a[j];ch[f].n--;ch[f].x^=p;
                g=combine(g,f);
            }
        }
        v[p].g=g;
        for(int j=0;j<k;j++){
            int f=b[j];ch[f].x^=p;
            if(--ch[f].n==1){
                if(na<2*limit+N)atari[na++]=f;
            }else if(!ch[f].n) {
                lastcap+=ch[f].size;
                kill(f,s);
            }
        }
        if(lastcap){
            if(s==1)white-=lastcap;else black-=lastcap;
            if(lastcap==1&&ch[g].n==1&&ch[g].size==1)ko=ch[g].x;
        }
        if(ch[g].n==1&&na<2*limit+N)atari[na++]=g;
    }
    // 0 = suicide, 1 = self-atari, 2 = safe or capture
    int ok(int p,int s)const{
        if(p==ko || color(p))return 0;
        auto& t=pat(p);
        if(t.empty>=2)return 2;
        int x=t.empty ? p+dirs[t.space] : 0;
        for(int d:dirs){
            int q=p+d,g=group(q),n=ch[g].n;
            if(color(q)==s){
                if(n>=3)return 2;
                if(n==2){
                    int z=p^ch[g].x;
                    if(x&&x!=z)return 2;
                    x=z;
                }
            }else if(n==1)return 2;
        }
        return !!x;
    }
    int lib1(int g)const{
        int p=g;
        do {
            if(!color(p+1))return p+1;
            if(!color(p-1))return p-1;
            if(!color(p+S))return p+S;
            if(!color(p-S))return p-S;
            p=v[p].next;
        }while(p!=g);
        return 0;
    }
    int counter(int g,int s)const{
        int p=g,best=0,value=0;
        do{
            for(int d:dirs){
                int q=p+d;
                if(color(q)!=3-s)continue;
                auto& a=ch[group(q)];
                if(a.n==1 && a.x!=ko && a.size>value) {
                    best=a.x;value=a.size;
                }
            }
            p=v[p].next;
        }while(p!=g);
        return best;
    }
    // Up to 3 liberties of an extension, without changing the board.
    int extension(int p,int s,int exclude=0)const {
        if(p==ko||color(p))return 0;
        int a=0,b=0;
        auto add=[&](int q){
            if(q==a||q==b||q==exclude)return false;
            if(!a)a=q;
            else if(!b)b=q;
            else return true;
            return false;
        };
        for(int d:dirs){
            int q=p+d;
            if(!color(q)) {if(add(q))return 3;}
            else if(color(q)==s){
                const auto& f=ch[group(q)];
                if(f.n>=4)return 3;
                if(f.n==2&&add(f.x^p))return 3;
                if(f.n==3){
                    int g=group(q),r=g,z=0;
                    do {
                        for(int e:dirs)if(!color(r+e)&&r+e!=p){z=r+e;break;}
                        r=v[r].next;
                    }while(!z&&r!=g);
                    if(add(z)||add(z^p^f.x))return 3;
                }
            } else if(libs(q)==1)return 3;
        }
        return (a!=0)+(b!=0);
    }
    int defend(int g,int s,Random& rng)const{
        int z=counter(g,s);
        if(z&&rng.pct(88))return z;
        int p=ch[g].x;
        if(ne(p)==3)return p;
        if(ok(p,s)==2 && (ne(p)!=2 || ch[g].size==1 || rng.pct(cfg::protect)))return p;
        return z;
    }
    int attack(int g,int s,Random& rng)const{
        int p=lib1(g),q=ch[g].x^p;
        int a=ne(p),b=ne(q);
        if(b>a || (a==b&&rng.r(2)))std::swap(p,q);
        if(ok(p,s)==2)return p;
        if(b==a&&ok(q,s)==2)return q;
        return 0;
    }
    int rescue(int g,int s,Random& rng)const {
        int p=lib1(g),q=p^ch[g].x;
        if(ne(p)<ne(q)||(ne(p)==ne(q)&&rng.r(2)))std::swap(p,q);
        if(ne(p)>=2 && ok(p,s)==2)return p;
        if(extension(p,s)==3)return p;
        if(extension(q,s)==3)return q;
        return 0;
    }
    // Vital point of an enclosed three-space eye.
    int vital(int p,int s)const{
        for(int d:dirs){
            int q=p+d;
            if(color(q)||ne(q)!=1)continue;
            int mid=q+dirs[pat(q).space];
            if(ne(mid)!=2||mid==ko)continue;
            for(int k:dirs){
                int r=mid+k;
                if(r!=q&&!color(r)&&ne(r)==1){
                    int count=0;
                    for(int a:dirs)count+=color(r+a)==3-s;
                    if(count)return mid;
                }
            }
        }
        return 0;
    }
    int local(int s,Random& rng,int reply,const Byte pol[][3],const Byte* learnedReply)const{
        int p=last;
        if(!p||!group(p))return 0;
        int g=group(p);
        if(ch[g].n==1 && ch[g].x!=ko && rng.pct(cfg::capProb))return ch[g].x;
        int l[4],n=0,f=0;
        for(int d:dirs){
            int q=p+d;
            if(color(q)!=s)continue;
            if(libs(q)==1)l[n++]=group(q);
            if(libs(q)==2 && (!f||ch[f].size<sz(q)))f=group(q);
        }
        if(n && rng.pct(cfg::saveProb)){
            if(n>1)std::swap(l[0],l[rng.r(n)]);
            for(int j=0;j<n;j++){int z=defend(l[j],s,rng);if(z)return z;}
        }
        if(cfg::nakade && ch[g].n<=5 && rng.pct(cfg::nakade)){
            int z=vital(p,s);if(z)return z;
        }
        if(reply && rng.pct(cfg::LG) && ok(reply,s)==2 && !pat(reply).eye[s])return reply;
        if(ch[g].n==2 && rng.pct(cfg::attacking)){
            int z=attack(g,s,rng);if(z)return z;
        }
        if(f && rng.pct(cfg::defending)) {
            int z=rescue(f,s,rng);if(z)return z;
        }
        if(cfg::localSkip<100&&!rng.pct(cfg::localSkip))return 0;
        int cand[8],weight[8],total=0,k=0;
        for(int d:around){
            int q=p+d;
            if(color(q))continue;
            int w=pat(q).w[s];
            if(pol){
                int learned=pol[v[q].pattern][s];
                w=(w*(100-cfg::policy)+(learned*cfg::policy))/100;
            }
            if(cfg::replies && learnedReply){
                int a=learnedReply[replyKey(*this,q,s,dist(p,q)==3)];
                w=(w*(100-cfg::replies)+a*cfg::replies)/100;
            }
            if(w<3)continue;
            if(w<=5 && ne(q)<=1)continue;
            if(line(q)==1&&w<15)continue;
            cand[k]=q;weight[k++]=total+=w;
        }
        if(k) {
            int t=rng.r(total+cfg::randomWeight);
            for(int j=0;j<k;j++)if(t<weight[j]){
                int q=cand[j];
                if(ok(q,s)==2)return q;
                break;
            }
        }
        return 0;
    }
    int generate(int s,Random& rng,int reply=0,const Byte pol[][3]=nullptr,const int* pool=nullptr,const Byte* learnedReply=nullptr,const int* lock=nullptr,bool skip=false){
        if(!nb)return 0;
        int p=skip?0:local(s,rng,reply,pol,learnedReply);
        if(p)return p;
        if(na && rng.pct(cfg::globalAtari)){
            for(int j=0;j<5 && na;j++){
                int i=rng.r(na),g=atari[i];
                if(group(g)!=g || ch[g].n!=1){atari[i]=atari[--na];continue;}
                if(ch[g].x==ko)continue;
                if(color(g)!=s)return ch[g].x;
                if(ch[g].size>1 || rng.pct(40)){
                    int q=defend(g,s,rng);if(q)return q;
                }
                break;
            }
        }
        if(cfg::priority && pool && rng.pct(cfg::priority)){
            for(int j=0;j<2;j++){
                int pick=pool[rng.r(cfg::favorite)];
                int p=pick&1023;
                if(p && !color(p) && v[p].pattern==(pick>>10) && ok(p,s)==2)return p;
            }
        }
        if(cfg::bestOf && nb>55 && pol){
            int best=0,weight=0;
            for(int trial=0;trial<cfg::bestOf;trial++){
                int q=blanks[rng.r(nb)];auto& t=pat(q);
                if(t.eye[s] || ok(q,s)!=2)continue;
                int value=pol[v[q].pattern][s]+t.w[s]/3+2;
                if(line(q)==1)value=(value+2)/3;
                if(line(q)==3||line(q)==4)value+=6;
                value*=rng.r(28)+4;
                if(value>weight)best=q,weight=value;
            }
            if(best)return best;
        }
        int i=rng.r(nb);
        for(int j=0;j<std::min(nb+3,cfg::attempts);j++){
            int q=blanks[i]; auto &t=pat(q);
            if((!lock||!lock[q])&&!t.eye[s] && ok(q,s)==2){
                if(pol&&j<3&&cfg::globalPct && rng.pct(cfg::globalPct)){
                    if(rng.r(22)<pol[v[q].pattern][s])return q;
                }else if(j>=3 || t.w[s]>=8 || (line(q)>2 && t.empty>=2) ||
                   rng.pct(line(q)>1?34:11))return q;
            }
            if(j<3)i=rng.r(nb);
            else if(++i==nb)i=0;
        }
        return 0;
    }
    int count(const int* lock=nullptr)const{
        int n=black-white;
        for(int i=0;i<nb;i++){
            int p=blanks[i],mask=0;
            for(int d:dirs)if(color(p+d)!=3)mask|=color(p+d);
            if(!mask&&lock)n+=lock[p];
            else n+=(mask==1)-(mask==2);
        }
        return n;
    }
};

// Forced atari sequences. If an escape, countercapture or ko is possible,
// only treat the ladder as won when all replies have been refuted.
struct Reader {
    int remaining;
    bool caught(const State& b,int p,int attacker,int depth=0){
        if(!b.color(p))return true;
        int g=b.group(p),n=b.ch[g].n;
        if(depth>50||remaining<=0||n>2||b.ko)return false;
        if(n==1)return true;
        int a=b.lib1(g),c=a^b.ch[g].x;
        if(b.ne(a)<b.ne(c))std::swap(a,c);
        if(b.ne(c)>=3 && dist(a,c)>2)return false;
        for(int move:{a,c}){
            if(b.ok(move,attacker)!=2)continue;
            if(b.ne(move^a^c)>=3 && dist(a,c)>2)continue;
            if(--remaining<0)return false;
            State after=b;after.play(move,attacker);
            if(!escapes(after,p,attacker,depth))return true;
        }
        return false;
    }
    bool escapes(const State& b,int p,int attacker,int depth=0){
        if(!b.color(p))return false;
        if(b.ko||b.libs(p)>1)return true;
        int g=b.group(p),d=3-attacker;
        int moves[16],n=1;
        moves[0]=b.ch[g].x;
        if(b.ne(moves[0])>=3)return true;
        int q=g;
        do {
            for(int delta:dirs){
                int a=q+delta;
                if(b.color(a)==attacker && b.libs(a)==1){
                    int z=b.ch[b.group(a)].x;
                    if(std::find(moves,moves+n,z)==moves+n){
                        if(n==16)return true;
                        moves[n++]=z;
                    }
                }
            }
            q=b.v[q].next;
        }while(q!=g);
        for(int j=0;j<n;j++){
            int m=moves[j];
            if(b.ok(m,d)!=2)continue;
            if(--remaining<0)return true;
            State a=b;a.play(m,d);
            if(!caught(a,p,attacker,depth+1))return true;
        }
        return false;
    }
};

struct Info {
    int us=0,them=0,du=0,dt=0,connect=0,cut=0,save=0,take=0,attack=0,extend=0;
    int weak=0,weakEnemy=0,atari=0,urgent=0,canEscape=0;
    int own[4],opp[4];
    int line1=0,line2=0,empty=0;
    int liberties=0;
    bool lost=false,wins=false;
    void inspect(const State& b,int p,int s,int safety,int read){
        line1=line(p);line2=geo.loc[p]%10+1;
        for(int d:dirs){
            int q=p+d,g=b.group(q);
            if(!g){empty+=!b.color(q);continue;}
            int n=b.ch[g].n,k=b.ch[g].size;
            if(b.color(q)==s){
                us++;
                if(std::find(own,own+connect,g)!=own+connect)continue;
                own[connect++]=g;
                if(n==1)save+=k;
                if(n==2)extend+=k;
                if(n==3)weak+=k;
            }else{
                them++;
                if(std::find(opp,opp+cut,g)!=opp+cut)continue;
                opp[cut++]=g;
                if(n==1)take+=k;
                if(n==2)attack+=k,atari++;
                if(n==3)weakEnemy+=k;
            }
        }
        for(int i=4;i<8;i++){
            du+=b.color(p+around[i])==s;
            dt+=b.color(p+around[i])==3-s;
        }
        liberties=safety==2?b.extension(p,s):safety;
        if(take || save || cut>=2 || connect>=2)canEscape=b.extension(p,3-s);
        if(read && (liberties==2 || atari) && safety==2){
            State a=b;a.play(p,s);
            Reader rd{read};
            if(a.libs(p)==2 && !a.lastcap && rd.caught(a,p,3-s))lost=true;
            if(!lost && atari)for(int j=0;j<cut;j++){
                int q=opp[j];
                if(b.libs(q)==2 && a.libs(q)==1 && !rd.escapes(a,q,s)){
                    wins=true;
                    urgent+=b.sz(q);
                }
            }
        }
    }
};

// Rotation/reflection invariant pattern features. Each family of keys
// occupies a different range. The fitted values are log frequency ratios.
struct Symmetry {
    int offset[8][36],outer[8][16];
    struct Canon { U code; Byte mask,first; };
    Canon canonical[65536];
    static int orient(int p,int flip,int r){
        int x=(p+S*3+4)%S-4,y=(p-x)/S;
        if(flip)x=-x;
        for(int i=0;i<r;i++){int t=x;x=y;y=-t;}
        return y*S+x;
    }
    Symmetry(){
        const int offsets[]={-S,1,S,-1,1-S,1+S,S-1,-1-S,-2*S,2,2*S,-2,-2*S+1,2-S,2+S,2*S+1,2*S-1,S-2,-S-2,-2*S-1,
           -3*S,3,3*S,-3, -3*S+1,3-S,3+S,3*S+1,3*S-1,-3+S,-3-S,-3*S-1,
           -2*S+2,2*S+2,2*S-2,-2*S-2};
        int direction[8][8];
        for(int t=0;t<8;t++){
            for(int j=0;j<36;j++)offset[t][j]=orient(offsets[j],t/4,t%4);
            for(int i=0;i<16;i++)outer[t][i]=std::find(offsets+20,offsets+36,offset[t][20+i])-offsets-20;
            for(int j=0;j<8;j++)direction[t][j]=std::find(around,around+8,offset[t][j])-around;
        }
        for(int i=0;i<65536;i++){
            int code=65536,mask=0,first=0;
            for(int t=0;t<8;t++){
                int v=0;
                for(int j=0;j<8;j++)v|=((i>>(2*direction[t][j]))&3)<<(2*j);
                if(v<code){code=v;mask=0;first=t;}
                if(v==code)mask|=1<<t;
            }
            canonical[i]={U(code),Byte(mask),Byte(first)};
        }
    }
};
inline const Symmetry syms;
inline int relative(int a,int s){return s==1?a:((a&0x5555)<<1)|((a&0xaaaa)>>1);}
struct Feature {
    static constexpr int K=21,Z=1<<23;
    uint32_t id[K];
    static int bucket(int n){return n<=2?n:n<=4?3:n<=7?4:5;}
    static int proximity(int a){
        return a<=6?a:a<=8?7:a<=11?8:a<=15?9:10;
    }
    void encode(const State& b,int p,int s,const Info& z){
        auto& c=syms.canonical[relative(b.v[p].pattern,s)];
        int d=proximity(dist(p,b.last)),f=proximity(dist(p,b.prev));
        int phase=b.nb>=270?0:b.nb>=151?1:2;
        int shape=c.code,lib=std::min(3,z.liberties);
        int save=bucket(z.save),take=bucket(z.take),attack=bucket(z.attack),extend=bucket(z.extend);
        int corner=std::min(z.line1,6)*12+std::min(8,z.line2);
        id[0]=phase*16+d;
        id[1]=64+phase*16+f;
        id[2]=128+corner*3+phase;
        id[3]=400+save+take*6+36*std::min(3,z.canEscape)+144*lib;
        id[4]=1024+attack+6*extend+36*std::min(2,z.atari)+108*lib;
        id[5]=1500+(5*z.cut+z.connect)*16+lib*4+(z.weak>0)+2*(z.weakEnemy>0);
        id[6]=2048+shape;
        id[7]=68000+std::min(6,z.line1)*1024+128*phase+std::min(10,d)*11+f;
        int first=0,second=0;
        for(int j=0;j<4;j++){
            int q=p+dirs[j];
            first+=b.libs(q)==1 && b.color(q)==s;
            second+=b.libs(q)==1 && b.color(q)==3-s;
        }
        id[8]=76000+phase*512+first*96+second*16+std::min(2,lib)*5+std::min(4,z.them);
        int last=(d==2||d==3)?d-1:0;
        id[9]=78000+shape*3+last;
        unsigned ext=~0u,lc=~0u;
        for(int mask=c.mask;mask;mask&=mask-1){
            auto off=syms.offset[__builtin_ctz(mask)];
            unsigned a=0,bits=0;
            for(int j=0;j<4;j++)a=4*a+std::min(3,b.libs(p+off[j]));
            for(int j=8;j<20;j++){
                int sym=b.color(p+off[j]);
                if(s==2 && (sym==1||sym==2))sym=3-sym;
                bits=(bits<<2)|sym;
            }
            ext=std::min(ext,bits);
            lc=std::min(lc,a);
        }
        id[10]=(1<<19)+(mix(256ULL*shape+lc)&((1<<19)-1));
        id[11]=(1<<20)+(mix((uint64_t(shape)<<8)+(ext>>16))&((1<<20)-1));
        id[12]=(1<<21)+(mix((uint64_t(shape)<<24)+ext)&((1<<21)-1));
        // Relationship to the last play, local supporting stones, useful
        // liberties, and the relative health of the neighbouring chains.
        int ownRange=7,oppRange=7,near=0,far=0;
        int mlib=6,olib=6,mstone=0,ostone=0;
        int tactical=0,hit=0;
        for(int j=0;j<z.connect;j++){
            int q=z.own[j];
            mlib=std::min(mlib,b.libs(q));mstone=std::max(mstone,b.sz(q));
        }
        for(int j=0;j<z.cut;j++){
            int q=z.opp[j];
            olib=std::min(olib,b.libs(q));ostone=std::max(ostone,b.sz(q));
            if(q==b.group(b.last))hit=1;
        }
        for(int j=0;j<20;j++){
            int q=p+syms.offset[0][j];
            int color=b.color(q);
            if(color==s)ownRange=std::min(ownRange,dist(p,q)),near++;
            if(color==3-s)oppRange=std::min(oppRange,dist(p,q)),far++;
        }
        if(z.save)tactical=1;
        else if(z.take)tactical=2;
        else if(z.extend)tactical=3;
        else if(z.attack)tactical=4;
        int base=1<<22;
        id[13]=base+((mlib*7+olib)*6+bucket(mstone))*6+bucket(ostone);
        id[14]=base+2048+(((d*4+lib)*4+z.canEscape)*5+tactical)*2+hit;
        id[15]=base+4096+((std::min(8,near)*9+std::min(far,8))*3+phase)*6+std::min(z.line1,5);
        id[16]=base+6144+((ownRange*8+oppRange)*6+std::min(z.line1,5))*3+phase;
        id[17]=base+8192+((save*6+take)*6+extend)*6+attack;
        int orient=8;
        if(d<=3)for(int mask=c.mask;mask;mask&=mask-1){
            auto off=syms.offset[__builtin_ctz(mask)];
            for(int i=0;i<8;i++)if(p+off[i]==b.last)orient=std::min(i,orient);
        }
        id[18]=base+(1<<16)+(mix(shape*9+orient)&((1<<18)-1));
        id[19]=base+(1<<19)+(mix((shape*4+std::min(3,z.canEscape))*3+phase)&((1<<19)-1));
        id[20]=base+(1<<20)+(mix((uint64_t(shape)<<17)+(ext>>8)*2+(d<=4))&((1<<20)-1));
    }
};
constexpr int ReplySize=1<<21;
// Candidate pattern and a bit per neighbour for chains in short liberties.
inline int replyKey(const State& b,int p,int s,int diagonal){
    int k=relative(b.v[p].pattern,s);
    for(int j=0;j<4;j++)k|=(b.libs(p+dirs[j])<=2)<<(16+j);
    return k|(diagonal<<20);
}
inline int rotated(int key,int t){
    int r=key&(1<<20);
    for(int i=0;i<8;i++){
        int j=std::find(around,around+8,syms.offset[t][i])-around;
        r|=((key>>(j*2))&3)<<(i*2);
        if(i<4)r|=((key>>(16+j))&1)<<(16+i);
    }
    return r;
}
struct ReplyFit {
    struct Stat {float visits=0,success=0;};
    std::vector<Stat> full,shape;
    ReplyFit():full(ReplySize),shape(1<<17){}
    void update(int k,float w) {
        auto& s=full[k];s.visits++;s.success+=w;
    }
    void finish(std::vector<Byte>& dst){
        dst.resize(ReplySize);
        std::vector<Stat> totals(ReplySize);
        for(int i=0;i<ReplySize;i++){
            if(!full[i].visits)continue;
            int c=i;
            for(int t=1;t<8;t++)c=std::min(c,rotated(i,t));
            int s=syms.canonical[i&65535].code+((i>>20)<<16);
            shape[s].visits+=full[i].visits;
            shape[s].success+=full[i].success;
            totals[c].visits+=full[i].visits;
            totals[c].success+=full[i].success;
        }
        for(int i=0;i<ReplySize;i++){
            int c=i;
            for(int t=1;t<8;t++)c=std::min(c,rotated(i,t));
            auto r=shape[syms.canonical[i&65535].code+((i>>20)<<16)];
            auto q=totals[c];
            float parent=(r.success+1.6f)/(r.visits+20);
            float hit=(q.success+14*parent)/(q.visits+14);
            dst[i]=Byte(std::min(250.f,112.f*hit/(1.008f-hit)+.5f));
        }
    }
};

// A classical random forest for the final colour of a chain. Internal
// nodes test one byte feature. Leaves store the smoothed mean label.
struct ChainSample {
    static constexpr int count=38;
    Byte x[count]{};
    int8_t result=0;
};
struct BoxMap {
    int data[N];
    void init(const State& b){
        std::fill_n(data,N,0);
        for(int i=2;i<=20;i++){
            int row=0;
            for(int j=2;j<=20;j++){
                int p=i*S+j;
                row+=(b.color(p)==1)+512*(b.color(p)==2);
                data[p]=data[p-S]+row;
            }
        }
    }
    int square(int p,int r)const{
        int i=p/S,j=p%S;
        int x=std::max(1,j-r-1),y=std::max(1,i-r-1)*S;
        int a=std::min(j+r,20),c=std::min(i+r,20)*S;
        return data[c+a]+data[y+x]-data[y+a]-data[c+x];
    }
    ChainSample describe(const State& b,int g,int turn)const{
        ChainSample a;auto f=a.x;
        int s=b.color(g),o=3-s;
        int liberties=b.ch[g].n,size=b.ch[g].size;
        int mx=0,mn=20,enemy=0,weak=0,cap=0,across=0,allies=0;
        int eye=0,half=0,open=0,wide=0,edges=0,best=0,link=0,big=0;
        int density[6]={},most=-32,least=32,escape=0,easy=0;
        int p=g;
        do{
            int l=line(p);mx=std::max(mx,l);mn=std::min(mn,l);
            for(int j=0;j<3;j++){
                int z=square(p,1+j+(j==2)),x=z&511,y=z>>9;
                if(s==2)std::swap(x,y);
                density[2*j]+=x;density[2*j+1]+=y;
                if(j==1)most=std::max(most,x-y),least=std::min(least,x-y);
            }
            for(int d:dirs){
                int q=p+d;
                if(b.color(q)==o){
                    enemy++;int n=b.libs(q);
                    weak+=n<=2;cap+=n==1;
                    if(n==1)big=std::max(big,b.sz(q));
                    continue;
                }
                if(b.color(q)){edges+=b.color(q)==3;continue;}
                int n=b.ne(q),friends=0,rival=0,trouble=0;
                for(int e:dirs){
                    int r=q+e;
                    if(b.color(r)==s && b.group(r)!=g){
                        friends++;link=std::max(link,b.libs(r));
                        if(b.libs(r)>=4)easy++;
                    }
                    if(b.color(r)==o)rival++,trouble+=b.libs(r)<=2;
                }
                eye+=b.pat(q).eye[s];half+=!rival&&n<=1;
                open+=n;wide+=n==3;across+=rival;allies+=friends;
                escape=std::max(escape,n+2*friends+trouble);
                best=std::max(best,n);
            }
            p=b.v[p].next;
        }while(p!=g);
        auto put=[&](int i,int v){f[i]=Byte(std::clamp(v,0,63));};
        put(0,liberties);put(1,size);put(2,mn);put(3,mx);
        put(4,enemy);put(5,weak);put(6,cap);put(7,across);put(8,allies);
        put(9,eye);put(10,half);put(11,open);put(12,wide);put(13,edges);
        put(14,best);put(15,link);put(16,big);put(17,escape);put(18,easy);
        for(int j=0;j<6;j++)put(19+j,(density[j]+size/2)/size);
        put(25,most+26);put(26,least+26);
        put(27,32+(density[2]-density[3])*2/size);
        put(28,32+(density[4]-density[5])/size);
        put(29,liberties*16/(size+1));put(30,open*4/(liberties+1));
        put(31,b.nb/9);put(32,s==turn);
        put(33,liberties<=2?b.extension(b.lib1(g),s):3);
        put(34,liberties+(link>2)*2+best+cap);
        put(35,open+2*allies+cap);
        put(36,(open+2*allies+2)*6/(enemy+across+2));
        put(37,liberties+eye+half+cap+easy);
        return a;
    }
};
struct Split {
    int next=0;
    Byte col=0,threshold=0;
    U pad=0;
    float mean=0;
};
struct Survival {
    static constexpr int Trees=12;
    int roots[Trees]{};
    std::vector<Split> nodes;
    float predict(const ChainSample& a)const{
        float v=0;
        for(int i=0;i<Trees;i++){
            int k=roots[i];
            while(nodes[k].next){
                const Split& n=nodes[k];k=n.next+(a.x[n.col]>n.threshold);
            }
            v+=nodes[k].mean;
        }
        return v/Trees;
    }
    void grow(std::vector<ChainSample>& rows,int l,int r,int idx,int depth,Random& rng){
        int n=r-l,total=0;
        for(int i=l;i<r;i++)total+=rows[i].result;
        nodes[idx].mean=float(total)/(n+1);
        if(depth>=14||n<130||std::abs(total)>n-7)return;
        double gain=1.6;
        int key=-1,cut=0;
        int features[ChainSample::count];
        for(int i=0;i<ChainSample::count;i++)features[i]=i;
        int tryN=depth==0?12:8;
        for(int k=0;k<tryN;k++)std::swap(features[k],features[k+rng.r(ChainSample::count-k)]);
        struct Hist{int count=0,sum=0;};
        Hist hist[12][64]{};
        for(int i=l;i<r;i++){
            auto& v=rows[i];
            for(int j=0;j<tryN;j++){
                auto& t=hist[j][v.x[features[j]]];
                t.count++;t.sum+=v.result;
            }
        }
        for(int j=0;j<tryN;j++){
            int m=0,sum=0;
            for(int t=0;t<63;t++){
                m+=hist[j][t].count;sum+=hist[j][t].sum;
                if(!hist[j][t].count||m<35||n-m<35)continue;
                double d=double(sum)/m-double(total-sum)/(n-m);
                double g=d*d*m*(n-m)/n;
                if(g>gain)key=features[j],cut=t,gain=g;
            }
        }
        if(key<0)return;
        int mid=std::partition(rows.begin()+l,rows.begin()+r,[&](const ChainSample& a){return a.x[key]<=cut;})-rows.begin();
        int next=nodes.size();nodes[idx].col=key;nodes[idx].threshold=cut;nodes[idx].next=next;
        nodes.resize(next+2);
        grow(rows,l,mid,next,depth+1,rng);grow(rows,mid,r,next+1,depth+1,rng);
    }
    void train(std::vector<ChainSample>& rows,Random& rng){
        nodes.clear();
        for(int t=0;t<Trees;t++){
            for(int i=int(rows.size())-1;i>0;i--)std::swap(rows[i],rows[rng.r(i+1)]);
            roots[t]=nodes.size();nodes.emplace_back();
            grow(rows,0,std::min(1200000,int(rows.size()*3/4)),roots[t],0,rng);
        }
    }
};
// Estimate the owner of empty intersections from the nearby living stones.
// Each bucket and its colour-reversed counterpart share all observations.
struct Influence {
    int data[N];
    template<class F> void init(const State& b,F strength){
        int power[N]{};
        for(int i=0;i<361;i++){
            int p=point(i);
            if(b.group(p)==p)power[p]=int(std::round(std::clamp(strength(p),-1.f,1.f)*60));
        }
        std::fill_n(data,N,0);
        for(int i=2;i<=20;i++){
            int row=0;
            for(int j=2;j<=20;j++){
                int p=i*S+j;
                row+=power[b.group(p)];
                data[p]=data[p-S]+row;
            }
        }
    }
    int square(int p,int r)const{
        int i=p/S,j=p%S,x=std::max(1,j-r-1),y=std::max(1,i-r-1)*S;
        int a=std::min(j+r,20),c=std::min(i+r,20)*S;
        return data[c+a]+data[y+x]-data[y+a]-data[c+x];
    }
    static constexpr int bins=51*35*6*7;
    int key(int p,const BoxMap& box,int sign=1)const{
        int s1=square(p,1),s2=square(p,2),s4=square(p,4);
        int close=std::clamp((s1*4+s2)/64,-25,25);
        int far=std::clamp(s4/70,-17,17);
        int stones=box.square(p,2);
        int n=std::min(6,((stones&511)+(stones>>9))/3);
        return (((close*sign+25)*35+17+sign*far)*6+std::min(6,line(p))-1)*7+n;
    }
};
struct Evaluator {
    Survival forest;
    std::vector<float> territory;
    float predict(const State& b,int turn,float* out=nullptr)const{
        if(territory.empty())return 0;
        BoxMap box;box.init(b);
        Influence field;
        float val=0;
        field.init(b,[&](int p){
            auto f=box.describe(b,p,turn);
            float x=forest.predict(f)*(b.color(p)==1?1.f:-1.f);
            val+=x*b.sz(p);
            if(out){
                int q=p;do{out[q]=x;q=b.v[q].next;}while(q!=p);
            }
            return x;
        });
        for(int i=0;i<b.nb;i++){
            int p=b.blanks[i];
            float x=territory[field.key(p,box)];
            if(out)out[p]=x;
            val+=x;
        }
        return val-komi;
    }
    void fit(const std::vector<task::Game>& games,Random& rng){
        std::vector<ChainSample> rows;rows.reserve(3500000);
        std::vector<int> freq(Influence::bins),sum(Influence::bins);
        for(int phase=0;phase<2;phase++){
            for(auto& game:games){
                Board fin,b;History h{};
                for(auto& m:game.moves)fin.play(m.played,h);
                int target[N]{};
                for(int i=0;i<361;i++){
                    int p=point(i),s=fin.color[p];
                    if(!s)for(int d:dirs)if(fin.color[p+d]!=3)s|=fin.color[p+d];
                    target[p]=(s==1)-(s==2);
                }
                int sample=rng.r(16);
                for(auto& m:game.moves){
                    if(b.ply==sample){
                        sample+=13+rng.r(8);
                        State st{};st.init(b);BoxMap box;box.init(st);int s=b.us();
                        if(phase==0){
                            for(int i=0;i<361;i++){
                                int p=point(i);if(st.group(p)!=p)continue;
                                auto f=box.describe(st,p,s);
                                f.result=target[p]*(st.color(p)==1?1:-1);
                                rows.push_back(f);
                            }
                        }else{
                            Influence field;
                            field.init(st,[&](int p){
                                auto f=box.describe(st,p,s);
                                return forest.predict(f)*(st.color(p)==1?1:-1);
                            });
                            for(int j=0;j<st.nb;j++){
                                int p=st.blanks[j];
                                for(int side:{1,-1}){
                                    int k=field.key(p,box,side);
                                    sum[k]+=target[p]*side;freq[k]++;
                                }
                            }
                        }
                    }
                    b.play(m.played,h);
                }
            }
            if(!phase)forest.train(rows,rng);
        }
        territory.resize(Influence::bins);
        for(int i=0;i<Influence::bins;i++){
            int near=i/(35*42)-25,far=(i/42)%35-17;
            float base=std::tanh(near*.085f+far*.043f);
            territory[i]=(sum[i]+base*90)/(freq[i]+90);
        }
    }
    void save(std::ostream& out)const{
        int n=forest.nodes.size();
        out.write((const char*)&n,sizeof n);
        if(n){
            out.write((const char*)forest.roots,sizeof forest.roots);
            out.write((const char*)forest.nodes.data(),n*sizeof(Split));
            out.write((const char*)territory.data(),territory.size()*sizeof(float));
        }
    }
    void load(std::istream& in){
        int n=0;
        if(!in.read((char*)&n,sizeof n)||n<=0||n>700000)return;
        forest.nodes.resize(n);territory.resize(Influence::bins);
        in.read((char*)forest.roots,sizeof forest.roots);
        in.read((char*)forest.nodes.data(),n*sizeof(Split));
        in.read((char*)territory.data(),territory.size()*sizeof(float));
    }
};

struct Model {
    Evaluator land;
    std::vector<Byte> responses;
    std::vector<float> lograte;
    Byte policy[65536][3]{};
    void prepare(){
        if(lograte.empty())return;
        for(int i=0;i<65536;i++)for(int s:{1,2}){
            int t=syms.canonical[relative(i,s)].code;
            float w=lograte[2048+t]+.55f*lograte[78000+3*t+1]+.45f*lograte[78000+3*t+2];
            policy[i][s]=Byte(std::min(220.f, std::max(1.f,8*std::exp(.9f*w))));
        }
    }
    float rate(const State& b,int p,int s,const Info& z)const{
        if(lograte.empty())return 0;
        Feature f;f.encode(b,p,s,z);
        float w=0;
        for(int k=0;k<13;k++)w+=lograte[f.id[k]];
        for(int k=13;k<21;k++)w+=cfg::detail*lograte[f.id[k]];

        return w;
    }
    void load(std::istream& in) {
        lograte.resize(Feature::Z);
        if(!in.read((char*)lograte.data(),Feature::Z*sizeof(float)))lograte.clear();
        responses.resize(ReplySize);
        if(!in.read((char*)responses.data(),ReplySize))responses.clear();
        land.load(in);
        prepare();
    }
    void ablate(unsigned){}
    void save(std::ostream& out)const{
        if(!lograte.empty())out.write((const char*)lograte.data(),Feature::Z*sizeof(float));
        if(!responses.empty())out.write((const char*)responses.data(),responses.size());
        land.save(out);
    }
    void fit(const std::vector<task::Game>& games,uint64_t seed){
        // Fit one categorical distribution at a time by iterative proportional
        // fitting. Each position supplies one unit of mass, distributed over
        // available moves by the product of all current ratios.
        Random rng{mix(seed)|1};
        struct Row{ Feature f;float w; };
        struct Training {int begin,end;float mass;};
        ReplyFit replyFit;
        std::vector<Row> moves;
        std::vector<Training> examples;
        const int M=Feature::Z,K=Feature::K;
        std::vector<double> observed(M),expected(M);
        std::vector<float> rate(M,1.f);
        size_t ns=0;
        for(auto& game:games)ns+=game.moves.size();
        moves.reserve(std::min(ns*76, size_t(200000000)));
        for(const auto& game:games){
            Board b,fin;History h{};
            for(auto& m:game.moves)fin.play(m.played,h);
            for(auto& m:game.moves){
                int p=m.played;
                if(!p||b.ply>315||b.occupied>=282|| (b.ply>235 && rng.r(2))){
                    b.play(p,h);continue;
                }
                State st{};st.init(b);int s=b.us();
                float mass=1;
                if((game.margin_black>0)==(s==1))mass*=cfg::winBoost;
                if(fin.color[p]!=s)mass*=cfg::keepStone;
                int begin=moves.size();
                float v[N]{},total=0;
                for(auto x:m.visits){v[x.first]=std::sqrt(float(x.second))*x.second;total+=v[x.first];}
                for(int j=0;j<st.nb;j++){
                    int q=st.blanks[j],sf=st.ok(q,s);
                    if(!sf||st.pat(q).eye[s]||sf==1)continue;
                    int weight=1;
                    if(v[q]==0&&q!=p && dist(q,b.last)>5 && dist(q,b.prev)>5) {
                        weight=9;
                        if(rng.r(weight))continue;
                    }
                    Info z;z.inspect(st,q,s,sf,0);
                    Feature f;f.encode(st,q,s,z);
                    float freq=.50f*(q==p)+.5f*v[q]/std::max(total,1.f);
                    if(dist(q,b.last)<=3)replyFit.update(replyKey(st,q,s,dist(q,b.last)==3),freq);
                    float target=freq*mass;
                    if(target>0)for(auto k:f.id)observed[k]+=target;
                    moves.push_back({f,float(weight)});
                }
                if(begin<int(moves.size()))examples.push_back({begin,int(moves.size()),mass});
                b.play(p,h);
            }
        }
        constexpr float smooth[K]={40,40,13,9,9,10,9,8,14,7,9,8,9,12,12,10,10,13,12,11,10};
        for(int pass=0;pass<5;pass++)for(int k=0;k<K;k++){
            std::fill(expected.begin(),expected.end(),0.);
            for(auto e:examples){
                double sum=0;
                for(int i=e.begin;i<e.end;i++)sum+=moves[i].w;
                double inv=e.mass/sum;
                for(int i=e.begin;i<e.end;i++)expected[moves[i].f.id[k]]+=moves[i].w*inv;
            }
            for(int i=0;i<M;i++){
                if(expected[i]==0)continue;
                double old=rate[i];
                double replacement=(observed[i]+smooth[k]*cfg::shrink)/(expected[i]/old+smooth[k]*cfg::shrink);
                rate[i]=float(std::clamp(replacement,.008,160.));
                expected[i]=rate[i]/old;
            }
            for(auto& r:moves)r.w*=expected[r.f.id[k]];
        }
        moves.clear();moves.shrink_to_fit();
        auto old=std::move(lograte);
        auto oldReply=std::move(responses);
        replyFit.finish(responses);
        if(oldReply.size()==responses.size())for(size_t i=0;i<responses.size();i++)responses[i]=Byte(cfg::retain*oldReply[i]+(1-cfg::retain)*responses[i]+.5f);
        land.fit(games,rng);
        lograte.resize(M);
        for(int i=0;i<M;i++)lograte[i]=std::log(rate[i]);
        if(old.size()==lograte.size())for(int i=0;i<M;i++)lograte[i]+=cfg::retain*(old[i]-lograte[i]);
        prepare();
    }
};

// Evaluate space for extensions and the relation to neighbouring stones.
// The two axes are interchangeable, including in corners.
inline float spacePrior(const State& b,int p,int s,const Info& z){
    int near[4]={99,99,99,99}, n[4]={}, knight[3]={},jump[3]={},two[3]={};
    int edge=z.line1,corner=z.line2;
    for(int y=-4;y<=4;y++)for(int x=-4;x<=4;x++){
        int q=p+y*S+x;
        if(q<0||q>=N||b.color(q)==0||b.color(q)==3)continue;
        int d=std::abs(x)+std::abs(y)+std::max(std::abs(x),std::abs(y));
        if(d>9||std::abs(p%S-q%S)!=std::abs(x))continue;
        int c=b.color(q);near[c]=std::min(near[c],d);
        ++n[c];
        knight[c]+=d==5;jump[c]+=d==4;two[c]+=d==6&&x*y==0;
    }
    int a=near[s],o=near[3-s],k=std::min(a,o);
    float w=0;
    bool opening=b.nb>260;
    if(k>9){
        if(edge==3 && corner==4)return 7.85f;
        if(edge==4 && corner==4)return 8.2f;
        if(edge==3 && corner==3)return 5.3f;
        if(corner==5&&edge>=3&&edge<=4)return 4.1f;
        if(edge==3||edge==4)return opening?2.85f:1.0f;
        if(edge==5)return opening?.8f:.0f;
        if(edge<=2)return -3;
        return -1;
    }
    if(edge<=1)return -2.5f;
    w+=edge==3?1.6f:edge==4?1.5f:edge==5?.6f:edge==2?-.9f:0;
    if(o<10&&a<10)w+=1.f;
    if(k==4||k==5){
        if(k==4)w+=jump[s]?(o<=6?1.85f:1.22f):.7f;
        if(k==5)w+=knight[s]?1.6f:1.15f;
        if(edge==3&&corner<=6){
            if(n[3-s]==1&&n[s]==0&&knight[3-s])w+=2.85f;
            else if(n[s]==1 && !n[3-s] && knight[s])w+=2.2f;
            else w+=1.0f;
        }
        if(n[s]>=3&&o>6)w-=1.5f;
        if(n[3-s]>=3&&a>6)w-=1.1f;
    }else{
        if(k==6||k==7)w+=1.f;
        if(k==6&&two[s]&&edge==3)w+=1.f;
        if(edge==3||edge==4){
            if(corner<7)w+=1.f;
            if(n[s]&&n[3-s])w+=.55f;
            if(n[s]==1&&!n[3-s]&&corner<=6)w+=.85f;
        }
    }
    if(a<=6 && o<=6)w+=.4f;
    if(edge==2 && !opening)w+=.5f;
    return w;
}
// Early play: prefer unclaimed corners, safe extensions, and a base for
// isolated groups. Scale this down as the position becomes more crowded.
inline float opening(const State& b,int p,int s,const Info& z){
    if(b.nb<226)return 0;
    int a=z.line1,k=z.line2;
    float factor=std::min(1.f,(b.nb-226)/92.f);
    if(z.take||z.save||z.wins||z.atari>=2)return 0;
    if(a<3)return -1.18f*factor;
    if(a>5 && !z.us && !z.them)return -.85f*factor;
    if(a>5)return -.35f*factor;
    int h=0,t=0,black=0,white=0;
    int my=99,op=99;
    for(int i=-4;i<=4;i++)for(int j=-4;j<=4;j++){
        int q=p+i*S+j;
        if(q<0||q>=N||std::abs(p%S-q%S)!=std::abs(j))continue;
        int c=b.color(q);if(!c||c==3)continue;
        int d=dist(p,q);if(d>9)continue;
        if(c==s)my=std::min(my,d),h++,black+=10-d;
        else op=std::min(op,d),t++,white+=10-d;
    }
    int d=std::min(my,op);float w=0;
    if(k<=4 && d>9)w+=k==4?2.8f:.5f;
    if(k>=5 && k<=6 && a<=4 && h+t==1){
        if(d==5)w+=a==3?1.55f:1.f;
        if(d==4)w+=.75f;
        if(d==7)w+=.62f;
    }
    if(d>=4 && d<=7 && (a==3||a==4)){
        if(h<=2 && t<=2 && my!=99)w+=1.02f;
        if(op<=6&&my<=6)w+=.6f;
        if(d==6 && a==3)w+=.5f;
    }
    if(k==3&&a==3&&op==3&&t==1&&h==0)w+=1.05f;
    if(black>=16 && op>6)w-=1.6f;
    if(white>=16 && my>6)w-=1.25f;
    if(z.them>0 && z.us==0 && !z.du && !(z.cut>1 || z.attack))w-=1.45f;
    if(z.us && !z.them && !z.dt && !z.extend && z.connect==1)w-=1.2f;
    if(a==5 && d>4)w-=.6f;
    return factor*w;
}

inline float prior(const State& b,int p,int s,int safety,int read,const Model& model){
    Info z;z.inspect(b,p,s,safety,read);
    int edge=z.line1,far=z.line2;
    int dlast=dist(p,b.last),dprev=dist(p,b.prev);
    float w=0;
    bool local=z.us+z.them+z.du+z.dt!=0;
    bool open=b.nb>265;
    bool fight=(z.them+z.dt)&&(z.us+z.du);
    if(!local)w=spacePrior(b,p,s,z);
    else{
        w+=1.0f;
        if(z.them && z.us)w+=.68f;
        if(fight)w+=1.1f;
        if(z.du&&!z.us)w+=.78f;
        if(!z.us&&!z.them&&z.dt)w+=.75f;
        if(z.us && z.du && !z.dt && !z.them)w-=1.18f;
        if(z.us>=2&&z.connect==1)w-=2.4f;
        if(z.them>=2&&z.cut==1 && !z.take && !z.attack)w-=2.1f;
        if(z.cut>=2)w+=z.canEscape>=2?1.12f:.15f;
        if(z.connect>=2)w+=z.canEscape>=2?1.1f:-1.15f;
        if(z.save)w+=2.0f+.55f*std::min(z.save,7);
        if(z.take)w+=(z.canEscape>=2?1.2f:-.4f)+.45f*std::min(z.take,7);
        if(z.extend)w+=.44f+.25f*std::min(z.extend,4);
        if(z.attack)w+=.22f+.16f*std::min(z.attack,4);
        if(z.atari>=2)w+=2.25f;
        if(z.wins)w+=1.18f+.32f*std::min(z.urgent,6);
        if(z.weak)w+=.38f;
        if(z.weakEnemy)w+=.25f;
        if(edge==3||edge==4)w+=open?1.2f:.66f;
        if(edge==1)w-=z.take||z.save?1.5f:3.35f;
        if(edge==2)w-=open?1.37f:.52f;
        if(open && !fight && !z.take && !z.save)w-=.65f;
        if(z.liberties==2 && !z.take)w-=z.us?.65f:1.36f;
        if(edge==3&&far==3 && z.dt==1 && !z.us&&!z.them&&!z.du && open)w+=1.7f;
        if(edge==4 && z.them==1&&!z.du&&!z.us&&!z.dt&&open)w-=.45f;
        if(z.lost)w=std::min(w,1.0f)-3.5f;
    }
    if(dlast<=8){
        static const float proximity[]={0,0,2.03f,1.85f,1.45f,1.10f,.71f,.45f,.26f};
        w+=proximity[dlast];
    }
    if(dprev<=5)w+=.62f;
    if(!model.lograte.empty()){
        float mix=cfg::learned;
        if(!local && far<5 && edge>=3 && b.nb>=312)mix*=.42f;
        float key=2.1f+model.rate(b,p,s,z);
        float tactical=z.lost?-5.5f:z.wins?1.8f:0;
        w=w*(1-mix)+mix*(key+tactical);
    }
    if(cfg::plan)w+=cfg::plan*opening(b,p,s,z);
    if(cfg::openingBias && b.nb>=260 && !z.save && !z.take && (z.line1==3||z.line1==4)){
        if(!z.them&&!z.us)w+=cfg::openingBias;
    }
    if(cfg::edgeBonus && b.nb<230 && z.line1==2 && fight)w+=cfg::edgeBonus;
    if(cfg::distDecay && dlast<=10)w-=cfg::distDecay*(10-dlast)*.24f;
    if(dlast<=5)w+=(cfg::response-1.f)*(2.75f-.36f*dlast);
    if(z.save>1 && z.liberties>=2)w+=cfg::rescueUrgency;
    if(z.cut>=2 && z.canEscape>=2)w+=cfg::cutUrgency;
    if(z.take>0&&z.canEscape<2)w-=cfg::penalty;
    if(cfg::cover&&z.connect>=2&&z.canEscape>=2)w+=cfg::cover;
    if(cfg::linkage&&z.us>0&&z.liberties==3&&z.them>0)w+=cfg::linkage;
    if(cfg::aggressiveness&&z.them&&!z.us&&z.liberties>=2&&z.cut>=2)w+=cfg::aggressiveness;
    if(cfg::policyEarly&&b.nb>285&&edge<=4&&edge>=3&&far<=5&&!local)w+=cfg::policyEarly;
    if(cfg::replyBias && dlast<=3 && !model.responses.empty()){
        int idx=replyKey(b,p,s,dlast==3);
        w+=cfg::replyBias*std::log((model.responses[idx]+2)*.055f);
    }
    if(z.lost)w=std::min(w,0.1f);
    if(safety==1)w-=8.f;
    return w;
}

// Box sums of the final ownership give a lower-variance AMAF signal.
// Sum both a local square and a wider square. Points are credited to
// the mover only relative to the node's unconditional territorial mean.
struct Territory {
    float total=0,color[N]{},value[N]{};
    void compute(const State& b,const float* pred=nullptr){
        float sum[20][20]{};
        for(int i=0;i<19;i++){
            float row=0;
            for(int j=0;j<19;j++){
                int p=(i+2)*S+j+2;
                int c=b.color(p);if(!c){
                    for(int d:dirs)if(b.color(p+d)!=3)c|=b.color(p+d);
                }
                color[p]=pred?pred[p]:(c==1)-(c==2);
                row+=color[p];
                sum[i+1][j+1]=sum[i][j+1]+row;
            }
        }
        total=sum[19][19];
        for(int i=0;i<19;i++)for(int j=0;j<19;j++){
            auto box=[&](int r){
                int u=std::max(0,i-r),v=std::max(0,j-r);
                int a=std::min(19,i+r+1),d=std::min(19,j+r+1);
                return sum[a][d]+sum[u][v]-sum[a][v]-sum[u][d];
            };
            value[(i+2)*S+j+2]=2*box(cfg::radius)+box(cfg::radius+3);
        }
    }
};

// All tree statistics are from the node mover's perspective. Area and
// AMAF statistics are centered against that node's sample mean, which
// lets exploration compare a local swing with the whole-board result.
struct Node;
struct Edge {
    int p=0,n=0;
    float prior=0,penalty=0,sum=0,amaf=0,rsum=0;
    float area=0,local=0,sub=0,owner=0;
    float diff=0,overlap=0,cov=0;
    float predicted=0;
    float key=0,impact=0,earlier=0;
    int shape=0;
    Node *child=nullptr;
};
struct Node {
    Edge e[144];
    int n=0,k=0;
    float sum=0,scale=0,value=0,estimated=0,phase=0,winBonus=0,earlyPhase=0;int turn=1;
    void init(const State& b,int s,int depth,const Model& model,const Board* root=nullptr,const History* h=nullptr){
        std::pair<float,int> a[362];
        int m=0;
        if((cfg::estimate||cfg::staticBias) && depth<=cfg::depthEval)value=model.land.predict(b,s);
        phase=std::clamp((225-b.nb)*.008f,0.f,1.f);turn=s;
        earlyPhase=std::clamp((b.nb-240)/90.f,0.f,1.f);
        winBonus=std::clamp(cfg::bonus+cfg::finisher*phase,.0f,.92f);
        scale=(1-winBonus)/(4.2f+.15f*b.nb);
        for(int i=0;i<b.nb;i++){
            int p=b.blanks[i];
            if(b.pat(p).eye[s])continue;
            int t=b.ok(p,s);
            if(!t || (root&&!root->legal(p,*h)))continue;
            if(t==1&&b.nb>95)continue;
            int read=depth<=cfg::ladderDepth?(depth==0?100:24):0;
            float w=prior(b,p,s,t,read,model);
            if(cfg::strategy && b.nb>=225 && line(p)>=3 && line(p)<=4)w+=cfg::strategy;
            if(cfg::support && b.nb>=130){
                int k=0,o=0;
                for(int d:around)k+=b.color(p+d)==s,o+=b.color(p+d)==3-s;
                if(!k && o)w-=cfg::support;
            }
            if(b.nb<150)w*=cfg::endgame;
            a[m++]={w,p};
        }
        if(!m||b.nb<125)a[m++]={b.nb<80?1.3f:-3.f,0};
        k=std::min(cfg::candidates,m);
        std::partial_sort(a,a+k,a+m,std::greater<std::pair<float,int>>());
        float norm=0;
        for(int i=0;i<k;i++){
            auto& r=e[i];r.p=a[i].second;r.shape=b.v[r.p].pattern;
            float delta=std::max(-cfg::priorClip,a[i].first-a[0].first);
            r.prior=std::exp(delta*cfg::temperature);norm+=r.prior;
            r.penalty=delta*cfg::bias*(1-cfg::priorDecay*phase);
        }
        for(int i=0;i<k;i++)e[i].prior/=norm;
    }
    float urgency(const Edge& a)const{
        float g=sum/n,m=a.area/n;
        float info=(a.local-a.amaf*m)/(a.amaf+52);
        float tactical=(a.cov-a.diff*(g*(1-cfg::localMix)+m*cfg::localMix))/(a.overlap+52);
        float own=a.owner/(n+12.f);
        return (info+tactical)*.5f-.045f*own*own+cfg::poolUrgency*.12f*a.penalty;
    }
    // Interpolate direct MC and RAVE estimates, adding a prior-weighted
    // exploration term. Direct evidence dominates as a branch matures.
    Edge* choose(){
        if(!n)return e;
        float base=sum/n;
        float sqrtN=std::sqrt(float(n));
        float high=-1e10;
        Edge* best=e;
        int active=std::min(k,12+int(sqrtN*cfg::breadth));
        for(int i=0;i<active;i++){
            auto& a=e[i];
            float support=a.amaf*(1-cfg::balance)+a.overlap*cfg::balance;
            float eff=(support+22)/(1+support/cfg::equiv);
            float mean=a.area/n;
            float global=a.rsum-a.amaf*base;
            float local=a.local-a.amaf*mean;
            float mix=cfg::localMix;
            float raw=(1-mix)*global+mix*local;
            float rmean=(1-mix)*base+mix*mean;
            raw=raw*(1-cfg::balance)+(a.cov-a.diff*rmean)*cfg::balance;
            float rv=(cfg::raveWeight*(1+cfg::lateRave*phase)*raw+a.penalty*cfg::priorGames)/(support+cfg::priorGames);
            float locked=a.owner/(n+28)*(turn==1?1:-1);
            if(cfg::lossPenalty&&locked<0)rv-=cfg::lossPenalty*locked*locked;
            rv-=cfg::settled*locked*locked*locked*locked;
            rv-=cfg::confidence*locked*locked;
            rv+=a.penalty*(cfg::firstBias+cfg::priorOpening*earlyPhase+cfg::priorLate*phase)/(1.f+cfg::priorSlope*a.n);
            float perspective=turn==1?1.f:-1.f;
            float critical=(a.key-a.owner*((1-cfg::keyLocal)*base+cfg::keyLocal*mean))*perspective/(n+80.f);
            float leverage=(a.impact-a.diff*a.owner/n)*perspective/(support+50.f);
            rv+=cfg::keyPoints*critical+cfg::tacticality*leverage;
            rv+=cfg::memory*a.earlier;
            rv+=cfg::critical*(a.owner*a.owner<.7f*n*n?1:0);
            float localQ=cfg::directLocal+phase*cfg::territoryLate;
            float q=(a.sum-a.n*base)*(1-localQ)+localQ*(a.sub-a.n*mean);
            if(cfg::estimate && a.n>0){
                float pred=(a.predicted-a.n*estimated/n)*scale*(turn==1?1.f:-1.f);
                q+=(pred-q)*cfg::estimate;
            }
            if(cfg::staticBias&&a.child){
                float d=(a.child->value-value)*(turn==1?1.f:-1.f)-cfg::tempo;
                rv+=cfg::staticBias*scale*std::clamp(d,-11.f,11.f);
            }
            if(cfg::decayAMAF)eff/=1+cfg::decayAMAF*a.n;
            float val=(q*cfg::directWeight+rv*eff)/(a.n*cfg::directWeight+eff);
            if(cfg::progressive)val+=a.penalty*cfg::progressive*64.f/(64.f+a.n);
            if(cfg::tacticalPrior)val+=cfg::tacticalPrior*(mean-base*.18f)*32/(32+n);
            if(cfg::stateBias)val+=cfg::stateBias*locked/(1+a.n*.004f);
            val+=(a.prior*cfg::cpuct+cfg::noise)*sqrtN*(1+(cfg::endExplore-1)*phase)/(cfg::puctBase+a.n);
            if(cfg::explore)val+=cfg::explore/std::sqrt(a.n+2.f);
            if(val>high)high=val,best=&a;
        }
        return best;
    }
};
// A few informed replies at the start of a playout. Urgent liberties
// may be several intersections away from the opponent's last move.
inline int careful(const State& b,int s,const Model& model,Random& rng){
    int p=b.last;
    if(!p)return 0;
    int g=b.group(p);
    if(b.libs(p)==1&&b.ch[g].x!=b.ko&&rng.pct(96))return b.ch[g].x;
    int c[32],n=0;
    float w[32],total=0;
    auto add=[&](int q,float bonus){
        if(b.color(q)||b.pat(q).eye[s]||b.ok(q,s)<2)return;
        if(std::find(c,c+n,q)!=c+n)return;
        float h=prior(b,q,s,2,14,model);
        c[n]=q;
        w[n++]=total+=std::exp(std::min(6.f,(h+bonus-cfg::tenuki)*.93f));
    };
    for(int d:dirs)if(b.color(p+d)==s){
        int f=b.group(p+d);
        if(b.libs(p+d)==1){
            int z=b.counter(f,s);if(z)add(z,3);
            add(b.ch[f].x,2);
        }else if(b.libs(p+d)==2){
            int t=b.lib1(f);add(t,.45f);add(t^b.ch[f].x,.45f);
        }
    }
    if(b.ch[g].n==2){
        int t=b.lib1(g);add(t,.5f);add(t^b.ch[g].x,.5f);
    }
    for(int d:around)add(p+d,0);
    float pick=rng.r(1000000)*.000001f*(1+total);
    for(int j=0;j<n;j++)if(pick<w[j])return c[j];
    return 0;
}

// Reject a forced ladder extension while the tactical line is still
// close to the search tree. The reader has a finite node allowance.
inline bool futile(const State& b,int p,int s){
    if(!p || !b.last || b.ne(p)>2 || b.ko)return false;
    int g=0;
    for(int d:dirs)if(b.color(p+d)==s && b.libs(p+d)==1)g=b.group(p+d);
    if(!g || b.extension(p,s)>2)return false;
    State copy=b;
    copy.play(p,s);
    if(copy.libs(p)!=2 || copy.lastcap)return false;
    Reader read{26};
    return read.caught(copy,p,3-s);
}

// Each player owns its tree, response tables and random stream. Only the
// learned pattern rates and position estimator are shared between games.
struct Player {
    const Model& model;
    Random rng;
    std::vector<std::unique_ptr<Node>> pool;
    Node* tree=nullptr;
    float localHistory[3][N]{};
    U patterns[3][N]{};
    U reply[3][N]{};
    std::vector<uint32_t> continuation;
    std::vector<uint32_t> responseMap;
    void initializeMemory(){
        if(cfg::pairRate)continuation.assign(N*N*2,0);
        if(cfg::shapeRate)responseMap.assign(1<<16,0);
    }
    // A response is retrieved from the simulation history of this game
    // only. The optional shape check also verifies its local context.
    int getReply(const State& b,int s,int t,Random& r){
        if(!b.last)return 0;
        if(cfg::pairRate && t<cfg::pairHorizon){
            int key=((s-1)*N+b.prev)*N+b.last;
            unsigned rec=continuation[key];int q=rec&1023;
            if(q&&!b.color(q) && (!cfg::checkShape|| (rec>>10)==b.v[q].pattern) && r.pct(cfg::pairRate))return q;
        }
        if(cfg::shapeRate && t<cfg::shapeHorizon){
            unsigned key=(b.v[b.last].pattern*1640531513u+13331u*b.last+977u*s)&65535;
            unsigned rec=responseMap[key];int q=rec&1023;
            if(q && !b.color(q) && (rec>>10)==b.v[q].pattern && dist(q,b.last)<=6 && r.pct(cfg::shapeRate))return q;
        }
        return reply[s][b.last];
    }
    Player(const Model& m,uint64_t seed):model(m),rng{mix(seed)|1}{initializeMemory();}
    void clear(){initializeMemory();std::memset(localHistory,0,sizeof(localHistory));pool.clear();tree=nullptr;std::memset(reply,0,sizeof(reply));}
    // Retain descendants of the actual move and periodically free the
    // arena. Superko is checked against the authoritative history at root.
    void advance(int p){
        if(cfg::memory && p)for(int s:{1,2})for(int j=0;j<361;j++){
            int q=point(j);
            if(dist(p,q)<=6)localHistory[s][q]*=.28f;
        }
        Node* old=tree;
        tree=nullptr;
        if(old&&cfg::reuse)for(int i=0;i<old->k;i++)if(old->e[i].p==p)tree=old->e[i].child;
        if(!tree || pool.size()>3000){pool.clear();tree=nullptr;}
    }
    Node* expand(const State& b,int s,int depth,const Board* root=nullptr,const History* h=nullptr){
        pool.emplace_back(new Node);
        pool.back()->init(b,s,depth,model,root,h);
        return pool.back().get();
    }
    int search(const Board& board,const History& h,int budget,task::Counts& counts){
        State start{},b;start.init(board);
        int us=board.us();
        if(tree){
            for(int i=0;i<tree->k;i++)if(!board.legal(tree->e[i].p,h)){tree=nullptr;break;}
        }
        if(!tree)tree=expand(start,us,0,&board,&h);
        Node* root=tree;
        if(cfg::memory)for(int j=0;j<root->k;j++){
            Edge& a=root->e[j];
            if(a.shape==patterns[us][a.p])a.earlier=localHistory[us][a.p];
        }
        if(root->k==1){counts[root->e[0].p]=1;return 0;}
        int simulations=std::min({budget,cfg::simax,cfg::early+(361-start.nb)*(5+cfg::extra)});
        if(cfg::peak && board.ply>cfg::focusAfter)simulations=std::min({cfg::simax,budget,simulations+cfg::peak});
        if(cfg::boost && board.ply>155)
            simulations=std::min({budget,cfg::simax,simulations+(board.ply-155)*cfg::boost});
        if(cfg::accel && start.nb<180)
            simulations=std::min({budget,cfg::simax,simulations+(180-start.nb)*cfg::accel});
        if(cfg::openingVisits && board.ply<26)simulations=std::min(simulations,cfg::openingVisits);
        if(cfg::openings && board.ply<4)simulations=std::min(simulations,cfg::openings);
        if(cfg::slow && board.ply>265)simulations=std::min(simulations,cfg::slow);
        int move[1024],shape[1024];unsigned prevShape[1024];
        Node* path[96];
        Edge* branch[96];
        float own[N]{};int wins=0;int stable[N]{};
        float center=0,regionalMean[N]{};
        Territory map;
        int favorites[3][cfg::favorite]{};
        int urgent[cfg::favorite]{};
        if(cfg::priority){
            State temp=start;temp.last=temp.prev=0;temp.ko=0;
            for(int i=1;i<=2;i++){
                Node initial;
                initial.init(temp,i,4,model);
                for(int k=0;k<cfg::favorite;k++){
                    auto& e=initial.e[k%initial.k];
                    favorites[i][k]=e.p+(e.shape<<10);
                }
            }
        }
        for(int iter=0;iter<simulations;iter++){
            if(cfg::threshold && iter>=96 && (iter&127)==96){
                for(int j=0;j<start.nb;j++){
                    int p=start.blanks[j];
                    stable[p]=std::abs(own[p])>cfg::threshold*iter?(own[p]>0?1:-1):0;
                }
            }
            if(cfg::updatePool && iter>=96 && (iter&63)==32){
                std::pair<float,int> order[144];
                for(int j=0;j<root->k;j++){
                    auto& f=root->e[j];order[j]={root->urgency(f),f.p+(f.shape<<10)};
                }
                int k=std::min(root->k,cfg::favorite);
                std::partial_sort(order,order+k,order+root->k,std::greater<std::pair<float,int>>());
                for(int i=0;i<cfg::favorite;i++)urgent[i]=order[i%k].second;
            }
            b=start;
            Node* node=root;
            int s=us,depth=0,passes=board.passes;
            while(depth<90){
                auto e=node->choose();path[depth]=node;branch[depth]=e;
                int p=move[depth++]=e->p;
                shape[depth-1]=b.v[p].pattern;
                b.play(p,s);s=3-s;
                if(p)passes=0;else if(++passes>=2)break;
                if(!e->child && e->n>=cfg::expand)e->child=expand(b,s,depth);
                node=e->child;
                if(!node)break;
            }
            int length=depth;
            bool shortRun=cfg::shortRun&&board.ply<238 && rng.pct(cfg::shortRun);
            int cap=shortRun?depth+cfg::stopAfter:720;
            if(cfg::truncate && rng.pct(cfg::truncate))cap=std::max(66,start.nb-cfg::skipLast);
            if(cfg::longEnd&&board.ply>238)cap=720;
            while(length<cap && passes<2){
                int p=0;
                bool informed=length-depth<cfg::guided;
                if(informed)p=careful(b,s,model,rng);
                if(cfg::shapeRate)prevShape[length]=b.v[b.last].pattern;
                if(length>=cfg::fastTail){
                    p=b.generate(s,rng);
                }else if(!p)p=b.generate(s,rng,getReply(b,s,length,rng),model.lograte.empty()?nullptr:model.policy,
                         length<cfg::depthPool?(cfg::updatePool&&iter>=96&&rng.pct(cfg::updatePool)?urgent:favorites[s]):nullptr,model.responses.empty()?nullptr:model.responses.data(),cfg::threshold&&iter>96?stable:nullptr,informed);
                if(length-depth<cfg::ladderWindow && futile(b,p,s))
                    p=b.generate(s,rng,0,model.lograte.empty()?nullptr:model.policy,length<cfg::depthPool?favorites[s]:nullptr,
                                  model.responses.empty()?nullptr:model.responses.data(),nullptr,true);
                move[length]=p;
                shape[length++]=b.v[p].pattern;
                b.play(p,s);s=3-s;
                if(p)passes=0;else ++passes;
            }
            float score=-komi;
            if(cfg::threshold)score+=b.count(stable);
            float estimate[N];
            if(shortRun && passes<2){
                score=model.land.predict(b,s,estimate);
                map.compute(b,estimate);
            }else{
                map.compute(b);
                if(!cfg::threshold)score+=map.total;
            }
            if((score>0)==(us==1))++wins;
            if(cfg::threshold||board.ply>=205)for(int i=0;i<start.nb;i++){
                int p=start.blanks[i];
                own[p]+=map.color[p];
            }
            // One plus the ply of the first occurrence of each move.
            // Walking back through the tree also updates these first plays.
            U first[N]{};
            int winner=score>center?1:2;
            center+=(score-center)/(iter+4);
            for(int j=length-1;j>=depth;j--){
                int p=move[j];
                first[p]=j+1;
                if(cfg::LG&&p&&j>0){
                    int t=side(board.ply+j),q=move[j-1];
                    bool good=(t==winner);
                    if(cfg::regional){
                        float r=(score-center+cfg::regional*(map.value[p]-regionalMean[p]))*(t==1?1:-1);
                        good=r>cfg::keepMargin;
                    }
                    else if(cfg::localReward)good=((score-center+cfg::localReward*map.value[p])>0)==(t==1);
                    good=good && b.color(p)==t;
                    int r=dist(q,p);
                    if(j<cfg::keepFirst){
                        if(good && r<=cfg::replyRange)reply[t][q]=p;
                        else if(!good && cfg::punish && reply[t][q]==p)reply[t][q]=0;
                    }
                    if(cfg::pairRate && j<cfg::pairHorizon && j>=2){
                        int key=((t-1)*N+move[j-2])*N+q;
                        if(good && r<=cfg::pairRange)continuation[key]=(unsigned(shape[j])<<10)|p;
                        else if(!good && cfg::punish && (continuation[key]&1023)==unsigned(p))continuation[key]=0;
                    }
                    if(cfg::shapeRate && j<cfg::shapeHorizon){
                        unsigned key=(prevShape[j]*1640531513u+13331u*q+977u*t)&65535;
                        if(good && r<=6)responseMap[key]=(unsigned(shape[j])<<10)|p;
                        else if(!good && cfg::punish && (responseMap[key]&1023)==unsigned(p))responseMap[key]=0;
                    }
                }
            }
            if(cfg::regional){
                float rate=1.f/std::min(256,iter+1);
                for(int k=0;k<start.nb;k++){
                    int z=start.blanks[k];
                    regionalMean[z]+=rate*(map.value[z]-regionalMean[z]);
                }
            }
            float slope=cfg::amafSlope/length;
            float prediction=path[depth-1]->value;
            for(int j=depth-1;j>=0;j--){
                int t=side(board.ply+j);
                Node& u=*path[j];
                float binary=score>0?1.f:-1.f;
                if(cfg::sigmoid)binary=score/(std::abs(score)+cfg::sigmoid*(3+start.nb*.041f));
                float val=score*u.scale+(binary*(1-cfg::center)+(score>center?1.f:-1.f)*cfg::center)*u.winBonus;
                if(cfg::variance){
                    float pivot=std::clamp(center,-32.f,32.f)*u.scale;
                    float delta=val-pivot;
                    val=pivot+delta/(1+cfg::variance*std::abs(delta));
                }
                float w=t==1?val:-val;
                ++u.n;u.sum+=w;
                Edge& e=*branch[j];++e.n;e.sum+=w;
                u.estimated+=prediction;e.predicted+=prediction;
                first[move[j]]=j+1;
                float factor=(t==1?1:-1)*cfg::areaScale*u.scale*(1.f/3);
                e.sub+=map.value[e.p]*factor;
                for(int k=0;k<u.k;k++){
                    Edge& f=u.e[k];
                    float result=map.value[f.p]*factor;
                    f.area+=result;
                    f.owner+=map.color[f.p];
                    f.key+=map.color[f.p]*(w*(1-cfg::keyLocal)+result*cfg::keyLocal);
                    int at=first[f.p];
                    if(at){
                        float weight=1-slope*(at-j-1);
                        if(cfg::latePolicy)weight*=1+cfg::latePolicy*u.phase;
                        if(cfg::ownRave && at==j+1)weight*=1+cfg::ownRave;
                        if(cfg::timeWeight)weight/=1+cfg::timeWeight*(at-j-1);
                        if(shape[at-1]!=f.shape)weight*=cfg::disturbed;
                        bool ours=(at^j)&1;
                        if(ours){
                            f.amaf+=weight;f.rsum+=w*weight;f.local+=result*weight;
                        }
                        if(cfg::balance||cfg::tacticality||cfg::updatePool||cfg::memory){
                            float delta=ours?weight*.5f:-weight*.5f;
                            f.overlap+=weight*.5f;
                            f.diff+=delta;
                            f.impact+=map.color[f.p]*delta;
                            f.cov+=delta*(w*(1-cfg::localMix)+result*cfg::localMix);
                        }
                    }
                }
            }
            if((iter&63)==63 && iter>=cfg::minSamples){
                int hi=0,sec=0;
                for(int j=0;j<root->k;j++){
                    int n=root->e[j].n;
                    if(n>hi){sec=hi;hi=n;}
                    else if(n>sec)sec=n;
                }
                if(hi-sec>simulations-iter-1 || (cfg::runLead && hi-sec>root->n*cfg::runLead)){
                    simulations=iter+1;
                    break;
                }
            }
        }
        if(cfg::memory){
            for(int j=0;j<root->k;j++){
                auto& e=root->e[j];int p=e.p;
                float v=std::clamp(root->urgency(e)+.12f*std::abs(e.penalty),-.15f,.15f);
                localHistory[us][p]=e.earlier*cfg::memoryDecay+(1-cfg::memoryDecay)*v;
                patterns[us][p]=e.shape;
            }
        }
        if(board.ply>=205){
            int unsettled=0;
            for(int i=0;i<start.nb;i++)unsettled+=std::abs(own[start.blanks[i]])<simulations*.86f;
            if((!unsettled || board.passes) && wins>simulations*.65f &&
               (board.area()-komi)*(us==1?1:-1)>0){
                counts[0]=simulations;return simulations;
            }
        }
        int best=0;
        for(int i=0;i<root->k;i++){
            auto& e=root->e[i];
            counts[e.p]=e.n;
            if(e.n>counts[best])best=e.p;
        }
        if(cfg::clean && board.ply>=235 && !best && !board.passes && wins>simulations/3 && (board.area()-komi)*(us==1?1:-1)<0){
            // Try to finish captures before agreeing to a count.
            int take=0,k=0;
            for(int j=0;j<root->k;j++){
                auto& a=root->e[j];
                if(!a.p||own[a.p]*(us==1?1:-1)<simulations*.79f)continue;
                for(int d:dirs)if(start.color(a.p+d)==3-us&&start.libs(a.p+d)<=3&&a.n>=k){
                    k=a.n;take=a.p;
                }
            }
            if(take){counts[0]=0;counts[take]=simulations;}
        }
        return simulations;
    }
};
}
