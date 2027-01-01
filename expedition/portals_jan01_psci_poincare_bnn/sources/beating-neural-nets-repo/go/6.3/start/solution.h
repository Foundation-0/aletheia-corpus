#pragma once
#include "api.h"
#include <cmath>
#include <cstring>
#include <memory>
#include <vector>
#include <iostream>

namespace learner {
using namespace go19;
using U=uint16_t;
using Byte=uint8_t;
constexpr int S=stride, N=extent;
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
                if(op==2 && !cut && (a[0]==a[2]&&a[0]==3-s || a[1]==a[3]&&a[1]==3-s)) w+=du?14:4;
                if(border && op && !us && du)w+=9;
                if(border && op && us)w+=9;
                if(us+border==4 || op+border==4) w=0;
                t.w[s]=std::min(250,w);
            }
        }
    }
};
inline const Table tab;
struct Cell { U g,next,pattern,index; Byte c; };
struct Chain { int size,n,x; };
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
    template<typename F> void eachLib(int g,F f)const{
        int p=g;int n=ch[g].n;
        if(n==1){f(ch[g].x);return;}
        do {
            for(int d:dirs)if(!color(p+d)){
                int q=p+d;f(q);if(n==2){f(ch[g].x^q);return;}
            }
            p=v[p].next;
        }while(p!=g);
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
    int defend(int g,int s,Random& rng)const{
        int z=counter(g,s);
        if(z&&rng.pct(85))return z;
        int p=ch[g].x;
        if(ok(p,s)==2)return p;
        return z;
    }
    int attack(int g,int s,Random& rng)const{
        int p=lib1(g),q=ch[g].x^p;
        int a=ne(p),b=ne(q);
        if(b>a || (a==b&&rng.r(2)))std::swap(p,q);
        if(ok(p,s)==2)return p;
        if(ok(q,s)==2)return q;
        return 0;
    }
    int local(int s,Random& rng)const{
        int p=last;
        if(!p||!group(p))return 0;
        int g=group(p);
        if(ch[g].n==1 && ch[g].x!=ko && rng.pct(96))return ch[g].x;
        int l[4],n=0;
        for(int d:dirs){
            int q=p+d;
            if(color(q)==s&&libs(q)==1)l[n++]=group(q);
        }
        if(n && rng.pct(95)){
            if(n>1)std::swap(l[0],l[rng.r(n)]);
            for(int j=0;j<n;j++){int z=defend(l[j],s,rng);if(z)return z;}
        }
        if(ch[g].n==2 && rng.pct(72)){
            int z=attack(g,s,rng);if(z)return z;
        }
        int cand[8],weight[8],total=0,k=0;
        for(int d:around){
            int q=p+d;
            if(color(q))continue;
            int w=pat(q).w[s];
            if(!w)continue;
            if(w<=4 && ne(q)<=1)continue;
            cand[k]=q;weight[k++]=total+=w;
        }
        if(k) {
            int t=rng.r(total+20);
            for(int j=0;j<k;j++)if(t<weight[j]){
                int q=cand[j];
                if(ok(q,s)==2)return q;
                break;
            }
        }
        return 0;
    }
    int generate(int s,Random& rng){
        if(!nb)return 0;
        int p=local(s,rng);
        if(p)return p;
        if(na && rng.pct(83)){
            for(int j=0;j<5 && na;j++){
                int i=rng.r(na),g=atari[i];
                if(group(g)!=g || ch[g].n!=1){atari[i]=atari[--na];continue;}
                if(ch[g].x==ko)continue;
                if(color(g)!=s)return ch[g].x;
                if(ch[g].size>1 || rng.pct(35)){
                    int q=defend(g,s,rng);if(q)return q;
                }
                break;
            }
        }
        int i=rng.r(nb);
        for(int j=0;j<nb;j++){
            int q=blanks[i]; auto &t=pat(q);
            if(!t.eye[s] && ok(q,s)==2){
                if(j>=2 || t.w[s]>=5 ||
                   (line(q)>2 && t.empty>=2) || rng.pct(line(q)>1?45:22))return q;
            }
            if(++i==nb)i=0;
        }
        return 0;
    }
    int count()const{
        int n=black-white;
        for(int i=0;i<nb;i++){
            int p=blanks[i],mask=0;
            for(int d:dirs)if(color(p+d)!=3)mask|=color(p+d);
            n+=(mask==1)-(mask==2);
        }
        return n;
    }
};

struct Model {
    void load(std::istream&) {}
    void ablate(unsigned) {}
    void fit(const std::vector<task::Game>&,uint64_t){}
    void save(std::ostream&)const{}
};
struct MoveInfo {
    int us=0,them=0,du=0,dt=0,connect=0,cut=0,save=0,take=0,attack=0,extend=0;
    int myNear=40,hisNear=40;
};
inline float prior(const State& b,int p,int s, int safety) {
    MoveInfo z;
    int edge=line(p),far=geo.loc[p]%10+1;
    int friends[4]{},foes[4]{};
    for(int d:dirs){
        int q=p+d,g=b.group(q);if(!g)continue;
        if(b.color(q)==s){
            z.us++;
            if(std::find(friends,friends+z.connect,g)!=friends+z.connect)continue;
            friends[z.connect++]=g;
            if(b.libs(q)==1)z.save+=b.sz(q);
            if(b.libs(q)==2)z.extend+=b.sz(q);
        }else{
            z.them++;
            if(std::find(foes,foes+z.cut,g)!=foes+z.cut)continue;
            foes[z.cut++]=g;
            if(b.libs(q)==1)z.take+=b.sz(q);
            if(b.libs(q)==2)z.attack+=b.sz(q);
        }
    }
    for(int i=4;i<8;i++){
        z.du+=b.color(p+around[i])==s;
        z.dt+=b.color(p+around[i])==3-s;
    }
    int dlast=dist(p,b.last),dprev=dist(p,b.prev);
    float w=0;
    bool local=z.us+z.them+z.du+z.dt!=0;
    bool open=b.nb>265;
    bool fight=(z.them+z.dt)&&(z.us+z.du);
    if(!local){
        for(int y=-3;y<=3;y++)for(int x=-3;x<=3;x++){
            int q=p+y*S+x;
            if(q<0||q>=N||abs(x)==3&&abs(y)==3)continue;
            int d=abs(x)+abs(y)+std::max(abs(x),abs(y));
            if(b.color(q)==s)z.myNear=std::min(d,z.myNear);
            if(b.color(q)==3-s)z.hisNear=std::min(d,z.hisNear);
        }
        int nearby=std::min(z.myNear,z.hisNear);
        if(edge==3||edge==4){
            if(nearby==40){
                if(far==4)w+=edge==4?5.7f:5.35f;
                else if(far==3)w+=4.4f;
                else if(far==5)w+=3.4f;
                else w+=2.5f;
            }else{
                w+=nearby==5?3.6f:nearby==4?2.6f:nearby==7?3.4f:2.25f;
                if(far<=5)w+=.45f;
                if(z.myNear<9&&z.hisNear<9)w+=.4f;
            }
        }else if(edge>=5){
            w+=(edge==5?.9f:0)+(nearby==4||nearby==5?1.1f:0);
        }else w-=2;
        if(b.nb<260&&nearby==40)w-=2.2f;
    }else{
        w+=1.1f;
        if(z.us && z.them)w+=1.05f;
        if(fight)w+=1.0f;
        if(z.du && !z.us)w+=.7f;
        if(!z.us && !z.them && z.dt)w+=.4f;
        if(z.us && z.du && !z.dt && !z.them)w-=.85f;
        if(z.us>=2&&z.connect==1)w-=2.1f;
        if(z.them>=2&&z.cut==1 && !z.take && !z.attack)w-=1.6f;
        if(z.cut>=2)w+=1.1f;
        if(z.connect>=2)w+=1.0f;
        if(z.save)w+=2.1f+.47f*std::min(z.save,6);
        if(z.take)w+=1.75f+.48f*std::min(z.take,7);
        if(z.extend)w+=.52f+.2f*std::min(z.extend,4);
        if(z.attack)w+=.74f+.18f*std::min(z.attack,4);
        if(edge==3||edge==4)w+=open?.86f:.54f;
        if(edge==1)w-=z.take||z.save?1.3f:2.9f;
        if(edge==2)w-=open?1.25f:.57f;
        if(open && !fight && !z.take && !z.save)w-=.86f;
    }
    if(dlast<=8){
        static const float proximity[]={0,0,1.7f,1.45f,1.05f,.94f,.53f,.37f,.23f};
        w+=proximity[dlast];
    }
    if(dprev<=5)w+=.48f;
    if(safety==1)w-=6.8f;
    return w;
}

struct Node;
struct Edge {
    int p=0,n=0;
    float prior=0,penalty=0,sum=0,amaf=0,rsum=0;
    Node *child=nullptr;
};
struct Node {
    Edge e[96];
    int n=0,k=0;
    float sum=0;
    void init(const State& b,int s,const Board* root=nullptr,const History* h=nullptr){
        std::pair<float,int> a[362];
        int m=0;
        for(int i=0;i<b.nb;i++){
            int p=b.blanks[i];
            if(b.pat(p).eye[s])continue;
            int t=b.ok(p,s);
            if(!t || (root&&!root->legal(p,*h)))continue;
            if(t==1&&b.nb>80)continue;
            float w=prior(b,p,s,t);
            a[m++]={w,p};
        }
        if(!m||b.nb<100||a[0].first<0)a[m++]={b.nb<80?.2f:-4.f,0};
        k=std::min(96,m);
        std::partial_sort(a,a+k,a+m,std::greater<std::pair<float,int>>());
        float scale=0;
        for(int i=0;i<k;i++){
            auto& r=e[i];r.p=a[i].second;
            float delta=std::max(-10.f,a[i].first-a[0].first);
            r.prior=std::exp(delta*.94f);scale+=r.prior;
            r.penalty=delta*.04f;
        }
        for(int i=0;i<k;i++)e[i].prior/=scale;
    }
    Edge* choose(){
        if(!n)return e;
        float base=sum/n;
        float sqrtN=std::sqrt(float(n));
        float high=-1e10;
        Edge* best=e;
        int active=std::min(k,10+int(sqrtN*2.5f));
        for(int i=0;i<active;i++){
            auto& a=e[i];
            float rv=(a.rsum-a.amaf*base)/(a.amaf+12);
            float eff=(a.amaf+9)/(1+a.amaf*.006f);
            float val=((a.sum-a.n*base)+rv*eff)/(a.n+eff);
            val+=a.penalty*(26/(26.f+a.n))+(a.prior*1.08f+.0013f)*sqrtN/(1+a.n);
            if(val>high)high=val,best=&a;
        }
        return best;
    }
};

struct Player {
    const Model& model;
    Random rng;
    std::vector<std::unique_ptr<Node>> pool;
    Player(const Model& m,uint64_t seed):model(m),rng{mix(seed)|1}{}
    void clear(){pool.clear();}
    void advance(int){}
    Node* expand(const State& b,int s,const Board* root=nullptr,const History* h=nullptr){
        pool.emplace_back(new Node);
        pool.back()->init(b,s,root,h);
        return pool.back().get();
    }
    int search(const Board& board,const History& h,int budget,task::Counts& counts){
        clear();
        State start,b;start.init(board);
        int us=board.us();
        Node* root=expand(start,us,&board,&h);
        if(root->k==1){counts[root->e[0].p]=1;return 0;}
        int simulations=std::min(budget,1650);
        int move[1024];
        Node* path[96];
        Edge* branch[96];
        float scale=1/(8+0.133f*start.nb);
        for(int iter=0;iter<simulations;iter++){
            b=start;
            Node* node=root;
            int s=us,depth=0,passes=board.passes;
            while(depth<90){
                auto e=node->choose();path[depth]=node;branch[depth]=e;
                int p=move[depth++]=e->p;
                b.play(p,s);s=3-s;
                if(p)passes=0;else if(++passes>=2)break;
                if(!e->child && e->n>=5)e->child=expand(b,s);
                node=e->child;
                if(!node)break;
            }
            int length=depth;
            while(length<760 && passes<2){
                int p=move[length++]=b.generate(s,rng);
                b.play(p,s);s=3-s;
                if(p)passes=0;else ++passes;
            }
            float score=b.count()-komi;
            float val=score*scale*.76f+(score>0?.27f:-.27f);
            Byte amaf[N]{};
            for(int j=length-1;j>=depth;j--)amaf[move[j]]=side(board.ply+j);
            for(int j=depth-1;j>=0;j--){
                int t=side(board.ply+j);
                float w=t==1?val:-val;
                Node& u=*path[j];++u.n;u.sum+=w;
                Edge& e=*branch[j];++e.n;e.sum+=w;
                amaf[move[j]]=t;
                for(int k=0;k<u.k;k++){
                    Edge& f=u.e[k];
                    if(amaf[f.p]==t){f.amaf+=1;f.rsum+=w;}
                }
            }
        }
        for(int i=0;i<root->k;i++)
            counts[root->e[i].p]=root->e[i].n;
        return simulations;
    }
};
}
