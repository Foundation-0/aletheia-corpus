#pragma once
#include "common.hpp"
// f=(sum of rank-one tensors minus T)/2 mod 2. J includes ALL coordinates.
// Optional extra pairs (i,k) add every direction with mode k free,
// a second mode free, and one of the unsplit vectors fixed.
struct Result{
    int rank;vector<int> circuit;
    void write(ostream&o)const{
        o<<"\"jac_rank\":"<<rank<<",\"defect\":"<<(!circuit.empty())<<",\"circuit\":";
        numarr(o,circuit);
    }
};
struct Solver{
    static constexpr int L=48;  // number of uint64 words, at most 3072 columns
    struct alignas(64) Row{
        Word v[L];
        void set(int j){v[j/64]|=1ull<<(j%64);}
    };
    Row A[4096]; int count[4096],idx[4096],cost[4096],pivot[L*64],b[4096];
    vector<int> hist[4096];
    Result solve(const Scheme &s,int extra=-1,int mode=-1){
        int n=48*s.size()+(extra>=0?512:0);check(n<=64*L);
        int W=(n+63)/64;
        memset(A,0,sizeof(A));memset(count,0,sizeof(count));
        for(auto t:s)cells(t,[&](int u){count[u]++;});
        auto append=[&](Term t,int j){cells(t,[&](int u){A[u].set(j);});};
        derivatives(s,append);
        if(extra>=0){
            int j=48*s.size();
            for(int a=1;a<=2;a++)for(int i=0;i<16;i++)for(int k=0;k<16;k++){
                auto t=s[extra];t[mode]=1u<<i;t[(mode+a)%3]=1u<<k;append(t,j++);
            }
        }
        for(int i=0;i<4096;i++){
            check((count[i]&1)==target(i));b[i]=(count[i]>>1)&1;
            int len=0;
            for(int w=0;w<W;w++)len+=popcount(A[i].v[w]);
            cost[i]=len*4096+i;idx[i]=i;hist[i].clear();
        }
        sort(idx,idx+4096,[&](int i,int j){return cost[i]<cost[j];});
        fill(pivot,pivot+n,-1);
        bool seek=true;Result res{};
        for(int z=0;z<4096;z++){
            int i=idx[z];Word* row=A[i].v;
            for(int w=0;w<W;w++)while(row[w]){
                int j=w*64+countr_zero(row[w]);int q=pivot[j];
                if(q<0){pivot[j]=i;res.rank++;goto next;}
                for(int h=w;h<W;h++)row[h]^=A[q].v[h];
                b[i]^=b[q];if(seek)hist[i].push_back(q);
            }
            if(b[i]&&seek){
                // The fundamental circuit lies in a row basis plus this one row.
                bitset<4096> support;support.set(i);
                for(int a=z;a>=0;a--){
                    int u=idx[a];if(!support[u])continue;
                    for(int q:hist[u])support.flip(q);
                }
                int total=0;
                for(int u=0;u<4096;u++)if(support[u]){res.circuit.push_back(u);total+=count[u]-target(u);}
                check(total%4==2);
                auto test=[&](Term t,int){bool p=false;cells(t,[&](int u){p^=support[u];});check(!p);};
                derivatives(s,test);
                if(extra>=0)for(int a=1;a<=2;a++)for(int i=0;i<16;i++)for(int k=0;k<16;k++){
                    auto t=s[extra];t[mode]=1u<<i;t[(mode+a)%3]=1u<<k;test(t,0);
                }
                seek=false;
            }
            next:;
        }
        return res;
    }
};
