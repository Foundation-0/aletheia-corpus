#include "common.hpp"
// Ambient vector space of 4096 tensor coefficients, projected to coker(J).
// 4096 - 2117 = 1979 quotient coordinates + one redundant 64-bit linear image.
template<int N>struct B {
    Word v[N]{};
    void set(int j){v[j/64]|=1ull<<(j%64);}
    B& operator^=(B const& o){for(int i=0;i<N;i++)v[i]^=o.v[i];return *this;}
    int first()const{for(int i=0;i<N;i++)if(v[i])return i*64+countr_zero(v[i]);return -1;}
};
B<64> basis[4096];
B<32> projection[4096],slab[15][30];
Word fold[15][30];
void setup(const Scheme &s){
    int r=0;
    derivatives(s,[&](Term t,int){
        B<64> A;cells(t,[&](int u){A.set(u);});
        for(;;){int i=A.first();if(i<0)break;
            if(basis[i].first()<0){basis[i]=A;r++;break;}A^=basis[i];
        }
    });
    check(r==2117);int f=0;mt19937_64 rng(489);
    for(int i=4095;i>=0;i--){
        if(basis[i].first()<0){projection[i].set(f++);projection[i].v[31]=rng();}
        else for(int w=i/64;w<64;w++){
            Word x=basis[i].v[w];while(x){int j=64*w+countr_zero(x);if(j!=i)projection[i]^=projection[j];x&=x-1;}
        }
    }
    check(f==1979);
    derivatives(s,[&](Term t,int){B<32> a;cells(t,[&](int i){a^=projection[i];});check(a.first()<0);});
}
int imageRank(const Word vec[30]){
    Word pivot[64]={};int r=0;
    for(int a=0;a<30;a++){
        Word w=vec[a];while(w){
            int j=countr_zero(w);if(!pivot[j]){pivot[j]=w;r++;break;}w^=pivot[j];
        }
    }
    return r;
}
int fullRank(int bits){
    B<32> cols[30];int pivot[2048]={};int r=0;
    MASKBIT(h,bits)for(int i=0;i<30;i++)cols[i]^=slab[h][i];
    for(int i=0;i<30;i++)for(;;){
        int j=cols[i].first();if(j<0)break;
        check(j<1979);
        if(!pivot[j]){pivot[j]=i+1;r++;break;}
        cols[i]^=cols[pivot[j]-1];
    }
    return r;
}
int main(){
    auto s=readscheme(47);setup(s);
    ofstream file("spectra.jsonl"),exceptions("exceptional.jsonl");
    map<int,int> total,matched,isolated;int projected_fallbacks=0;
    for(int a=0;a<47;a++)for(int k=0;k<3;k++){
        auto t=s[a];int m=countr_zero(t[k]);int count=0;
        int e[15];
        for(int j=0;j<16;j++)if(j!=m){
            int col=0;e[count]=1<<j;
            for(int b=1;b<=2;b++){
                int l=(k+b)%3;
                for(int i=0;i<16;i++)if(i!=countr_zero(t[l])){
                    Term z=t;z[k]=1u<<j;z[l]=1u<<i;
                    B<32> r;cells(z,[&](int u){r^=projection[u];});
                    slab[count][col]=r;fold[count][col++]=r.v[31];
                }
            }
            check(col==30);count++;
        }
        bool external[65536]={};
        for(int j=0;j<47;j++)if(j!=a)external[s[j][k]]=external[s[j][k]^t[k]]=true;
        Word y[30]={};int x=0,nm=0;map<int,int> h;
        for(int v=1;v<32768;v++){
            int step=countr_zero((unsigned)v);
            for(int i=0;i<30;i++)y[i]^=fold[step][i];
            x^=e[step];
            int d=imageRank(y);
            if(d<30){
                projected_fallbacks++;int r=fullRank(v^(v>>1));check(r>=d);d=r;
            }
            h[2117+d]++;total[2117+d]++;
            if(external[x]){matched[2117+d]++;nm++;}else isolated[2117+d]++;
            if(d<30)exceptions<<"["<<a<<","<<k<<","<<x<<","<<(2117+d)<<","<<int(external[x])<<"]\n";
        }
        file<<"{\"term\":"<<a<<",\"mode\":"<<k<<",\"matched\":"<<nm<<",\"jac_rank\":";
        histogram(file,h);file<<"}\n";
    }
    cout<<"{\"all_splits\":";histogram(cout,total);
    cout<<",\"matched\":";histogram(cout,matched);cout<<",\"isolated\":";histogram(cout,isolated);
    cout<<",\"full_fallbacks\":"<<projected_fallbacks<<"}\n";
}
