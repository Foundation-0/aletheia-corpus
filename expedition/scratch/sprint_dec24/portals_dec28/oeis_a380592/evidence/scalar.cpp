// Exact diagonal coefficients for double round robins.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>

using Word = std::uint64_t;
using Wide = unsigned __int128;
using Scores = std::array<int, 12>;
using Big = mpz_class;

template<int K> using Count = std::conditional_t<(K <= 6), Word,
                              std::conditional_t<(K <= 9), Wide, Big>>;

static Big expand(Wide x) {
    Big z;
    mpz_import(z.get_mpz_t(), 1, 1, sizeof x, 0, 0, &x);
    return z;
}

// Sorted scores, smallest in the low seven bits. The spare bit in
// each lane lets one subtraction compare up to nine scores at once.
static Word insert_score(Word a, int x) {
    constexpr Word ones = 0x0102040810204081ULL;
    constexpr Word guard = ones * 64;
    int larger = std::popcount(((a | guard) - (x + 1) * ones) & guard);
    int used = (64 - std::countl_zero(a) + 6) / 7;
    // Zero scores also occupy slots. Store every score offset by one.
    int shift = (used - larger) * 7;
    Word low = (Word(1) << shift) - 1;
    return (a & low) | (Word(x) << shift) | ((a & ~low) << 7);
}

struct League {
    // Pair outcomes in ascending order of the pivot's points.
    static constexpr int own[] = {0,1,2,3,4,6};
    static constexpr int opp[] = {6,4,2,3,1,0};
    static constexpr int ways[] = {1,2,1,2,2,1};
    unsigned choose[48][13]{}, rows[12][70]{};
    int low[13]{};
    std::vector<Word> small[7];
    std::vector<Wide> medium[10];
    std::map<Scores,Big> large[13];
    Word misses[13]{}, hits[13]{};

    explicit League(int n) {
        for (int i=0;i<48;++i) {
            choose[i][0]=1;
            for (int j=1;j<=std::min(i,12);++j)
                choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
        }
        rows[0][0]=1;
        for (int i=1;i<n;++i)
            for (int j=0;j<=6*(i-1);++j)
                for (int v:own) rows[i][j+v]+=rows[i-1][j];
        for (int k=2;k<=std::min(9,n-1);++k) {
            low[k]=std::max(0,2*(n-1)-6*(n-k));
            int high=std::min(6*(k-1),3*(n-1));
            unsigned size=choose[high-low[k]+k][k];
            if (k<=6) small[k].assign(size,~Word(0));
            else medium[k].assign(size,~Wide(0));
        }
    }

    template<int K> Count<K> lookup(Word packed) {
        if constexpr (K==1) return packed==1;
        unsigned rank=0;
        Scores a{};
        for (int i=0;i<K;++i) {
            a[i]=int(packed & 127)-1;
            packed>>=7;
            rank+=choose[a[i]-low[K]+i][i+1];
        }
        auto& slot = [&]() -> Count<K>& {
            if constexpr (K<=6) return small[K][rank];
            else return medium[K][rank];
        }();
        if (slot!=~Count<K>(0)) { ++hits[K]; return slot; }
        ++misses[K];
        return slot=solve<K>(a);
    }

    template<int K> Big sparse(const Scores& a) {
        auto [pos, fresh]=large[K].try_emplace(a);
        if (fresh) { ++misses[K]; pos->second=solve<K>(a); }
        else ++hits[K];
        return pos->second;
    }

    template<int K> Count<K> solve(const Scores& a) {
        if constexpr (K==1) return a[0]==0;
        else {
            constexpr int m=K-1;
            int wins=-2*K*m, least=0, most=0;
            for (int i=0;i<K;++i) {
                wins+=a[i];
                least+=std::max(0,(a[i]-2*m+1)/2);
                most+=a[i]/3;
            }
            if (wins<least || wins>most) return 0;
            bool front=rows[m][a[0]]<=rows[m][a[m]];
            Count<K> sum=0;
            Scores buf{};
            visit<K>(a.data()+front,0,a[front?0:m],0,0,0,1,0,buf,sum);
            return sum;
        }
    }

    // Equal requests form a block. Enumerate weakly increasing outcome
    // indices there, restoring permutations by the running multinomial.
    template<int K>
    void visit(const int* b,int i,int need,int prev,int run,int repeat,
               Word mult,Word code,Scores& buf,Count<K>& total) {
        constexpr int m=K-1;
        bool same=i && b[i]==b[i-1];
        run=same?run+1:1;
        for (int j=same?prev:0;j<6 && own[j]<=need;++j) {
            int rem=need-own[j];
            if (!rows[m-i-1][rem]) continue;
            int x=b[i]-opp[j];
            if (x<0 || x>6*(m-1)) continue;
            int copies=same && j==prev?repeat+1:1;
            Word w=mult*ways[j]*run/copies;
            Word next=0;
            if constexpr (m<=9) next=insert_score(code,x+1);
            else buf[i]=x;
            if (i+1<m)
                visit<K>(b,i+1,rem,j,run,copies,w,next,buf,total);
            else if constexpr (m>=10) {
                Scores sorted=buf;
                std::sort(sorted.begin(),sorted.begin()+m);
                total+=sparse<m>(sorted)*w;
            } else if constexpr (m==9) total+=expand(lookup<m>(next))*w;
            else total+=Count<K>(lookup<m>(next))*w;
        }
    }

    template<int K=12> Big diagonal(int n,int s) {
        if (n==K) {
            Scores a{};
            std::fill_n(a.begin(),K,s);
            auto v=solve<K>(a);
            if constexpr (K>=10) return v;
            else return expand(v);
        }
        if constexpr (K>1) return diagonal<K-1>(n,s);
        throw std::invalid_argument("expected a team count from 1 to 12");
    }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    int n=0;
    const char* end=argv[1]+std::char_traits<char>::length(argv[1]);
    auto result=std::from_chars(argv[1],end,n);
    if (result.ec!=std::errc{} || result.ptr!=end || n<1 || n>12) return 2;
    League league(n);
    Big total=0;
    for (int s=2*(n-1);s<=3*(n-1);++s) {
        Big value=league.diagonal(n,s);
        std::cout<<n<<" "<<s<<" "<<value<<std::endl;
        total+=value;
    }
    std::cout<<n<<" all "<<total<<std::endl;
    for (int k=2;k<n;++k)
        std::cerr<<n<<" "<<k<<" "<<league.misses[k]<<" "<<league.hits[k]<<"\n";
}
