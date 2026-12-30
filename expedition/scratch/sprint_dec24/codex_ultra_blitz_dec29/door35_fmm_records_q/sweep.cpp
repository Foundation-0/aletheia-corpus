// Exhaustive contraction of three independently enumerated sets of group dimensions.
#include <array>
#include <iostream>
#include <vector>
using namespace std;
using Profile = array<int,30>;
struct Cost { int q,z; };
struct Best { int rank=1000000; array<int,3> recipe{}; };
Cost price[17][17][17];
vector<Profile> profiles[3][17];
Best best[17][17][17][2];

int main() {
    for (auto& u : price) for (auto& v : u) for (auto& w : v) cin >> w.q >> w.z;
    for (auto& side : profiles) for (int i=4; i<=16; ++i) {
        int n=0; cin >> n;
        if (n<1 || n>10000) return 1;
        side[i].resize(n);
        for (auto& v : side[i]) for (int& x : v) {
            if (!(cin >> x) || x<0 || x>16) return 1;
        }
    }
    #pragma omp parallel for collapse(3) schedule(dynamic,1)
    for (int a=4; a<=16; ++a) for (int b=4; b<=16; ++b) for (int c=4; c<=16; ++c) {
        auto& x = profiles[0][a];
        auto& y = profiles[1][b];
        auto& z = profiles[2][c];
        auto& result = best[a][b][c];
        for (int i=0; i<int(x.size()); ++i) for (int j=0; j<int(y.size()); ++j) {
            const Cost* costs[30];
            for (int t=0; t<30; ++t) costs[t]=price[x[i][t]][y[j][t]];
            for (int k=0; k<int(z.size()); ++k) {
                int q=0, r=0;
                for (int t=0; t<30; ++t) {
                    auto w = costs[t][z[k][t]];
                    q+=w.q; r+=w.z;
                }
                if (q < result[0].rank) result[0]={q,{i,j,k}};
                if (r < result[1].rank) result[1]={r,{i,j,k}};
            }
        }
    }
    for (int a=4; a<=16; ++a) for (int b=4; b<=16; ++b) for (int c=4; c<=16; ++c) {
        cout << a << ' ' << b << ' ' << c;
        for (auto& r : best[a][b][c]) {
            cout << ' ' << r.rank;
            for (int i : r.recipe) cout << ' ' << i;
        }
        cout << '\n';
    }
}
