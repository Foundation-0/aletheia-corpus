#include "witt.hpp"
Solver solver;
struct Vertex {Scheme s;vector<int> adj;bool immediate=false;int depth=-1;Result result;};
vector<Vertex> G;
map<Scheme,int> ids;
map<int,int> distance_from_split,degree,h_nontriv,h_matched,h_sizes,visited_steps;
uint64_t edges=0;
int main(){
    auto base=readscheme(47);sort(base.begin(),base.end());
    set<Scheme> initial;
    for(int i=0;i<47;i++)for(int k=0;k<3;k++)for(int j=0;j<47;j++)if(i!=j){
        Scheme s=base;s.push_back(s[i]);s.back()[k]=s[j][k];s[i][k]^=s[j][k];sort(s.begin(),s.end());initial.insert(s);
    }
    ofstream out("vertices.jsonl"),comps("components.jsonl");
    int cls=0,wmin=4096,wmax=0;uint32_t deep=0,walk_states=0;
    mt19937 rng(4892027);
    while(initial.size()){
        int start=G.size();
        auto visit=[&](Scheme s){
            auto[it,newly]=ids.emplace(s,G.size());if(newly)G.push_back({move(s)});
            int index=it->second;check(index>=start);return index;
        };
        visit(*initial.begin());
        for(int u=start;u<int(G.size());u++){
            auto s=G[u].s;
            int merges=0;
            for(int i=0;i<48;i++)for(int j=0;j<i;j++){
                int k=-1,common=0;
                for(int a=0;a<3;a++)if(s[i][a]==s[j][a]){k=a;common++;}
                if(common==0)continue;
                check(common<3);
                if(common==2){
                    int h=0;while(s[i][h]==s[j][h])h++;
                    auto z=s;z[i][h]^=s[j][h];z.erase(z.begin()+j);sort(z.begin(),z.end());
                    check(z==base);merges++;
                }else for(int a=1;a<=2;a++){
                    int l=(k+a)%3,m=(k+3-a)%3;
                    auto z=s;z[i][l]^=s[j][l];z[j][m]^=s[i][m];sort(z.begin(),z.end());
                    int v=visit(move(z));G[u].adj.push_back(v);
                }
            }
            G[u].immediate=initial.erase(s);check(merges==int(G[u].immediate));
            sort(G[u].adj.begin(),G[u].adj.end());
            check(adjacent_find(G[u].adj.begin(),G[u].adj.end())==G[u].adj.end());
        }
        int n=G.size()-start,hits=0,diam=0,nedges=0;h_sizes[n]++;
        vector<int>q;
        for(int u=start;u<start+n;u++){
            auto &x=G[u];if(x.immediate){q.push_back(u);x.depth=0;hits++;}
            nedges+=x.adj.size();
            for(int v:x.adj)check(binary_search(G[v].adj.begin(),G[v].adj.end(),u));
        }
        nedges/=2;edges+=nedges;
        for(int z=0;z<int(q.size());z++){
            int u=q[z];for(int v:G[u].adj)if(G[v].depth<0){G[v].depth=G[u].depth+1;q.push_back(v);}
        }
        check(int(q.size())==n);int far=G[q.back()].depth;
        for(int u=start;u<start+n;u++){
            vector<int>d(n,-1);q={u};d[u-start]=0;
            for(int z=0;z<n;z++)for(int v:G[q[z]].adj)if(d[v-start]<0){
                d[v-start]=d[q[z]-start]+1;q.push_back(v);
            }
            diam=max(diam,d[q.back()-start]);
        }
        map<int,int> rk;
        for(int u=start;u<start+n;u++){
            auto &x=G[u];auto &r=x.result;r=solver.solve(x.s);check(!r.circuit.empty());
            wmin=min(wmin,(int)r.circuit.size());wmax=max(wmax,(int)r.circuit.size());
            rk[r.rank]++;h_nontriv[r.rank]++;if(x.immediate)h_matched[r.rank]++;
            degree[x.adj.size()]++;distance_from_split[x.depth]++;
            out<<"{\"id\":"<<u<<",\"component\":"<<cls<<",\"depth\":"<<x.depth<<",\"neighbors\":";
            numarr(out,x.adj);out<<",\"terms_bitmasks\":";terms(out,x.s);out<<',';r.write(out);out<<"}\n";
        }
        // A reproducible random walk from a direct split in each closed component.
        int at=start;set<int> visits{at};check(G[at].immediate);
        int steps=1024*n;
        for(int w=0;w<steps;w++){
            auto &a=G[at].adj;at=a[rng()%a.size()];visits.insert(at);
            visited_steps[G[at].result.rank]++;
        }
        deep+=steps;walk_states+=visits.size();
        comps<<"{\"id\":"<<cls<<",\"start\":"<<start<<",\"n\":"<<n<<",\"matched_splits\":"<<hits<<",\"edges\":"<<nedges<<",\"diameter\":"<<diam<<",\"max_depth\":"<<far<<",\"walk_visits_unique\":"<<visits.size()<<",\"rank_hist\":";
        histogram(comps,rk);comps<<"}\n";cls++;
        if(cls%100==0)cerr<<cls<<" components "<<G.size()<<" vertices"<<endl;
    }
    cout<<"{\"components\":"<<cls<<",\"sizes\":";histogram(cout,h_sizes);
    cout<<",\"vertices\":"<<G.size()<<",\"edges\":"<<edges<<",\"degree\":";histogram(cout,degree);
    cout<<",\"distance_from_split\":";histogram(cout,distance_from_split);
    cout<<",\"jac_rank\":";histogram(cout,h_nontriv);cout<<",\"matched_rank\":";histogram(cout,h_matched);
    cout<<",\"circuit_min\":"<<wmin<<",\"circuit_max\":"<<wmax<<",\"walk_seed_mt19937\":4892027,\"steps\":"<<deep<<",\"walk_distinct\":"<<walk_states<<",\"walk_jac_rank\":";
    histogram(cout,visited_steps);cout<<"}\n";
}
