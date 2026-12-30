#define LIBRARY
#include "search.cpp"
#include <fstream>
#include <sstream>
struct Plan{int D;string x,z;};
vector<int> order(string const &s){
    vector<int> v;
    for(int i=0;i<6;i++)if(s[i]!='0')v.push_back(i);
    sort(v.begin(),v.end(),[&](int i,int j){return s[i]<s[j];});return v;
}
int key(string const &s){
    vector<int> v=order(s);
    int a=(1<<v[0])|(1<<v[1]),b=(1<<v.back())|(1<<v[v.size()-2]),c=(v.size()==6)?min(a|(1<<v[2]),b|(1<<v[3])):0;
    return min(a,b)+(max(a,b)<<6)+(c<<12);
}
#ifndef HOOK_LIBRARY
int main(int argc,char **argv){
    if(argc<3)return 2;
    int low=stoi(argv[1]),high=stoi(argv[2]);
    ifstream fp("results/sweep/orders.csv");
    string line;
    vector<Plan> plans[7];
    getline(fp,line);
    while(getline(fp,line)){
        replace(line.begin(),line.end(),',',' ');istringstream iss(line);
        int w; Plan p;iss>>w>>p.D>>p.x>>p.z;
        plans[w].push_back(p);
    }
    cout<<"n,k,w,l,m,t,r,a0,a1,a2,b0,b1,b2,d,orbits,projection_bound,passing,depth,x,z\n";
    while(getline(cin,line)){
        if(line.empty()||line[0]=='n')continue;
        string orig=line;
        replace(line.begin(),line.end(),',',' ');
        istringstream is(line);
        int n,k,w,l,m,t,r,d;T a,b;
        is>>n>>k>>w>>l>>m>>t>>r;
        for(int &v:a)is>>v;
        for(int &v:b)is>>v;
        is>>d;
        if(!is)return 1;
        Family f(l,m,t,r);
        auto orb=f.symmetry(a,b);
        int norb=set<int>(orb.begin(),orb.end()).size();
        if(!low){cout<<orig<<","<<norb<<endl;continue;}
        auto sched=plans[w];
        for(int p=low;p<=high&&p<=d;p++){
            map<int,bool> cache[2];
            vector<Plan> success;
            for(auto&pl:sched){
                auto good=[&](string s,bool X){
                    auto &book=cache[f.ab?0:X];
                    int z=key(s);
                    if(!book.count(z))book[z]=!f.shortBound(a,b,orb,p,X,order(s));
                    return book[z];
                };
                if(!good(pl.x,true)||!good(pl.z,false))continue;
                success.push_back(pl);
            }
            if(success.empty()){
                cout<<orig<<","<<norb<<","<<p<<",0,,,"<<endl;
                break;
            }
            for(auto &pl:success)cout<<orig<<","<<norb<<","<<p<<","<<success.size()<<","<<pl.D<<","<<pl.x<<","<<pl.z<<"\n";
            cout.flush();
            sched.swap(success);
        }
    }
}
#endif
