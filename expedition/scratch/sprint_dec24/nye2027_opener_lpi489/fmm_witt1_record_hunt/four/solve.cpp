#include "witt.hpp"
Solver solver;
int main(int argc,char**argv){
    auto s=readscheme(47);
    if(argc==4){
        int i=stoi(argv[1]),k=stoi(argv[2]),x=stoi(argv[3]);
        check(i>=0&&i<47&&k>=0&&k<3&&x>0&&x<65536&&x!=s[i][k]);
        Term t=s[i];s[i][k]^=x;t[k]=x;s.push_back(t);
        auto r=solver.solve(s);cout<<"{\"terms_bitmasks\":";terms(cout,s);cout<<',';r.write(cout);cout<<"}\n";return 0;
    }
    for(int R:{47,49}){
        auto x=readscheme(R);auto r=solver.solve(x);
        cout<<"{\"shape\":[4,4,4],\"rank\":"<<R<<",\"terms_bitmasks\":";terms(cout,x);cout<<',';r.write(cout);cout<<"}\n";
        cerr<<R<<" "<<r.rank<<" "<<r.circuit.size()<<endl;
    }
    map<int,int> h;
    for(int i=0;i<47;i++)for(int k=0;k<3;k++){
        auto r=solver.solve(s,i,k);check(!r.circuit.empty());h[r.circuit.size()]++;
        cout<<"{\"term\":"<<i<<",\"mode\":"<<k<<',';r.write(cout);cout<<"}\n";
    }
    histogram(cerr,h);cerr<<endl;
}
