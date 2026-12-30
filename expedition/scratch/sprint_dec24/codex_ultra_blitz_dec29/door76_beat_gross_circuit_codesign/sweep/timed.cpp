#define PATHS
#define HOOK_LIBRARY
#include "hooks.cpp"
using PathSet=vector<vector<int>>;
vector<int> groups(int v){
    vector<int> b;
    while(v){if(v&63)b.push_back(v&63);v>>=6;}
    return b;
}
struct Screen {
    Family f;T a,b;
    int g;vector<int> orbit;
    int terms[6];
    map<int,PathSet> solutions[2];
    Screen(Family f,T a,T b):f(f),a(a),b(b),g(f.g),orbit(f.symmetry(a,b)){
        for(int j=0;j<3;j++){terms[j]=a[j];terms[3+j]=b[j];}
    }
    int q(int h,int j,bool X)const{return f.site(h,terms[j],j<3,X);}
    PathSet const& projected(bool X,int k,int cap){
        auto &cache=solutions[X];
        int idx=k+(cap<<19);
        if(cache.count(idx))return cache.at(idx);
        Search ctx;
        S syn[180]{};
        for(int h=0;h<g;h++){
            W d{};
            for(int j=0;j<6;j++)if(terms[j]>=0){
                d=d^marker(q(h,j,X));
                syn[q(h,j,!X)]|=unit(h);
            }
            ctx.stab.add(d);
        }
        for(int i=0;i<2*g;i++)ctx.append(syn[i],marker(i));
        for(int v:groups(k))for(int h=0;h<g;h++){
            S s=0;W d{};
            for(int j=0;j<6;j++)if((v>>j)&1){
                int p=q(h,j,X);d=d^marker(p);s^=syn[p];
            }
            ctx.append(s,d);
        }
        ctx.shortLogical(cap,orbit,g);
        auto&out=cache[idx];
        out.swap(ctx.found);
        return out;
    }
    S choices[450][5],cover[450];
    int nchoice[450]{};
    struct Step{int i; S rest;};
    Step pool[32];
    bool solve(S s,int budget,int pending){
        if(wt(s&~pool[pending].rest)>budget)return false;
        if(!pending)return true;
        int i=pool[pending].i;
        for(int j=0;j<nchoice[i];j++)
            if(solve(s^choices[i][j],budget,pending-1))return true;
        return false;
    }
    bool survives(string x,string z,bool X,int cap){
        int k=key(x);
        auto const& words=projected(X,k,cap);
        if(words.empty())return true;
        S late[180][9]{};
        for(int j=0;j<6;j++)if(terms[j]>=0)
            for(int h=0;h<g;h++)for(int t=0;t<z[j]-'0';t++)late[q(h,j,!X)][t]|=unit(h);
        for(int i=0;i<g*2;i++){
            cover[i]=late[i][0];nchoice[i]=1;
            choices[i][0]=0;
            for(int t=7;t>=0;t--)
                if(late[i][t]!=late[i][t+1])choices[i][nchoice[i]++]=late[i][t];
        }
        int p=g*2;
        for(int v:groups(k))for(int h=0;h<g;h++,p++){
            S m=0;
            for(int j=0;j<6;j++)if(v>>j&1)m^=late[q(h,j,X)][x[j]-'0'];
            choices[p][0]=m;
        }
        for(auto const &word:words){
            int count=0;S m=0;
            pool[0].rest=0;
            for(int i:word){
                if(i>=g*2)m^=choices[i][0];
                else{
                    pool[count+1]={i,pool[count].rest|cover[i]};count++;
                }
            }
            if(solve(m,cap-int(word.size()),count))return false;
        }
        return true;
    }
};
#ifndef TIMED_LIBRARY
int main(int argc,char **argv){
    if(argc<2)return 2;
    int cap=stoi(argv[1]);string line;
    int prev=0;Screen *test=nullptr;
    int ct=0,ok=0;
    while(getline(cin,line)){
        if(line.empty()||line[0]=='n')continue;
        string orig=line;
        replace(line.begin(),line.end(),',',' ');
        istringstream is(line);
        int n,k,w,l,m,t,r,d,norb,p,total,D;T a,b;string x,z;
        is>>n>>k>>w>>l>>m>>t>>r;
        for(int &v:a)is>>v;
        for(int &v:b)is>>v;
        is>>d>>norb>>p>>total;
        if(!total||p<cap-1||cap<p)continue;
        is>>D>>x>>z;
        if(!is)return 1;
        if(!test||prev!=n||test->a!=a||test->b!=b||test->f.r!=r||test->f.l!=l||test->f.t!=t){
            delete test;
            test=new Screen(Family(l,m,t,r),a,b);prev=n;
        }
        ++ct;
        if(test->survives(x,z,true,cap)&&test->survives(z,x,false,cap)){
            cout<<orig<<endl;ok++;
        }
        if(ct%250==0)cerr<<ct<<" "<<ok<<endl;
    }
    cerr<<"finished "<<ct<<" "<<ok<<endl;
    delete test;
}
#endif
