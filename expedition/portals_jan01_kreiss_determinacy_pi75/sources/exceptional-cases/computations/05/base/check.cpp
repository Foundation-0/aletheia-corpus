#include<bits/stdc++.h>
using namespace std;
using row=array<int,8>;
struct Facet{row a,b,c;int number;};
int n;
long long D(row x,row y){return inner_product(x.begin(),x.end(),y.begin(),0LL);}
int main(int argc,char**argv){
 assert(argc>=3);string g=argv[1];n=g[1]-'0';
 row rev{0,1,2,3,4,5,6,7};if(g=="E6")rev=row{5,1,4,3,2,0};
 vector<Facet> S[256];int seq=0;
 ifstream input(argv[2]);assert(input.good());
 while(1){
   row a{},b{},c{};
   if(!(input>>a[0]))break;
   for(int i=1;i<n;i++)input>>a[i];
   for(int i=0;i<n;i++)input>>b[i];
   for(int i=0;i<n;i++)input>>c[rev[i]];
   assert(input.good());
   int I=0;for(int i=0;i<n;i++){b[i]+=c[i];assert(b[i]>=0);I|=(b[i]!=0)<<i;}
   S[I].push_back({a,b,c,++seq});
 }
 vector<int> by[256];for(int m=0;m<1<<n;m++){
   for(int i=0;i<=m;i++)if((i&m)==i&&S[i].size())by[m].push_back(i);
   sort(by[m].begin(),by[m].end(),[&](int a,int b){return S[a].size()<S[b].size();});
 }
 int total=0,fail=0;set<int> used;
 for(int arg=3;arg<argc;arg++){
   string h=argv[arg];assert(h.substr(1,2)==g);row mu{};
   for(int i=3;i<(int)h.size();i++)mu[h[i]-'1']++;
   ifstream f(h);assert(f.good());int yes=0,no=0;row x{},l{};
   ofstream missed("bad"+h);
   while(f>>x[0]){
     int I=0;
     for(int i=1;i<n;i++)f>>x[i];
     for(int i=0;i<n;i++){f>>l[i];if(l[i]>=0)I|=1<<i;}
     assert(f.good());
     int found=0;
     for(int j:by[I]){
        for(const auto&F:S[j]){
           if(D(x,F.c)+D(F.a,mu)+D(F.b,l)<0){found=F.number;break;}
        }
        if(found)break;
     }
     if(found){yes++;used.insert(found);}
     else{no++;for(int j=0;j<n;j++)missed<<x[j]<<" ";for(int j=0;j<n;j++)missed<<l[j]<<" ";missed<<endl;}
   }
   cout<<h<<" "<<(yes+no)<<" missing "<<no<<endl;total+=yes+no;fail+=no;
 }
 cerr<<"tested "<<total<<" inequalities used "<<used.size()<<" missing "<<fail<<endl;
 return fail>0;
}
