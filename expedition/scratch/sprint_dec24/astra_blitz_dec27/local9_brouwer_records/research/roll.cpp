#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Bag{
 vector<int> v,pos;
 void reset(int n){pos.resize(n,-1);}
 void ins(int i){pos[i]=v.size();v.push_back(i);}
 void del(int i){int j=pos[i];pos[v.back()]=j;v[j]=v.back();v.pop_back();pos[i]=-1;}
 int random(mt19937 &gen){return v[gen()%v.size()];}
};
int main(int argc, char**argv) {
 int n,d,w,m;string f=argv[1];
 if(sscanf(f.c_str(),"a%d.%d.%d.%d",&n,&d,&w,&m)!=4)return 1;
 mt19937 gen(argc>3?atoi(argv[3]):42);
 int steps=atoi(argv[2]);
 vector<U> W;string s;
 ifstream seed(f);
 while(seed>>s)if(s[0]!='$')W.push_back(stoull(s,0,16));
 if(m!=int(W.size()))return 2;
 ifstream alt(f+".alt");while(getline(alt,s))W.push_back(stoull(s,0,16));
 int N=W.size(),best=m;
 if(N>60000)return 3;
 vector<vector<int>> edge(N);
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(popcount(W[i]&W[j])>w-d/2){
  edge[i].push_back(j);edge[j].push_back(i);
 }
 Bag pool[3];for(auto&b:pool)b.reset(N);
 vector<int> cnt(N),in(N),ban(N),xorid(N);
 for(int i=0;i<N;i++)pool[0].ins(i);
 int size=0;
 auto mark=[&](int i,int a){
  if(a>0)pool[0].del(i);else pool[0].ins(i);
  in[i]=(a>0);size+=a;
  for(int j:edge[i]){
   int&c=cnt[j];if(c<3)pool[c].del(j);c+=a;xorid[j]^=i;if(c<3)pool[c].ins(j);
  }
 };
 for(int i=0;i<m;i++)mark(i,1);
 int last=0;
 for(int r=1;r<=steps;r++){
  if(true){
   while(!pool[0].v.empty())mark(pool[0].random(gen),1);
   if(size>best || (size==m && best==m && r%30==1)){
    if(size>best)cerr<<f<<" -> "<<size<<" @"<<r<<"\n";best=size;ofstream out(f+".win");out<<hex;
    for(int j=0;j<N;j++)if(in[j])out<<W[j]<<"\n";last=r;
   }
  }
  if(size<best-1||r-last>=10000){if(best>m)break;
   for(int j=0;j<N;j++)if(in[j])mark(j,-1);
   for(int j=0;j<m;j++)mark(j,1);
   last=r;continue;
  }
  if(!pool[1].v.empty()&&(size<best||pool[2].v.empty()||gen()%500)){
   int i=-1,j=-1;
   for(int k=0;k<12;k++){i=pool[1].random(gen);j=xorid[i];if(ban[i]<r)break;}
   mark(j,-1);ban[j]=r+20;mark(i,1);
  }else if(!pool[2].v.empty()){
   int i=pool[2].random(gen);
   for(int j:edge[i])if(in[j])mark(j,-1);
   mark(i,1);
  }else break;
 }
}
