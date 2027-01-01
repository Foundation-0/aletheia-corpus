#include <cassert>
#include <bits/stdc++.h>
using namespace std;
using Term=array<unsigned,3>;
using Key=array<unsigned,97>;
struct Hash {
 size_t operator()(const Key &x)const {
    size_t h=0;
    for(unsigned a:x)h=h*1000003+a;
    return h;
 }
};
int main(int argc,char**argv){
 map<Term,unsigned> ids;
 unordered_set<Key,Hash> seen;
 seen.reserve(3000010);
 long visits[98]={},unique_count[98]={};
 for(int a=1;a<argc;a++){
  FILE *f=fopen(argv[a],"rb");assert(f);
  Key k={};int r;int num=0;
  while((r=getc(f))!=EOF){
   int i;while((i=getc(f))!=255){
    assert(i>=0&&i<r);
    Term t;assert(fread(&t,sizeof t,1,f)==1);
    k[i]=ids.emplace(t,ids.size()+1).first->second;
   }
   Key z=k;fill(z.begin()+r,z.end(),0);sort(z.begin(),z.begin()+r);
   visits[r]++;num++;unique_count[r]+=seen.insert(z).second;
  }
  fclose(f);cout<<argv[a]<<" "<<num<<" cumulative distinct "<<seen.size()<<endl;
 }
 for(int r=0;r<98;r++)if(visits[r])cout<<r<<" "<<visits[r]<<" "<<unique_count[r]<<endl;
}
