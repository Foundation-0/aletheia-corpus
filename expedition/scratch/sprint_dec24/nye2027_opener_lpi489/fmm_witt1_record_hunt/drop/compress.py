from pathlib import Path
s=Path('tight.cpp').read_text()
s=s.replace('int main(int argc',r'''
using Move=array<int,3>;
vector<Move> ops;
void compress(int x,int y,int z,int w,Path& p,Path& log){
 for(int k:{0,2}){
    array<int,2> id[3];
    int first=t==0?0:t==1?1:0,second=t==0?1:2;
    id[first]={x,y};id[second]={z,w};id[3-first-second]={k,k+1};
    vector<T> a;
    for(int i:id[0])for(int j:id[1])for(int l:id[2])a.push_back({1u<<(5*i+j),1u<<(5*j+l),1u<<(5*i+l)});
    for(auto [i,j,r]:ops){
       auto c=a[i],d=a[j];
       if(r<0){
          int b=0;while(c[b]==d[b])b++;c[b]^=d[b];
          p.push_back({{a[i],a[j]},{c}});
       }else{
          int b=(r+1)%3,e=(r+2)%3;
          c[b]^=d[b];d[e]^=a[i][e];
          p.push_back({{a[i],a[j]},{c,d}});a[i]=c;a[j]=d;
       }
       log.push_back(p.back());
    }
 }
}
int main(int argc''')
s=s.replace('assert(argc==5);', 'assert(argc==5);ifstream f0("small.moves");int m;f0>>m;assert(m==8);ops.resize(m);for(auto& z:ops)for(auto& a:z)f0>>a;assert(f0);')
s=s.replace('int w=1+rep%9;', 'Path log;int compressed=0,reducedPeak=125;unsigned reserved=0;int w=1+rep%9;')
s=s.replace('g.extract(b);\n         if(g.peak>peak)break;',r'''g.peak=g.s.size();g.extract(b);
         reducedPeak=max(reducedPeak,g.peak-compressed);
         if(reducedPeak>peak)break;
         for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=b/5&&j!=b%5){
           unsigned u=(1u<<b)|(1u<<(5*i+j))|(1u<<(5*i+b%5))|(1u<<(5*(b/5)+j));
           if(((reserved|avail)&u)==0){
             reserved|=u;
             compressed+=2;
             compress(i,b/5,j,b%5,g.p,log);
           }
         }''')
s=s.replace('if(g.peak>peak)continue;', '''g.peak=reducedPeak;
      if(g.peak>peak)continue;
      for(auto k=log.rbegin();k!=log.rend();k++)g.record(k->second,k->first);''')
Path('compressed.cpp').write_text(s)
