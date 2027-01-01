from pathlib import Path
s=Path('lift.cpp').read_text().split('int main(')[0]
s=s.replace(' if(cert)memset(dep,0,N*sizeof(dep[0]));',' static vector<short> src[MAXN];')
s=s.replace('  if(cert)mark(dep[u],u);','  if(cw<0)src[u].clear();')
a=s.index('     if(cert){');b=s.index('     goto nxt;',a)
s=s[:a]+'''     if(cw<0){
      cw=u;memset(dep[cw],0,sizeof dep[cw]);mark(dep[cw],u);
      for(int h=u;h>=0;h--)if(bit(dep[cw],h))for(int l:src[h])dep[cw][l/64]^=1ULL<<(l%64);
      wt=0;for(int l=0;l<=u/64;l++)wt+=__builtin_popcountll(dep[cw][l]);
     }
'''+s[b:]
s=s.replace('    if(cert)for(int l=0;l<=r/64;l++)dep[u][l]^=dep[r][l];','    if(cw<0)src[u].push_back(r);')
s=s.replace('void dump(const char *file, int q,int err){\n string path=string(file)+".json";ofstream out(path);', 'void dump(ostream&out,int q,int err){')
s+='''
void verify(){
 assert(cw>=0);
 int odd=0;
 W z[WW]={};
 for(int u=0;u<N;u++)if(bit(dep[cw],u)){
  odd^=(F[u]/2)&1;
  int v[3]={u/M[0],(u/M[1])%D[1],u%D[2]};
  for(int h=0;h<R;h++)for(int t=0;t<3;t++){
   int b=(t+1)%3,c=(t+2)%3;
   if((masks[h][b]>>v[b]&1)&&(masks[h][c]>>v[c]&1)){
    int j=var(h,t,v[t]);z[j/64]^=1ULL<<(j%64);
   }
  }
 }
 assert(odd==1);
 for(W x:z)assert(!x);
}
'''
t=Path('probe.cpp').read_text().replace('#include "lift.cpp"',s)
t=t.replace(' State s={},start={};',' ofstream out(prefix+".jsonl");\n State s={},start={};')
t=t.replace('   if(Witt::solve(2,false)){','   if(Witt::solve(2,true)){')
t=t.replace('    if(lifts>=3)break;\n   }','    if(lifts>=3)break;\n   }else{Witt::verify();Witt::dump(out,2,Witt::contract());}')
Path('probe_certs.cpp').write_text(t)
