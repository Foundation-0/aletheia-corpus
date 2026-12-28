const int CAP=16384, W=CAP/64;
U forbid[10][B][W];
Row cand[10][CAP];
int len[10],ch[10],pos[10],R,order2[10];
long long cc[40],tc,tests,ncand[40];
int term,branch;
int used[60];
void all(int t,int *v,int s){
 int *r=cur.r;
 int w[B];
 if(--leftnodes<0)return;
 while(s>=k+1-t){
  int x=v[--s];
  for(int j=0;j<t;++j){
   int d=abs(x-r[j]);
   if(occ[d])goto bad;
   for(int a=0;a<j;++a)if(ds[t][a]==d)goto bad;
   ds[t][j]=d;
  }
  r[t]=x;
  if(t==k){
   int b=len[R]++;
   cand[R][b]=cur;
   int u=b/64;U bit=1ULL<<(b&63);
   for(int h=4;h<=t;++h)for(int j=0;j<h;++j)forbid[R][ds[h][j]][u]|=bit;
   if(len[R]==CAP){leftnodes=-2;return;}
  }else{
   int q=0;
   for(int j=0;j<t;++j)occ[ds[t][j]]=true;
   for(int j=0;j<s;++j){
    int y=v[j]; if(!occ[abs(x-y)])w[q++]=y;
   }
   if(q>=k-t)all(t+1,w,q);
   for(int j=0;j<t;++j)occ[ds[t][j]]=false;
   if(leftnodes<0)return;
  }
  bad:;
 }
}
struct Mask{
 U a[W];
};
Mask act[10][10];
bool matchrows(int t){
 int i=order2[t]; ++cc[t];
 if(--branch<0)return false;
 for(int h=0;h<(len[i]+63)/64;++h){
  U a=act[t][i].a[h];
  while(a){
   int x=h*64+__builtin_ctzll(a);a&=a-1;
   ch[i]=x;
   if(t==term-1)return true;
   int *r=cand[i][x].r;
   int ds2[55],q=0;
   for(int p=4;p<=k;++p)for(int j=0;j<p;++j)ds2[q++]=abs(r[p]-r[j]);
   int b=-1,mn=INT_MAX;
   for(int j=t+1;j<term;++j){
    int y=order2[j],nw=(len[y]+63)/64;
    U *out=act[t+1][y].a;
    memcpy(out,act[t][y].a,nw*sizeof(U));
    for(int p=0;p<q;++p){
     U *f0=forbid[y][ds2[p]];
     for(int z=0;z<nw;++z)out[z]&=~f0[z];
    }
    int count=0;
    for(int z=0;z<nw;++z)count+=__builtin_popcountll(out[z]);
    if(count<mn)mn=count,b=j;
    if(!mn)break;
   }
   if(!mn)continue;
   swap(order2[t+1],order2[b]);
   if(matchrows(t+1))return true;
   swap(order2[t+1],order2[b]);
   if(branch<0)return false;
  }
 }
 return false;
}
bool finish(int *o){
 ++tc;
 for(R=0;R<term;++R){
  cur=rows[o[R]];
  int v[B];int s=0;int *r=cur.r,l=r[3];
  for(int h=r[1];h<l;h+=64){
   U a=word(B+h)&word(B-r[1]+h)&word(B-r[2]+h)&word(B-r[3]+h);
   if(h+64>l)a&=(1ULL<<(l-h))-1;
   while(a){int x=h+__builtin_ctzll(a);a&=a-1;v[s++]=x;}
  }
  if(s<k-3)return false;
  int clear=(len[R]+63)/64;
  if(clear)for(int d=0;d<=m;++d)memset(forbid[R][d],0,sizeof(U)*clear);
  len[R]=0;leftnodes=500000;
  all(4,v,s);
  ncand[R]+=len[R];
  if(len[R]==0)return false;
  order2[R]=R;
  memset(act[0][R].a,255,sizeof(U)*((len[R]+63)/64));
  if(len[R]%64)act[0][R].a[len[R]/64]=(1ULL<<(len[R]%64))-1;
 }
 ++tests;
 sort(order2,order2+term,[](int a,int b){return len[a]<len[b];});
 branch=10000;
 if(!matchrows(0))return false;
 for(int i=0;i<term;++i)rows[o[i]]=cand[i][ch[i]];
 return true;
}
