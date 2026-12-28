s=open('core.cpp').read()
p=s.index('int main(')
s=s[:p]+'''
int val(int i){
 int *r=rows[i].r,l=r[3],s=0;
 for(int h=0;h<l;h+=64){
  U a=word(B+h)&word(B-r[1]+h)&word(B-r[2]+h)&word(B-r[3]+h);
  if(h+64>l)a&=(1ULL<<(l-h))-1;
  s+=__builtin_popcountll(a);
 }
 return s;
}
int tries2, o[40],scores[B];
long long cnt;
int rate(int c){
 int v=0;
 for(int j=c;j<n;++j){
   int f=val(o[j]);
   v+=scores[f];
 }
 return v;
}
int nearest(int c){
 int b=c,w=99999;
 for(int j=c;j<n;++j){
  int z=val(o[j])+rr(3);
  if(z<w)b=j,w=z;
 }
 return b;
}
bool fillone(int i,int c,int nodes,int samples){
 if(samples==1)return gen(i,c,nodes);
 Row win;int best=INT_MIN;
 for(int j=0;j<samples;++j){
  if(!gen(i,c,nodes))break;
  update(cur);
  int sc=rate(c+1);
  update(cur);
  if(sc>best)win=cur,best=sc;
 }
 if(best==INT_MIN)return false;
 cur=win;
 return true;
}
''' +s[p:]
s=s.replace('int c=0,o[40];','int c=0;tries2=atoi(av[9]);for(int i=0;i<B;++i)scores[i]=round(1e5*log(max(.1,i-k+4.)) );')
s=s.replace('int p=c+rr(n-c);','int p=nearest(c);')
s=s.replace('if(gen(i,c,nodes))','if(fillone(i,c,nodes,c>=n-2?1:tries2))')
s=s.replace('int a=rr(c);swap(o[a],o[--c]); update(rows[o[c]]);','''int a=rr(c);if(rr(2))a=c-1;
    swap(o[a],o[--c]); update(rows[o[c]]);
    if(c&&rr(3)==0){
     a=rr(c);swap(o[a],o[--c]); update(rows[o[c]]);
    }''')
open('new.cpp','w').write(s)
