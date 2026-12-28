const int nSamples=256;
struct Option{
 Row r;
 unsigned short d[40];double wt;
} opt[30][nSamples];
int lim[30],numD,o[40];
double load1[B],price[B];
bool select1(int c,int nodes){
 int num=n-c;
 for(int v=c;v<n;++v){
  int i=o[v];
  int j=0;
  for(;j<nSamples;++j){
   if(!gen(i,c,nodes))break;
   Option &a=opt[i][j];
   a.r=cur;
   int q=0;
   for(int h=4;h<=k;++h)for(int t=0;t<h;++t)a.d[q++]=abs(cur.r[h]-cur.r[t]);
  }
  if(!j)return false;
  lim[i]=j;
 }
 double goal=double(num*numD)/(m-6*n-numD*c);
 for(int d=1;d<=m;++d)price[d]=0;
 int best=-1,jbest=-1; double high=-1;
 for(int round=0;round<9;++round){
  memset(load1,0,sizeof load1);
  for(int v=c;v<n;++v){
   int i=o[v];
   double tot=0;
   for(int j=0;j<lim[i];++j){
    Option &a=opt[i][j]; double x=0;
    for(int h=0;h<numD;++h)x-=price[a.d[h]];
    tot+=(a.wt=exp(x));
   }
   double norm=1/tot;
   for(int j=0;j<lim[i];++j){
    Option &a=opt[i][j]; double u=a.wt*norm;
    for(int h=0;h<numD;++h)load1[a.d[h]]+=u;
    if(round==8){
     double val=u*(.4+rr(600)*.001);
     if(val>high)best=v,jbest=j,high=val;
    }
   }
  }
  double eta=0.54*min(1.,10./numD);
  for(int d=1;d<=m;++d)if(!occ[d])price[d]+=eta*(min(load1[d],2.0)-goal-0.19*price[d]);
 }
 swap(o[c],o[best]);cur=opt[o[c]][jbest].r;
 return true;
}
