/* isomorphism classes of triangle-free graphs with an ordered 2-labelling of vertices (S_a x S_b orbits), Burnside over explicit permutations by cycle type */
#include <stdio.h>
#include <stdlib.h>
static int tf[1<<21];static int m,id[8][8];
static long fact(int n){return n<2?1:n*fact(n-1);}
static int parts[64][8],np;static void gen(int n,int mx,int*c,int l){if(!n){for(int i=0;i<l;i++)parts[np][i]=c[i];parts[np][l]=0;np++;return;}for(int k=n<mx?n:mx;k;k--){c[l]=k;gen(n-k,k,c,l+1);}}
static double cls(int*p,int n){double z=1;int i=0;while(p[i]){int j=i;while(p[j]==p[i])j++;for(int k=i;k<j;k++)z*=p[i];z*=fact(j-i);i=j;}return fact(n)/z;}
int main(){for(m=4;m<=7;m++){int k=0;for(int i=0;i<m;i++)for(int j=0;j<i;j++)id[i][j]=id[j][i]=k++;int nt=0;for(int g=0;g<1<<k;g++){int ok=1;for(int a=0;a<m&&ok;a++)for(int b=0;b<a&&ok;b++)if(g>>id[a][b]&1)for(int c=0;c<b;c++)if((g>>id[a][c]&1)&&(g>>id[b][c]&1)){ok=0;break;}if(ok)tf[nt++]=g;}
 double tot=0;for(int a=0;a<=m;a++){int b=m-a,c[8];np=0;gen(a,a?a:1,c,0);int na=np;int PA[64][8];for(int i=0;i<na;i++)for(int j=0;j<8;j++)PA[i][j]=parts[i][j];np=0;gen(b,b?b:1,c,0);double s=0;
  for(int i=0;i<na;i++)for(int j=0;j<np;j++){int pi[8],o=0;for(int*q=PA[i];*q;q++){for(int t=0;t<*q;t++)pi[o+t]=o+(t+1)%*q;o+=*q;}for(int*q=parts[j];*q;q++){for(int t=0;t<*q;t++)pi[o+t]=o+(t+1)%*q;o+=*q;}
   int mp[21];for(int x=0;x<m;x++)for(int y=0;y<x;y++)mp[id[x][y]]=id[pi[x]][pi[y]];long fx=0;for(int t=0;t<nt;t++){int g=tf[t],ok=1;for(int e=0;e<k;e++)if((g>>e&1)!=(g>>mp[e]&1)){ok=0;break;}fx+=ok;}s+=fx*cls(PA[i],a)*cls(parts[j],b);}
  tot+=s/(fact(a)*fact(b));}printf("m=%d labelled triangle-free %d, ordered-cut-labelled orbits %.0f\n",m,nt,tot);}}
