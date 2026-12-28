#include <bits/stdc++.h>
using namespace std;
int n;
int adj[32][32],best=INT_MAX;mt19937 rng(134);
int score(){
 int s=0;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
 int r=adj[i][j]+adj[i][k]+adj[j][k];
 if(r==0 && !(j==1 || (j==3&&k==2) || (i==3&&j==2)))s++;
 if(r<2)continue;
 for(int l=0;l<k;l++){
 int t=r+adj[i][l]+adj[j][l]+adj[k][l];if(t<5)continue;
 for(int m=0;m<l;m++)if(t+adj[i][m]+adj[j][m]+adj[k][m]+adj[l][m]>=9)s++;
 }
 }
 return s;
}
int main(){n=11;for(int r=0;r<500;r++){
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)adj[i][j]=rng()%2;
 adj[1][0]=adj[3][2]=0;for(int u=2;u<=3;u++)adj[u][0]=adj[u][1]=1;
 int s=score();
 for(int k=0;k<15000;k++){
 int i=rng()%n,j=rng()%n;if(i<j)swap(i,j);if(i==j||i<4)continue;
 adj[i][j]^=1;int a=score();
 if(a<=s||rng()/4294967296.<exp((s-a)/(.65-.58*k/15000)))s=a;else adj[i][j]^=1;
 if(s<best){
 best=s;cerr<<best<<endl;
 if(s==0){for(int i=0;i<n;i++){for(int j=0;j<i;j++)cout<<adj[i][j];cout<<endl;}return 0;}}
 }
}}
