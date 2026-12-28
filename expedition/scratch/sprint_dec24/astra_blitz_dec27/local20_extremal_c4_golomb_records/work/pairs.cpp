#include "opt.h"
int main(){
 initopt();int ct=0;
 for(int l=0;l<12;l++)for(int r=0;r<12;r++){
 auto P=X[0][l],L=X[9][r];
 for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(!P[i][j]&&(P[i]&P[j]).none()){
  B bad=B((1<<i)|(1<<j))|P[i]|P[j]|L[i]|L[j];
  for(int x=0;x<9;x++)for(int y=0;y<x;y++)if(!bad[x]&&!bad[y]&&!L[x][y]&&(L[x]&L[y]).none()){
   if(ct<15)cout<<l<<" "<<r<<" "<<i<<" "<<j<<" "<<x<<" "<<y<<endl;
   ct++;
  }
 }
 }
 cout<<"count "<<ct<<endl;
}
