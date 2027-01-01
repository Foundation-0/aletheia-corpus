#include <bits/stdc++.h>
using namespace std;
using triple=array<array<uint8_t,7>,3>;
int main(){
 vector<triple> X;
 string name;while(cin>>name){
  ifstream in(name,ios::binary); assert(in);
  uint16_t row[21];while(in.read((char*)row,42)){triple x{};
   for(int i=0;i<21;i++){assert(row[i]<256);x[i/7][i%7]=row[i];}
   sort(x.begin(),x.end());X.push_back(x);
  }
  assert(!in.gcount());
 }
 cerr<<X.size()<<" in"<<endl;sort(X.begin(),X.end());
 X.erase(unique(X.begin(),X.end()),X.end());cerr<<X.size()<<" distinct"<<endl;
 vector<ofstream> f(256);
 for(int i=0;i<256;i++) f[i].open("chunk."+to_string(1000+i),ios::binary);
 for(size_t i=0;i<X.size();i++){
   uint16_t row[21]; for(int j=0;j<21;j++) row[j]=X[i][j/7][j%7];
   f[i%256].write((char*)row,42);
 }
}
