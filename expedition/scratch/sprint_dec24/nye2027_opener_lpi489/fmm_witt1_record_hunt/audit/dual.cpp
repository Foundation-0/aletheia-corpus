#include <bits/stdc++.h>
#include <cassert>
#include <json-c/json.h>
using namespace std;
using T=array<int,3>;using S=vector<T>;using J=json_object*;
J at(J x,int i){return json_object_array_get_idx(x,i);}
int num(J x,int i){return json_object_get_int(at(x,i));}
int len(J x){return json_object_array_length(x);}
#define EACH(i,x) for(int rem##i=(x),i;rem##i&&((i=__builtin_ctz(rem##i)),true);rem##i&=rem##i-1)
using B=bitset<4096>;
B dual;
B carry(const S&s){
 int b[4096]={}; B out;
 for(auto [x,y,z]:s){EACH(i,x)EACH(j,y)EACH(k,z)b[256*i+16*j+k]++;}
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++)b[256*(4*i+j)+16*(4*j+k)+4*i+k]--;
 for(int i=0;i<4096;i++){assert(b[i]%2==0);out[i]=b[i]/2%2;}return out;
}
int st[]={256,16,1};
void tangent(T t){
 for(int k=0;k<3;k++){
  int a=(k+1)%3,b=(k+2)%3;
  for(int i=0;i<16;i++){
   bool bit=0;EACH(j,t[a])EACH(l,t[b])bit^=dual[i*st[k]+j*st[a]+l*st[b]];
   assert(!bit);
  }
 }
}
void checkSlice(int k,int x){
 for(int i=0;i<16;i++)for(int j=0;j<16;j++){
  bool b=0;EACH(h,x)b^=dual[h*st[k]+i*st[(k+1)%3]+j*st[(k+2)%3]];assert(!b);
 }
}
int mix(int x){
 int tab[]={215,142,184,79,176,236,121,35};
 EACH(i,x&255)x^=tab[i]<<8;
 return x;
}
int main(){
 S s(47);ifstream seed("four/seed47.txt");for(auto&t:s)for(int&x:t)seed>>x;sort(s.begin(),s.end());auto rhs=carry(s);
 map<int,vector<pair<S,B>>> groups;int id;ifstream g("four/graph_terms.txt");
 while(g>>id){S t(48);for(auto&z:t)for(int&x:z)g>>x;groups[id].push_back({t,carry(t)});}
 for(string f:{"independent","early","triples","nested","groups"}){
  ifstream in("four/"+f+".jsonl");string line;int n=0;
  while(getline(in,line)){
   J a=json_tokener_parse(line.c_str());if(!a){assert(in.eof());break;}
   string label=json_object_get_string(at(a,0));if(label=="packed"){json_object_put(a);continue;}
   J c=at(a,len(a)-1);dual.reset();
   if(f=="early"){for(int h=0;h<len(c);h++)dual.set(num(c,h));}
   else{
    string z=json_object_get_string(c);assert(z.size()==1024);
    for(int h=0;h<1024;h++){int v=isdigit(z[h])?z[h]-48:z[h]-87;for(int b=0;b<4;b++)dual[4*h+b]=(v>>b)&1;}
   }
   int i=num(a,0),j=num(a,1);
   if(f=="groups"){
    set<T> seen;
    for(int h=j;h<num(a,2);h++){
     auto&[t,b]=groups.at(i).at(h);assert((b&dual).count()%2);
     seen.insert(t.begin(),t.end());
    }
    for(T t:seen)tangent(t);
    for(int k=0;k<3;k++)if(k!=num(a,4))checkSlice(k,num(at(a,3),k));
   }else{
    assert((rhs&dual).count()%2);for(T t:s)tangent(t);
    if(f=="independent")for(int k=0;k<3;k++){
      if(k!=num(a,2))checkSlice(k,s[i][k]);
      if(k!=num(a,3))checkSlice(k,s[j][k]);
    }
    if(f=="nested"&&label!="refine"){
     for(int k=0;k<3;k++)if(k!=j&&(num(a,2)<0||k==num(a,2)))checkSlice(k,s[i][k]);
     EACH(h,num(a,3))checkSlice(j,mix(1<<h));checkSlice(j,mix(num(a,4)));
    }
    if(label=="refine"){
     assert(num(a,2)==-1&&num(a,5)==0);
     T t=s[num(a,1)];t[num(a,3)]=num(a,6);tangent(t);
     EACH(h,num(a,7)){t[num(a,4)]=1<<h;tangent(t);}
     if(num(a,8)){t[num(a,4)]=num(a,8);tangent(t);}
    }
   }
   json_object_put(a);n++;
  }
  cout<<f<<" dual checks "<<n<<endl;
 }
}
