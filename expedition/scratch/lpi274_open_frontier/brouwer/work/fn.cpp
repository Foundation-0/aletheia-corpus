// anneal limit functional: B graph on b vertices, masks N(u) subset of h hubs(clique, infinite pendants). gap=e(B)+h*j+j(j+1)/2-S_j(L(B)+D)
#include <bits/stdc++.h>
#include <thread>
using namespace std;const int X=20;
struct S{int b,h;unsigned char a[X][X];unsigned N[X];};
double val(const S&s,int j){int n=s.b;double M[X][X];double m=0;for(int i=0;i<n;i++){double d=0;for(int k=0;k<n;k++){M[i][k]=-(double)s.a[i][k];d+=s.a[i][k];}m+=d/2;M[i][i]=d+__builtin_popcount(s.N[i]);}
 for(int sw=0;sw<30;sw++){double off=0;for(int p=0;p<n;p++)for(int q=p+1;q<n;q++)off+=M[p][q]*M[p][q];if(off<1e-16)break;
 for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){double x=M[p][q];if(fabs(x)<1e-12)continue;double th=(M[q][q]-M[p][p])/(2*x),t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),z=t*c;
 for(int i=0;i<n;i++){double u=M[i][p],v=M[i][q];M[i][p]=c*u-z*v;M[i][q]=z*u+c*v;}for(int i=0;i<n;i++){double u=M[p][i],v=M[q][i];M[p][i]=c*u-z*v;M[q][i]=z*u+c*v;}}}
 double w[X];for(int i=0;i<n;i++)w[i]=M[i][i];sort(w,w+n,greater<double>());double T=0;for(int i=0;i<j;i++)T+=w[i];return m+s.h*j+j*(j+1)/2.0-T;}
bool split(const S&s){int n=s.b+s.h*3,d[80];for(int i=0;i<s.b;i++){d[i]=__builtin_popcount(s.N[i]);for(int k=0;k<s.b;k++)d[i]+=s.a[i][k];}
 for(int a=0;a<s.h;a++){int c=s.h-1+2;for(int i=0;i<s.b;i++)c+=s.N[i]>>a&1;d[s.b+a]=c;d[s.b+s.h+2*a]=1;d[s.b+s.h+2*a+1]=1;}
 sort(d,d+n,greater<int>());int w=0;for(int i=0;i<n;i++)w+=d[i]>=i;int A=0,B=0;for(int i=0;i<n;i++)(i<w?A:B)+=d[i];return A==w*(w-1)+B;}
int main(int c,char**v){double T=atof(v[1]);struct J{int h,j,b;};vector<J>js;for(int h=0;h<=4;h++)for(int j=1;j<=5;j++)for(int b:{6,9,12,16})if(b>j)js.push_back({h,j,b});
 atomic<int>nx(0);mutex mu;map<array<int,3>,string>out;vector<thread>th;
 for(int t=0;t<16;t++)th.emplace_back([&]{int id;while((id=nx++)<(int)js.size()){auto J=js[id];mt19937_64 r(id*7919+13);auto U=[&]{return (r()>>11)*0x1p-53;};auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  double bg=1e9;S best;while(el()<T){S A;memset(&A,0,sizeof A);A.b=J.b;A.h=J.h;double p=U()*.7,q=U();for(int i=0;i<J.b;i++){for(int k=0;k<i;k++)A.a[i][k]=A.a[k][i]=U()<p;for(int a=0;a<J.h;a++)if(U()<q)A.N[i]|=1u<<a;}
   if(split(A))continue;double g=val(A,J.j),tt=1;for(int st=0;st<8000&&el()<T;st++){tt=max(tt*.999,1e-3);S B=A;int f=1+int(3*U()*U());while(f--){int i=U()*J.b,k=U()*(J.b+(J.h?max(2,J.b/3):0));if(k>=J.b)B.N[i]^=1u<<int(U()*J.h);else if(i!=k)B.a[i][k]=B.a[k][i]=!B.a[i][k];}
    if(split(B))continue;double x=val(B,J.j);if(x<=g||U()<exp((g-x)/tt))A=B,g=x;if(g<bg-1e-9)bg=g,best=A;}}
  ostringstream o;o<<"h="<<J.h<<" j="<<J.j<<" b="<<J.b<<" k="<<J.h+J.j<<" min="<<setprecision(10)<<bg<<" N:";for(int i=0;i<J.b;i++)o<<" "<<best.N[i];o<<" E:";for(int i=0;i<J.b;i++)for(int k=0;k<i;k++)if(best.a[i][k])o<<" "<<k<<"-"<<i;lock_guard<mutex>l(mu);out[{J.h,J.j,J.b}]=o.str();}});
 for(auto&x:th)x.join();for(auto&p:out)puts(p.second.c_str());}
