// Search deletions of qubits in opposite CSS sectors, guided by a census
// of parent minimum words. No transferred distance assumption in the test.
#include "css.hpp"

using Set = vector<int>;
bool contains(const Set& s, int x) { return find(s.begin(),s.end(),x)!=s.end(); }

Matrix omit(const Matrix& mat,const Set& cut) {
    Matrix keep;
    for (auto& row:mat)
        if (none_of(row.begin(),row.end(),[&](int j){return contains(cut,j);}))
            keep.push_back(row);
    return keep;
}

Code shorten(const Code& c,const Set& x,const Set& z) {
    vector<int> index(c.n,-1);
    int n=0;
    for (int j=0;j<c.n;j++) if (!contains(x,j) && !contains(z,j)) index[j]=n++;
    if (n+int(x.size()+z.size())!=c.n) throw runtime_error("invalid sets");
    Code out(n,1);
    out.h[0]=omit(c.h[0],x);
    out.h[1]=omit(c.h[1],z);
    for (auto& m:out.h) for (auto& row:m) {
        Set newrow;
        for (int q:row) if (index[q]>=0) newrow.push_back(index[q]);
        row.swap(newrow);
    }
    return out;
}

int main(){
 string s;int w,d;
 while(cin>>s){
  Code c=readCode(cin,w);
  cin>>d;cout<<s<<" k "<<dimension(c)<<endl;
  for(int t:{0,1}){
    auto& a=c.h[t];
    int r=Span(a).rank;
    vector<Set> pairs;
    for(int i=0;i<c.n;i++)for(int j=i+1;j<c.n;j++)if(Span(omit(a,{i,j})).rank==r-2)pairs.push_back({i,j});
    cout<<"rank-neutral pairs "<<pairs.size()<<endl;
    if(pairs.empty())continue;
    Sector sec(c,1-t);
    vector<Word> census;sec.collect=&census;
    sec.through(d);
    int how[320][320]{};
    for(auto& v:census){
     for(int i=0;i<c.n;i++)if(v.has(i))for(int j=i+1;j<c.n;j++)if(v.has(j))how[i][j]++;
    }
    int ok=0;
    for(auto& p:pairs)if(!how[p[0]][p[1]]){
     if(++ok<=10)cout<<" "<<p[0]<<","<<p[1];
    }
    cout<<" allowed "<<ok<<" cnt "<<census.size()<<endl;
  }
 }
}
