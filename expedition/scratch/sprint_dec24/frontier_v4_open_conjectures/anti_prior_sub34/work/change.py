p='deliverable/layers.cpp'
s=open(p).read().replace('int x,y;','int x,y;\n    unsigned projx=0,projy=0;').replace('x=max(x,i);y=max(y,j);','x=max(x,i);y=max(y,j);projx|=1u<<i;projy|=1u<<j;')
s=s.replace('L reflect,flat,cost,passed,raw;', 'L reflect,flat,cost,passed,raw,singleton,lineparity;')
s=s.replace('if(a.line()){flat++;return;}','if((a.x==0 || a.y==0 || popcount(a.mask)<=min(a.x,a.y)+1) && a.line()){flat++;return;}')
s=s.replace('    solve(a,c,2*dx', '''    if(dx==a.x && dy==a.y){singleton++;return;}
    if((dx==a.x && popcount(a.projx^c.projx)%2==0) ||
       (dy==a.y && popcount(a.projy^c.projy)%2==0)){lineparity++;return;}
    solve(a,c,2*dx''')
s=s.replace('<<" collinear="<<flat','<<" collinear="<<flat<<" singleton="<<singleton<<" lineparity="<<lineparity')
s=s.replace('if(free>20)', 'if(free>60)')
l=s.index('            for(L j=0;')
r=s.index('\n        }\n        for(int i=0;i<m;i++)pivot',l)
s=s[:l]+'''            Row locked[N];
            Row mask;
            for(int k=free-1;k>=0;k--){
                // Place a vector adding few new columns in the suffix.
                int best=0;
                for(int j=1;j<=k;j++)
                    if((basis[j]|mask).count()<(basis[best]|mask).count())best=j;
                swap(basis[k],basis[best]);
                locked[k]=~mask;
                mask|=basis[k];
            }
            auto rec=[&](auto &self,int i,const Row &v)->void{
                if(i==free){
                    ++stats.small;
                    V mid;
                    for(size_t k=v._Find_first();k<v.size();k=v._Find_next(k))mid.push_back(sites[k]);
                    accept(a,mid,c,stats);
                    return;
                }
                if(lhs+int((v&locked[i]).count())<=cut)self(self,i+1,v);
                Row alt=v^basis[i];
                if(lhs+int((alt&locked[i]).count())<=cut)self(self,i+1,alt);
            };
            if(lhs+int((b&~mask).count())<=cut)rec(rec,0,b);'''+s[r:]
open(p,'w').write(s)
