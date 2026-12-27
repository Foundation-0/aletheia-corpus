p='deliverable/layers.cpp'
s=open(p).read().replace('scaled by h*(h-1)','scaled by h-1').replace('ht*q*(x-u),ht*q*(y-v)','q*(x-u),q*(y-v)').replace('ht*(u-x),ht*(v-y)','u-x,v-y').replace('q*(u-x),q*(v-y)','q*((u-x)/ht),q*((v-y)/ht)').replace('int t=ht==2?2:1;', 'int t=ht;')
l=s.index('int main(')
s=s[:l]+'''// For unequal spacing the full real middle is forced into a finite box.
void unequal(const map<vector<int>,vector<Cap>>& groups){
    int q=ht-1;
    L width_ok=0;
    vector<const Cap*> smallcaps;
    for(const auto &[w,g]:groups)if(w[0]*q<W && w[1]*q<H)
        for(const Cap &a:g)smallcaps.push_back(&a);
    int size=W==H?8:4;
    for(const auto &[w,g]:groups){
        if(!w[0]||!w[1])continue; // would be planar
        vector<const Cap*> feasible;
        for(auto a:smallcaps){
            bool ok=true;
            for(size_t i=0;i<w.size();i++){
                auto [l,r]=a->ext[i];
                if(w[i]<q*(r-l) || (w[i]-(r-l))%(q-1)){ok=false;break;}
            }
            if(ok)feasible.push_back(a);
        }
        width_ok+=feasible.size()*g.size();
        for(const Cap &c:g){
            if(c.mask!=*min_element(c.images.begin(),c.images.begin()+size))continue;
            for(const Cap *ptr:feasible){
                const Cap &a=*ptr;
                bool canonical=true;
                // Reflect about C's bounding box. Independent renormalization
                // of the two caps induces a shear of the unknown real middle.
                for(int i=0;i<size;i++)
                    if(c.images[i]==c.mask && a.images[i]<a.mask)canonical=false;
                if(!canonical)continue;
                passed++;
                if(popcount(a.mask)+popcount(c.mask)>=cut){cost++;continue;}
                int x1=(q*q*a.x-c.x)/(q-1),x2=q*(c.x-a.x)/(q-1);
                int y1=(q*q*a.y-c.y)/(q-1),y2=q*(c.y-a.y)/(q-1);
                if(x1==x2 && y1==y2 && (popcount(a.mask)+popcount(c.mask))%2==0){
                    singleton++;continue;
                }
                if((x1==x2 && popcount(a.projx^c.projx)%2==0) ||
                   (y1==y2 && popcount(a.projy^c.projy)%2==0)){lineparity++;continue;}
                solve(a,c,x1,x2,y1,y2,diffstats);
            }
        }
    }
    cout<<"width_ok="<<width_ok<<" canonical="<<passed<<" over_budget="<<cost
        <<" singleton_parity="<<singleton<<" lineparity="<<lineparity<<"\\n";
    diffstats.report();
}
'''+s[l:]
s=s.replace('if(ht!=2)return 2;', 'if(ht!=2){unequal(groups);return 0;}')
open(p,'w').write(s)
