p='deliverable/tests/weights.cpp'
s=open('w1.cpp').read()
i=s.index('    // For length')
j=s.index('        int start',i)
s=s[:i]+'''    // With four rows fixed, cache the allowed masks for each new coset.
    // A compatible selection for four independent cosets must satisfy
    // all eleven remaining XOR constraints as well.
    bool join=(depth==4 && dimension==8);
    static Word cache[16][1024];
    vector<int> list[16];
    for(int h=1;h<=(join?15:1);++h) {
'''+s[j:]
s=s.replace('int start=size<<h;', 'int start=size*h;').replace('if(h) sort','if(h>1) sort').replace('            while(bits)', '''            if(join) {
                cache[h][j]=bits;
                if(h&(h-1)) continue;
            }
            while(bits)''').replace('if(!h &&','if(h==1 &&').replace('if(join && list[h].empty())','if(join && !(h&(h-1)) && list[h].empty())')
s=s[:s.index('    auto fits')]+'''    auto fits=[](int c,int x) {
        return (cache[c][x>>6]>>(x&63))&1;
    };
    for(int x:list[1]) {
        ++counts[5];
        vector<int> ys;
        for(int y:list[4]) if(fits(5,x^y)) ys.push_back(y);
        if(ys.empty()) continue;
        for(int u:list[2]) if(fits(3,x^u)) {
            for(int y:ys) if(fits(6,u^y)&&fits(7,x^u^y))
                for(int z:list[8])
                    if(fits(9,x^z)&&fits(10,u^z)&&fits(11,x^u^z)&&
                       fits(12,y^z)&&fits(13,x^y^z)&&fits(14,u^y^z)&&
                       fits(15,x^u^y^z)) ++counts[8];
        }
    }
}
'''+s[s.index('int main()'):]
s=s.replace('for(int i=0;i<=dimension;++i) cout<<counts[i]', 'for(int i=0;i<=dimension;++i) if(dimension==7 || i<=5 || i==8) cout<<counts[i]')
open(p,'w').write(s)
