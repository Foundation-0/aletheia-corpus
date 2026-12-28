from pathlib import Path
s=Path('work/old/src/css.hpp').read_text().replace('320','400').replace('128','200').replace('a[5]','a[7]').replace('i<5','i<7').replace('__builtin_popcountll(a[4]);','__builtin_popcountll(a[4]) + __builtin_popcountll(a[5]) + __builtin_popcountll(a[6]);')
s=s[:s.index('using Syn')] + '''struct Syn {
    U v[4];
    Syn(U a=0):v{a,0,0,0} {}
    Syn operator<<(int i) const { Syn s; s.v[i/64]=v[0]<<(i%64);return s; }
    explicit operator bool() const {return v[0]|v[1]|v[2]|v[3];}
    void operator|=(Syn a){for(int j=0;j<4;j++) v[j]|=a.v[j];}
    void operator^=(Syn a){for(int j=0;j<4;j++) v[j]^=a.v[j];}
    void operator&=(Syn a){for(int j=0;j<4;j++) v[j]&=a.v[j];}
    Syn operator~() const {Syn q;for(int j=0;j<4;j++)q.v[j]=~v[j];return q;}
    Syn operator^(Syn a) const {a^=*this;return a;}
    Syn operator&(Syn a) const {a&=*this;return a;}
};
inline int first(const Syn& s) {
    for(int j=0;j<4;j++) if(s.v[j])return 64*j+__builtin_ctzll(s.v[j]);
    throw runtime_error("empty syndrome");
}
inline int wt(const Syn& s) {
    int count=0;
    for(U word:s.v)count+=__builtin_popcountll(word);
    return count;
}
''' + s[s.index('struct Word'):]
Path('deliverable/src/css.hpp').write_text(s)
