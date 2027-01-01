/* All addresses are within this module's one 64 KiB page.
   Call with 42 to classify. Smaller values show intermediate votes.
   Input is planar RGB at 4096. All 100 scores are left at 960. */
typedef unsigned char Byte;
typedef unsigned long long __attribute__((aligned(1),may_alias)) Word;
#define pc(W) ((int)__builtin_popcountll(W))

int predict(int rounds) {
    Byte *input=(Byte*)4096, *grid=(Byte*)8192;
    short *scores=(short*)960;
    Byte **place=(Byte**)1280;
    unsigned short *anchor=(unsigned short*)32;
    Byte *model=(Byte*)(anchor+8);

    // View 0..255 as a row of 0..8 dots. Mirror each row at its edge.
    for (int k=0;k<3072;++k) {
        int j=k+(k&~31);
        grid[j]=grid[j^63]=(1<<((input[k]+16)>>5))-1;
    }
    __builtin_memset(grid+8192,  15,2048);
    __builtin_memset(grid+10240,255,2048);

    // 8 windows, each with uniform regions, colour planes and short strokes.
    for (unsigned k=0;k<256;++k) {
        unsigned r=k%32, t=r-7;
        // Plane numbers, packed low nibble first: 3,4,5,0,1,2,1.
        int offset=r<7 ? 2048*((0x1210543>>(4*r))&15)
                       : 1918+t/5*64+t%5;
        place[k]=grid+anchor[k/32]+offset;
    }
    signed char *votes=(signed char*)1200;
    if ((unsigned)rounds>42)rounds=42;
    for (int i=0;i<rounds;++i) {
        Byte *r=model+100+19*i;
        Byte *a=place[r[0]], *b=place[r[1]];
        Byte *c=place[r[2]], *d=place[r[3]];
        int diff=0, norm=64;
        // Read 16 of every 32 bytes, a word at a time.
        for (int k=0;k<1024;k=(k+24)&~16) {
            Word p=*(Word*)(a+k)^*(Word*)(b+k);
            Word q=*(Word*)(c+k)^*(Word*)(d+k);
            diff+=pc(p)-pc(q);
            norm+=pc(p^q);
        }

        // diff+norm is nonnegative by construction. Shifting the origin
        // gives the same flooring and clamp as Python, including for diff<0.
        int value=32*(norm+diff)/norm;
        int units=(4*(value-r[4])+12*r[5])/r[5];
        votes[i]=(units<0?0:units>24?24:units)-12;
    }
    int best=0;
    for (int j=0;j<100;++j) {
        Byte *mask=model+118-j/8;
        int sum=model[j];
        for (int i=0;i<rounds;++i) {
            sum+=votes[i]*((mask[19*i]>>(j%8))&1);
        }
        scores[j]=sum;
        if (sum>scores[best])best=j;
    }
    return best;
}
