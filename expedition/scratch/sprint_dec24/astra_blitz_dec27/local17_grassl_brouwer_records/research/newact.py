s=open("fixed.cpp").read()
s=s[:s.index("U trans")] + """
int mode; int perm[56][64];
int gf(int a,int b){int z=0;while(b){if(b&1)z^=a;b>>=1;a*=2;if(a&8)a^=11;}return z;}
void initPerm(){
 for(int i=0;i<56;i++){
  int a=i%8,b=i/8,l=1;for(int j=0;j<b;j++)l=gf(l,2);
  for(int x=0;x<56;x++){
   int h=x%8,j=x/8;
   int z=0;
   if(mode==1)z=h^a;
   if(mode==2)z=gf(h,l)^a;
   if(mode==3)z=(h+a)%8;
   if(mode==4)z=((h^a)&4)|((h+a)&3);
   if(mode==5)z=((h^a)&4)|(((a&4)?a-h:a+h)&3);
   if(mode==6)z=((h^a)&4)|(((a&4)?a-h+((h&4)?2:0):a+h)&3);
   perm[i][x]=z+8*((j+b)%7);
  }
  for(int x=0;x<r;x++)perm[i][56+x]=56+(ext?((x+a)%ext):x);
 }
}
U act(U x,int i){U y=0;while(x){y|=1ULL<<perm[i][__builtin_ctzll(x)];x&=x-1;}return y;}
""" + s[s.index("unordered_map"):]
s=s.replace('tags[x]=number;x=trans(x);','tags[act(x,i)]=number;').replace('y=trans(y);if','y=act(x,i);if').replace('y=trans(y);}', 'y=act(x,(i+1)%order);}')
s=s.replace('generate();int target','mode=stoi(argv[8]);initPerm();generate();int target')
open("actions.cpp","w").write(s)
