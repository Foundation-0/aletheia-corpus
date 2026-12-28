s=open("book.cpp").read()
s=s[:s.index('int mul')]+'int mult[64][64]; int mul(int i,int j){return mult[i][j];}\n'+s[s.index('vector<U> orbs'):]
s=s[:s.index('int main')]+'''
int main(int argc,char**argv){
 int x;h=atoi(argv[1]);
 int be[20][25]={};
 ifstream groups("groups");
 while(groups>>n>>a){
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)groups>>mult[i][j];
  ifstream inp("params");
  int y;
  while(inp>>r>>s>>y>>x){
   if(y!=n)continue;
   if(argc>2&&n!=atoi(argv[2]))continue;
   if(argc>3&&r!=atoi(argv[3]))continue;
   best=be[r][s]?be[r][s]:100;
   run();
   be[r][s]=best;
   if(!best)return 0;
  }
 }
}
'''
open('gr.cpp','w').write(s)
