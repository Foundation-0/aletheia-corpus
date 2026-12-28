#define main oldmain
#include "ext.cpp"
#undef main
int main(){
 init();
 for(int j=0;j<64;j++){
 U r=G[0][0]|b(0),s=G[0][j]|b(j);
 cerr<<j<<" "<<freeof(C[0][4],r&s)<<" "<<freeof(C[1][5],~(r|s))<<endl;
 }
}
