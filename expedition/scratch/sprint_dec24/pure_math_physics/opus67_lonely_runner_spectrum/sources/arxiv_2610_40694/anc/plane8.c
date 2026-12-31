/* plane8: conditional eight-speed analogue of plane7 (Section 15). Bases U_1={1..7}, U_2={1,2,3,4,5,7,12},
   U_3={1,4,5,6,7,11,13}. q = (U_i in increasing order, r) with r in U_i; v a signed permutation of (U_j, r'),
   r' in U_j, first entry positive. Rows p_k=(q_k,v_k) must be distinct. For each pair i<j and sign e with all
   eight d_k = det(p_k, p_i + e p_j) nonzero, the distinct |d_k| divided by their minimum must be one of U_1,U_2,U_3.
   Prints for each q the counts and checks that every survivor is T_{U_i} x T. */
#include <stdio.h>
#include <stdlib.h>
static const int U[3][7]={{1,2,3,4,5,6,7},{1,2,3,4,5,7,12},{1,4,5,6,7,11,13}};
static int q[8], v[8], base[8], ms[8], used[8];
static long long cnt_total,cnt_rows,cnt_pass,cnt_prod;
static int isU(const int*seen){ /* seen[m]=1 for the multiples present, m<=13 */
    for(int u=0;u<3;u++){ int ok=1; int in[14]={0}; for(int k=0;k<7;k++) in[U[u][k]]=1;
        for(int m=1;m<=13;m++) if(in[m]!=seen[m]){ ok=0; break; } if(ok) return 1; }
    return 0; }
static int test(void){
    for(int i=0;i<8;i++) for(int j=i+1;j<8;j++) for(int e=-1;e<=1;e+=2){
        int a=q[i]+e*q[j], b=v[i]+e*v[j]; int d[8], zero=0, mn=1<<30;
        for(int k=0;k<8;k++){ int x=q[k]*b-v[k]*a; if(x<0) x=-x; if(!x){ zero=1; break; } d[k]=x; if(x<mn) mn=x; }
        if(zero) continue;
        int seen[14]={0};
        for(int k=0;k<8;k++){ if(d[k]%mn) return 0; int m=d[k]/mn; if(m<1||m>13) return 0; seen[m]=1; }
        if(!isU(seen)) return 0; }
    return 1; }
static int isproduct(int ui){
    for(int del=0;del<8;del++){ int ok=1, ref=-1, qs[14]={0};
        for(int k=0;k<8 && ok;k++){ if(k==del) continue; if(ref<0) ref=k; else if(q[k]*v[ref]-v[k]*q[ref]) ok=0; }
        if(!ok) continue;
        int cnt=0; for(int k=0;k<8;k++){ if(k==del) continue; int a=q[k]<0?-q[k]:q[k]; if(a>13||qs[a]) ok=0; else { qs[a]=1; cnt++; } }
        if(!ok) continue;
        for(int k=0;k<7;k++) if(!qs[U[ui][k]]) ok=0;
        if(ok) return 1; }
    return 0; }
static int cur_ui;
static void perm(int pos){
    if(pos==8){
        for(int s=0;s<128;s++){ v[0]=ms[0]; for(int k=1;k<8;k++) v[k]=(s>>(k-1)&1)?-ms[k]:ms[k];
            cnt_total++;
            int dup=0; for(int i=0;i<8 && !dup;i++) for(int j=i+1;j<8;j++) if(q[i]==q[j]&&v[i]==v[j]){ dup=1; break; }
            if(dup) continue; cnt_rows++;
            if(test()){ cnt_pass++; if(isproduct(cur_ui)) cnt_prod++; } }
        return; }
    for(int k=0;k<8;k++){ if(used[k]) continue; int skip=0; for(int l=0;l<k;l++) if(!used[l]&&base[l]==base[k]){ skip=1; break; } if(skip) continue;
        used[k]=1; ms[pos]=base[k]; perm(pos+1); used[k]=0; }
}
int main(int argc,char**argv){
    int lo=argc>1?atoi(argv[1]):0, hi=argc>2?atoi(argv[2]):20, idx=0;
    for(int ui=0;ui<3;ui++) for(int ri=0;ri<7;ri++,idx++){ if(idx<lo||idx>hi) continue;
        for(int k=0;k<7;k++) q[k]=U[ui][k]; q[7]=U[ui][ri]; cur_ui=ui; cnt_total=cnt_rows=cnt_pass=cnt_prod=0;
        for(int uj=0;uj<3;uj++) for(int rj=0;rj<7;rj++){ for(int k=0;k<7;k++) base[k]=U[uj][k]; base[7]=U[uj][rj]; perm(0); }
        printf("q=(U%d, r=%d): candidates %lld, distinct rows %lld, pass %lld, products %lld\n",ui+1,U[ui][ri],cnt_total,cnt_rows,cnt_pass,cnt_prod); fflush(stdout); }
}
