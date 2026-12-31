/* plane7: coordinate-free planes W in T^7 all of whose coordinate-free repeated-speed lines are dilates of
   {1,...,6} with one speed repeated (Section 15, seven speeds). W is spanned by two such lines q, v:
   q = (1,2,3,4,5,6,r), 1<=r<=6, and v a signed permutation of (1,...,6,u'), 1<=u'<=6, first entry positive.
   Rows p_k = (q_k, v_k). For each pair i<j and sign e, the line ker(l_i - e l_j) has speeds d_k = det(p_k, p_i + e p_j);
   if no d_k vanishes, the distinct |d_k| must be d,2d,...,6d with d = min |d_k|.
   Prints, for each r, the number of candidates, those with distinct rows, the survivors, and checks that every
   survivor is T_u x T: deleting one row leaves six pairwise proportional rows with q-entries 1,...,6. */
#include <stdio.h>
#include <stdlib.h>
static int q[7], v[7], cnt_total, cnt_rows, cnt_pass, cnt_prod;
static int test(void){
    for(int i=0;i<7;i++) for(int j=i+1;j<7;j++) for(int e=-1;e<=1;e+=2){
        int a=q[i]+e*q[j], b=v[i]+e*v[j]; int d[7], zero=0, mn=1<<30;
        for(int k=0;k<7;k++){ int x=q[k]*b-v[k]*a; if(x<0) x=-x; if(!x){ zero=1; break; } d[k]=x; if(x<mn) mn=x; }
        if(zero) continue;
        int seen[7]={0};
        for(int k=0;k<7;k++){ if(d[k]%mn) return 0; int m=d[k]/mn; if(m<1||m>6) return 0; seen[m]=1; }
        for(int m=1;m<=6;m++) if(!seen[m]) return 0; }
    return 1; }
static int isproduct(void){
    for(int del=0;del<7;del++){ int ok=1, qs[7]={0}; int ref=-1;
        for(int k=0;k<7 && ok;k++){ if(k==del) continue; if(ref<0){ ref=k; } else if(q[k]*v[ref]-v[k]*q[ref]) ok=0; }
        if(!ok) continue;
        for(int k=0;k<7;k++){ if(k==del) continue; int a=q[k]<0?-q[k]:q[k]; if(a<1||a>6||qs[a]) ok=0; else qs[a]=1; }
        if(ok) return 1; }
    return 0; }
static int used[7]; static int ms[7]; int base[7];
static void perm(int pos){
    if(pos==7){ /* signs: first entry positive */
        for(int s=0;s<64;s++){ v[0]=ms[0]; for(int k=1;k<7;k++) v[k]=(s>>(k-1)&1)?-ms[k]:ms[k];
            cnt_total++;
            int dup=0; for(int i=0;i<7 && !dup;i++) for(int j=i+1;j<7;j++) if(q[i]==q[j]&&v[i]==v[j]){ dup=1; break; }
            if(dup) continue; cnt_rows++;
            if(test()){ cnt_pass++; if(isproduct()) cnt_prod++; } }
        return; }
    for(int k=0;k<7;k++){ if(used[k]) continue; /* skip duplicate values at the same position */
        int skip=0; for(int l=0;l<k;l++) if(!used[l] && base[l]==base[k]) { skip=1; break; }
        if(skip) continue; used[k]=1; ms[pos]=base[k]; perm(pos+1); used[k]=0; }
}

int main(void){
    for(int r=1;r<=6;r++){ for(int k=0;k<6;k++) q[k]=k+1; q[6]=r; cnt_total=cnt_rows=cnt_pass=cnt_prod=0;
        for(int u=1;u<=6;u++){ for(int k=0;k<6;k++) base[k]=k+1; base[6]=u; perm(0); }
        printf("r=%d: candidates %d, distinct rows %d, pass %d, products %d\n",r,cnt_total,cnt_rows,cnt_pass,cnt_prod); }
}
