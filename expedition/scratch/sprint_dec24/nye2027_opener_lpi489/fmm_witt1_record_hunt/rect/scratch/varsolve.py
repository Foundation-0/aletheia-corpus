from pathlib import Path
s=Path('lift.cpp').read_text().split('int main(')[0]
s=s.replace('int solve(int mod,bool cert){', '''int col[MAXL],at[MAXL];mt19937 rnd(4890345);
int solve(int mod,bool cert){
 for(int j=1;j<=R*L;j++)at[j]=j;
 shuffle(at+1,at+1+R*L,rnd);
 stable_sort(at+1,at+1+R*L,[&](int a,int b){
  auto pri=[&](int j){return mod==2?!!(A[j]&1):abs(A[j])==mod/2;};
  return pri(a)<pri(b);});
 for(int j=1;j<=R*L;j++)col[at[j]]=j;
''').replace('mark(mat[ij+i*M[t]],var(h,t,i))','mark(mat[ij+i*M[t]],col[var(h,t,i)])').replace('sol[j]=bit(vec,j)','sol[j]=bit(vec,col[j])')
s+='''int main(int argc,char**argv){
 for(int a=1;a<argc;a++){
  for(int trial=0;trial<250;trial++){
   init(argv[a]);assert(!contract(2));
   int q=2,err=contract();
   while(q<8&&solve(q,false)){q*=2;assert(!contract(q));err=contract();if(!err)break;}
   if(!err){
    cout<<argv[a]<<" exact "<<q<<" trial "<<trial<<endl;
    string f=argv[a];f+=".z";
    ofstream o(f);o<<R<<" 3 4 5\\n";
    for(int j=1;j<=R*L;j++)o<<A[j]<<(j%L?' ':'\\n');
    break;
   }
   if(q==2){cout<<argv[a]<<" obstructed"<<endl;break;}
   if(trial==249)cout<<argv[a]<<" failed"<<endl;
  }
 }
}
'''
Path('varsolve.cpp').write_text(s)
