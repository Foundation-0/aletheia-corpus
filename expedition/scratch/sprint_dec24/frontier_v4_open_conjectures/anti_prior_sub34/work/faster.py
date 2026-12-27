s=open('deliverable/box.cpp').read()
s=s.replace('bool cube;','''bool cube,opposite;
U partial[25],discarded;
void check_reflection(U a,U d){
    // Find the only possible center, using first and last in lexicographic order.
    int i=countr_zero(a),j=63-countl_zero(d);
    int u=X[i]+X[j],v=Y[i]+Y[j];
    for(int k=0;k<M;k++){
        int x=u-X[k],y=v-Y[k];
        partial[k]=(x<0||x>=W||y<0||y>=H)?(U(1)<<M):(U(1)<<(W*y+x));
    }
    for(;a;a&=a-1)d^=partial[countr_zero(a)];
    // Test again with OR to ensure multiple off-box images cannot cancel.
    opposite=!d;
}
bool reflected(U b,U c){
    U r=0;
    for(;b;b&=b-1)r|=partial[countr_zero(b)];
    return r==c;
}''')
s=s.replace('    for(;a;a&=a-1)d^=partial[countr_zero(a)];\n    // Test again with OR to ensure multiple off-box images cannot cancel.\n    opposite=!d;', '''    U r=0;
    for(;a;a&=a-1)r|=partial[countr_zero(a)];
    opposite=r==d;''')
s=s.replace('    if(cube&&!quick(p[1],p[3]))return;', '''    if(cube&&opposite&&reflected(p[1],p[3])){discarded++;return;}
    if(cube&&!quick(p[1],p[3]))return;''')
s=s.replace('    if(cube && transform(a,3)==d)', '    if(cube)check_reflection(a,d);\n    if(cube && transform(a,3)==d)')
s=s.replace('<<" quick_pass="<<filtered','<<" symmetric_shells="<<discarded<<" quick_pass="<<filtered')
s=s.replace('    shells++;','    shells++;if(cube && shells%100000000==0)cerr<<shells<<" "<<discarded<<" "<<filtered<<endl;')
open('speed.cpp','w').write(s)
