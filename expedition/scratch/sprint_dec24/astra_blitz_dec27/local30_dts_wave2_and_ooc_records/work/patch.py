s=open('core.cpp').read()
s=s.replace('int main(',open('end.inc').read()+'\nint main(').replace('loosen=ac>=9?atoi(av[8]):0;', 'term=atoi(av[8]);loosen=ac>9?atoi(av[9]):n;')
s=s.replace('int p=c+rr(n-c);','''if(c==n-term){
    if(finish(o+c)){
     c=n;
     for(int j=0;j<n;++j)rows[j].print();
     cerr<<"success "<<n<<" "<<k<<" "<<m<<" "<<t<<" "<<z<<"\\n"; goto done;
    }
    if(!c)break;
    int a=rr(c);swap(o[a],o[--c]); update(rows[o[c]]);
   }
   int p=c+rr(n-c);''').replace(' done:\n',''' done:
 cerr<<"done "<<tests<<"/"<<tc<<" ";for(int i=0;i<term;++i)cerr<<ncand[i]/max(tc,1LL)<<"/"<<cc[i]<<" ";''')
open('end.cpp','w').write(s)
