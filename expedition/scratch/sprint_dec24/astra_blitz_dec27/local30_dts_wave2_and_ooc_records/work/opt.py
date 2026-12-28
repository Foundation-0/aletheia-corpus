s=open('fr.cpp').read()
t=open('new.cpp').read()
part=t[t.index('int val(int'):t.index('int main(')]
s=s.replace('int main(',part+'int main(')
s=s.replace('int c=0,o[40];','int c=0;tries2=24;for(int i=0;i<B;++i)scores[i]=round(1e5*log(max(.1,i-k+4.)) );')
s=s.replace('int p=c+rr(n-c);','int p=nearest(c);')
s=s.replace('if(gen(i,c,nodes))','if(fillone(i,c,nodes,tries2))')
s=s.replace('int a=rr(c);swap(o[a],o[--c]); update(rows[o[c]]);','''int a=rr(c);if(rr(2))a=c-1;
    swap(o[a],o[--c]); update(rows[o[c]]);
    if(c&&rr(3)==0){
     a=rr(c);swap(o[a],o[--c]); update(rows[o[c]]);
    }''')
open('opt.cpp','w').write(s)
