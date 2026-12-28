s=open('testrot.cpp').read().replace('x^rot(x,d):','rot(x,d)^rot(x,p-d):')
s=s.replace('for(int i=1;i<=L;i++)a.push_back(i);', '''int count=atoi(argv[3]);
 vector<int> ind;
 int r=w==6?2:3;
 for(int i=1;i<=L;i++){
    if(find(ind.begin(),ind.end(),i)!=ind.end())continue;
    int x=i;
    do{
      ind.push_back(x);
      x=x*r%p;x=min(x,p-x);
    }while(x!=i);
 }
 L=count;a=vector<int>(ind.begin(),ind.begin()+L);
 if(mul(1,a[0])==0)return 1;''')
s=s.replace('trial<5000','trial<15000').replace('w==6?4:3','4')
s=s.replace('best=t;cout','if(w==8 && t<L*12)continue;best=t;cout')
open('more.cpp','w').write(s)
