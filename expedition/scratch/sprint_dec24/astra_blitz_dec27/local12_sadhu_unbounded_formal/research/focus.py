p='deliverable/search/pack.cpp'
s=open(p).read()
w=open('more.cpp').read().split('groups={')[1].split('};')[0]
s=s.replace('groups={','groups={'+w+',').replace('{"01234567","0246.1357.89"}','{"01234567","0246.1357.89"}')
s=s.replace('for(int a=1;a<=8;a++)for(int b=0;b<6*a;b++){','for(auto [a,b]:vector<pair<int,int>>{{2,5},{2,9},{2,10},{5,28},{8,46}}){')
s=s.replace('if(done.count','if(done.count')
s=s.replace('auto sol=solve','if(u||z)continue; auto sol=solve')
open('focus.cpp','w').write(s)
