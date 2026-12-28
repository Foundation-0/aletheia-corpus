s=open('bigpost.cpp').read().replace('while(getline(cin,line)){','while(getline(cin,line)){').replace('for(int i=0;i<B;i++)for(U y=v[i];y;y&=y-1)cout<<dec<<l<<" "<<hex<<reps[i*64+__builtin_ctzll(y)]<<" "<<line<<endl;', '''int cnt=0;
  for(int i=0;i<B;i++)for(U y=v[i];y;y&=y-1){U x=reps[i*64+__builtin_ctzll(y)],q=x;do {cnt++;q=trans(q);}while(q!=x);}
  cout<<cnt<<" "<<l<<" "<<line<<endl;''')
open('cnt.cpp','w').write(s)
