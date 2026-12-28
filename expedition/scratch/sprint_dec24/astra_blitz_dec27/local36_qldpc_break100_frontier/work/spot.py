from pathlib import Path
s=Path('quick.cpp').read_text()
i=s.index('if(passed<15')
j=s.index('xnodes+=',i)
s=s[:i]+'''if(x.answer.size()>=17) {
        cout<<draw<<" "<<tested<<" "<<passed<<" "<<dimension(c)<<" "<<cycles;
        for(int j:u)cout<<" "<<j;
        cout<<endl<<"X "<<x.answer.size()<<" 0 0";
        for(int i=0;i<c.n;i++)if(x.answer.has(i))cout<<" "<<i;
        cout<<endl;return 0;
        }'''+s[j:]
Path('spot.cpp').write_text(s)
