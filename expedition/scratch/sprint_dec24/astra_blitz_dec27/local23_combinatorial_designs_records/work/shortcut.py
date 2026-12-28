s=open("list.cpp").read().replace("mt19937 gen;","mt19937 gen; long long draws=0,base;").replace("return (U(gen())","++draws;return (U(gen())")
a=s.index('  auto &v=a[size];')
b=s.index('  ++size;',a)
s=s[:a]+s[b:]
s=s.replace("if(join(0,(1u<<n)-(1u<<ahead),q))return true;","")
s=s.replace('for(rep=0;nodes<caps;rep++){','for(rep=0;rep<=caps;rep++){')
s=s.replace('if(rep%100000==0)init();','if(rep%100000==0){base=draws;init();}')
s=s.replace('if(trial()){statlog();output();return 0;}', '''if(rep==caps){cout<<n<<" "<<k<<" "<<M<<" "<<argv[4]<<" "<<rep<<" "<<mode/100<<" "<<mode%100<<" "<<base<<" "<<draws;for(int i=0;i<n;i++)cout<<" "<<row[i][1];cout<<endl;return 0;} trial();''')
open('short.cpp','w').write(s)
