s=open("list.cpp").read()
s=s.replace('const int NOPT=512;', '''#ifndef WIDTH
#define WIDTH 4
#endif
const int NOPT=512*WIDTH;''')
a=s.index('    __m512i bad=')
b=s.index('\n   }',a)
s=s[:a]+'''    unsigned hit=0;
    for(int z=0;z<WIDTH;z++){
     __m512i bank=_mm512_load_si512(q[idx].m+z*8);
     if(!_mm512_test_epi64_mask(bank,bank)){_mm512_store_si512(next[idx].m+z*8,bank);continue;}
     __m512i bad=_mm512_setzero_si512();
     for(int s=0;s<dcount;s++)bad=_mm512_or_si512(bad,_mm512_load_si512(ud[cc.ds[s]].m+z*8));
     __m512i ok=_mm512_andnot_si512(bad,bank);
     hit|=_mm512_test_epi64_mask(ok,ok);
     _mm512_store_si512(next[idx].m+z*8,ok);
    }
    if(!hit){valid=false;break;}'''+s[b:]
s=s.replace('merit*=least;', '''merit*=least;
 int *r=row[i];int spread=*max_element(r+4,r+k+1)-*min_element(r+4,r+k+1);
 merit*=1+double(spread)/M;
''')
s=s.replace('if((rep+1)%10000==0||rep==999)','if((rep+1)%1000==0||rep==99)')
s=s.replace('for(rep=0;nodes<caps;rep++){','''int seed=atoi(argv[4]);
 for(rep=0;nodes<caps;rep++){''')
s=s.replace('if(rep%100000==0)init();','''if(rep%100000==0)init();
  static int save[MAX][10];
  if(rep%100000==0)copy_n(&row[0][0],MAX*10,&save[0][0]);
  copy_n(&save[0][0],MAX*10,&row[0][0]);
  gen.seed(seed*100000u+rep);''')
open("many.cpp","w").write(s)
