s=open('girth.cpp').read().replace('passed++; if(passed%500==0)', '''int cycles=0;
        if(cols==8) {
          int diff[3][90]{};
          for(int i=0;i<3;i++) {
            int a[8];
            for(int j=0;j<8;j++)a[j]=(shift[i][j]-shift[(i+1)%3][j]+p)%p;
            for(int j:a)for(int h:a)if(j!=h)diff[i][(j+p-h)%p]++;
          }
          for(int i=1;i<p;i++) {
            int v=diff[0][i]+diff[1][i]+diff[2][i];
            cycles+=v*(v-1);
          }
          cycles/=4;
          if(cycles>unit)continue;
        }
        passed++; if(passed%50==0)''').replace('if(unit)u.front()','if(unit==1)u.front()').replace('if(!unit)for','if(unit!=1)for')
s=s.replace('Sector x(c,0);', '''Sector x(c,0);''').replace('x.through(13,p)','x.through(13,p)').replace('|| x.through(d-1,p)', '|| (d>16 && x.through(14,p)) || x.through(d-1,p)').replace('<<dimension(c);','<<dimension(c)<<" "<<cycles;')
open('speed.cpp','w').write(s.replace('css.hpp','fast.hpp'))
