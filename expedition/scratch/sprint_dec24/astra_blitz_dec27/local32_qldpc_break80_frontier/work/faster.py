from pathlib import Path
s=Path('fast.hpp').read_text()
s=s.replace('int ban[640]{};', '''int ban[640]{};
    struct Cut {
        int r[3],len=0;
        Syn mask[3];
    } cut[640];
    void toggle(int q) {
        for(int j=0;j<cut[q].len;j++) near[cut[q].r[j]] ^= cut[q].mask[j];
    }''')
s=s.replace('degree=max(degree,wt(col[q]));','''degree=max(degree,wt(col[q]));
            Syn a=col[q];
            while(a) {
                int x=first(a);
                a^=Syn(1)<<x;
                if(a){
                   int i=cut[q].len++;
                   if(i>=3)throw runtime_error("degree");
                   cut[q].r[i]=x; cut[q].mask[i]=a;
                }
            }''').replace('if (visit(s^col[q],child,left-1)) return true;', '''toggle(q);
            bool ok=visit(s^col[q],child,left-1);
            toggle(q);
            if (ok)return true;''').replace('if (visit(col[q],v,limit-1)) return true;','''toggle(q);
            bool ok=visit(col[q],v,limit-1);
            toggle(q);
            if(ok)return true;''')
Path('quick.hpp').write_text(s)
s=Path('speed.cpp').read_text().replace('fast.hpp','quick.hpp')
s=s.replace('        passed++;','''        if(cols==10 && unit>=2){
          for(int side=0;side<8;side+=4){
            int cyc=0;
            for(int i=side;i<side+4;i++)for(int j=i+1;j<side+4;j++)for(int k=j+1;k<side+4;k++)
            for(int x=0;x<10;x++)if(shift[i][x]>=0&&shift[j][x]>=0)
            for(int y=0;y<10;y++)if(x!=y&&shift[j][y]>=0&&shift[k][y]>=0)
            for(int z=0;z<10;z++)if(x!=z&&y!=z&&shift[i][z]>=0&&shift[k][z]>=0)
            if((shift[i][x]-shift[j][x]+shift[j][y]-shift[k][y]+shift[k][z]-shift[i][z])%p==0)cyc++;
            if(cyc>8)good=false;
          }
          if(!good)continue;
          for(int i=0;i<8;i++) {
              int cnt[8][65]{};
              for(int j=i/4*4;j<i/4*4+4;j++)if(j!=i)
              for(int x=0;x<10;x++)if(shift[i][x]>=0&&shift[j][x]>=0)
              for(int y=0;y<10;y++)if(y!=x&&shift[j][y]>=0)
              for(int k=i/4*4;k<i/4*4+4;k++)if(k!=j&&shift[k][y]>=0) {
                 int v=(2*p+shift[i][x]-shift[j][x]+shift[j][y]-shift[k][y])%p;
                 cycles+=cnt[k][v]++;
              }
          }
          if(cycles>unit)continue;
        }
        passed++;''')
s=s.replace('if(unit==1)','if(unit==1||cols==10)').replace('if(unit!=1)for','if(unit!=1&&cols!=10)for')
s=s.replace('if(passed%50==0)','if(passed%100==0)').replace('x.through(11,p)','x.through(10,p)').replace('x.through(13,p)','x.through(12,p)').replace('d>16 && x.through(14,p)','d>15 && x.through(14,p)')
Path('quick.cpp').write_text(s)
