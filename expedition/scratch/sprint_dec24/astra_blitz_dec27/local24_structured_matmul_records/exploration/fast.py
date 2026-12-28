s=open("core.cpp").read().replace('L start,full;','L start,full;\n int neighbors[24][80],degree[24]={};')
s=s.replace('   L b=loc[add(forms[i],a)];','''   L b=loc[add(forms[i],a)];
   neighbors[i][degree[i]++]=add(forms[i],a);
   neighbors[j][degree[j]++]=add(forms[i],a);''')
s=s.replace('    for(int y:helpers)touched|=loc[add(x,y)]|loc[add(x,opp[y])];','').replace('   for(int f:forms)if(f!=t){consider(add(t,f));consider(add(t,opp[f]));}\n   for(int f:helpers){consider(add(t,f));consider(add(t,opp[f]));}','''   int i=__builtin_ctz(isolated);
   for(int j=0;j<degree[i];j++)consider(neighbors[i][j]);''').replace('int t=forms[__builtin_ctz(isolated)];','')
s=s.replace('   helpers.push_back(x);','''   // Maintain the incident terminals of a prospective last helper.
   // Append the two possible signs, restoring these lists on backtracking.
   L saved[24][2];
   if(rem>1&&left){
    for(L a=left;a;a&=a-1){
     int i=__builtin_ctz(a),f=forms[i];
     for(int z=0;z<2;z++){
      int u=add(x,z?opp[f]:f);
      neighbors[i][degree[i]++]=u;saved[i][z]=touch[u]&(1u<<i);
      touch[u]|=1u<<i;
     }
    }
   }
   helpers.push_back(x);''')
s=s.replace('   helpers.pop_back();','''   helpers.pop_back();
   if(rem>1&&left){
    for(L a=left;a;a&=a-1){
     int i=__builtin_ctz(a);
     for(int z=1;z>=0;z--){
      int u=neighbors[i][--degree[i]];
      touch[u]=(touch[u]&~(1u<<i))|saved[i][z];
     }
    }
   }''')
open('fastcore.cpp','w').write(s)
open('fast.cpp','w').write(s+open('xp.cpp').read()[open('xp.cpp').read().index('int main'):])
