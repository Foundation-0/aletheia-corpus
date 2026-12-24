import re
s=open('tree.cpp').read()
s=s.replace("int n; typedef","int n; vector<int> f0; vector<signed char> G0; typedef")
# nonzero facts: same slice, j>i ; strictness across handled by f0
s=s.replace("""for(int j=0;j<n;j++)for(int i=0;i<j;i++){bool ok=false;for(int f:fs)if(F[f][j*n+i]){ok=true;break;} if(!ok)return false;}""",
"""for(int j=0;j<n;j++)for(int i=0;i<j;i++)if(f0[i]==f0[j]){bool ok=false;for(int f:fs)if(F[f][j*n+i]){ok=true;break;} if(!ok)return false;}""")
s=s.replace("bool nz=j>i;","bool nz=(j>i&&f0[i]==f0[j])||f0[j]>f0[i];")
s=s.replace("auto g=restrict_(fs,r,w); if(feas(g,reps))","if(G0[r]!=G0[w])continue; auto g=restrict_(fs,r,w); if(feas(g,reps))")
s=s.replace("if(w/n>w%n&&r==0){continue;} tot++;","if(G0[r]!=G0[w])continue; if(r==0&&w/n>w%n&&f0[w/n]==f0[w%n]){continue;} tot++;")
s=s.replace("int beam=atoi(v[3]);","int beam=atoi(v[3]); for(int i=0;i<n;i++)f0.push_back(v[4][i]-'0'); for(int i=0;i<n;i++)for(int j=0;j<n;j++)G0.push_back(max(0,f0[i]-f0[j]));")
open('tree2.cpp','w').write(s)
