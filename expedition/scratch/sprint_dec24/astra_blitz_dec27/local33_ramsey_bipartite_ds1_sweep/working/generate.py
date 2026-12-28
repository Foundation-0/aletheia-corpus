exec(open('extend.py').read().split('for sets,edge')[0])
from pathlib import Path
D=Path('deliverable')
P=[{i for i in range(64) if a>>i&1} for a in [0x1e00e100e100e100,0xe1001e001e001e00,0x1eeee11100000000,0xe1111eee00000000,0xee0011e100e100,0x1100ee1e001e00]]
Q=[{i for i in range(64) if a>>i&1} for a in [0x3ffff333f333f333,0xfcccfccccffffccc]]
f=open('coreout2').read().splitlines()
L=[('j58',P[:2],lambda i,j:True),('j67',Q,lambda i,j:False),('k8',P,lambda i,j:i//2!=j//2),('k9',P[:4]+[set()]*7,lambda i,j:int(f[max(i,j)][min(i,j)]))]
for name,l,e in L:
 red,blue=extra(g,l,e)
 n=len(red)
 (D/(name+'.txt')).write_text(''.join(''.join('x' if i==j else '0' if j in red[i] else '1' for j in range(n))+'\n' for i in range(n)))
 with open(name+'.inc','w') as file:
  file.write(f'def {name} : Nat := {sum(1<<(n*i+j) for i in range(n) for j in red[i])}\n')
