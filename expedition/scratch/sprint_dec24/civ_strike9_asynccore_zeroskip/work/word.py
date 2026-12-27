import sys,json,os
sys.path.insert(0,'deliverable')
import yosys_verify_zeroskip as v
with open('deliverable/netlists/di_zeroskip_mac8.json') as f:n=json.load(f)
count=0
for acc in [0,0x7fff,0x8000,0xffff]:
 for chunk in range(0,256,16):
  ops=[(a,b,acc,v.tag_of(a,b)) for a in range(chunk,chunk+16) for b in range(256)]
  actual,null=v.settle(n,ops)
  bus=n['ports']['acc_next'][1]
  for i,(a,b,_,t) in enumerate(ops):
   result=(acc+a*b)&65535
   for j in range(8):
    digit=sum(((actual[bus[4*j+k]]>>i)&1)<<k for k in range(4))
    if not digit: digit=1<<(acc>>(j*2)&3)
    if digit!=1<<(result>>(j*2)&3):raise ValueError((a,b,acc,j))
   count+=1
print('Unsigned decoded comparisons',count)
