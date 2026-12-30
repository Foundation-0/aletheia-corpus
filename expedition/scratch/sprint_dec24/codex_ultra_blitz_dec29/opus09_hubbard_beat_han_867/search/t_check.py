from prob import *;from fam import *
D4_=disk(4);D5=disk(5)
coin=lambda a,b,c:len({a,b,c})<3 and mst(a,b,c)<=1
star1=lambda a,b,c:len({a,b,c})==1 or (len({a,b,c})==2 and mst(a,b,c)<=1 and O in(a,b,c))
for tag,f in (('s8',star1),('s7',coin)):
    P1=both('h',"P",H1(D5)+H3(D4_,f))+both('q','P',Q3(D4_,f))
    prepare(tag,P1);p=load(tag,1.75);print(tag,'%.6f'%ipm_solve(p,7/8,verbose=False)[0])
    G1=both('Gh',"G",H1(D5)+H3(D4_,f))+both('Gq','G',Q3(D4_,f))
    prepare(tag+'g',P1+G1);p=load(tag+'g',1.75);print(tag,'%.6f'%ipm_solve(p,None,verbose=False)[0],flush=True)
