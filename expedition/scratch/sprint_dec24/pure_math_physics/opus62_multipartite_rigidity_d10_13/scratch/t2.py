from ex4 import *
from ex2 import Pok
for d in range(5,21):
    s,t=starviol(d),triviol(d)
    e=[x for x in s|t if Pok(d,x)]
    print(d,len(s),len(t),"tri only",len(t-s),sorted(t-s)[:4],"| exc",len(e),"n1<=d:",len([x for x in e if x[0]<=d]))
