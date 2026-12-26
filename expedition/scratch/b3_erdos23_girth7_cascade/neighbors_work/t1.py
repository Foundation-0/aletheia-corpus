from lift import *
l=Lift(5,3,F3);print(l.H,l.info)
for fi in (48,48.9,49.1):print(run(l,fi,verb=False,rounds=40)[0])
l=Lift(5,4,F4);print(l.H,l.info)
for fi in (49,60,64,70,75,80):
    r=run(l,fi,rounds=25)
