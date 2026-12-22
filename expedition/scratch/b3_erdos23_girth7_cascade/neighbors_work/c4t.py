from lift import *
FF=[(1,1,1),(0,1,1),(1,1,3),(0,1,2)]
l=Lift(5,4,FF);print(l.H,[l.info[b] for b in range(l.nb)])
