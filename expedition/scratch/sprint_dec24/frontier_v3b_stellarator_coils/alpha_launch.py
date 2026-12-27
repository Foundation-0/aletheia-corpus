from r2_transport import *
c=Path('../scratch2')
f=compile_kernel(c)
for n in (PRIMARY[0],PRIMARY[2],PRIMARY[1]):
    a=alpha(n,c,f)
    write(c/(n+'_alpha.json'),a)
