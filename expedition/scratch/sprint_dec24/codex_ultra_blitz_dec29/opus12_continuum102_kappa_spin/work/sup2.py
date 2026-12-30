import math
from asym import closed
# largest a for which S can be positive: max over Q of h/d
def mx(a):
    n=600; return max((closed(a,math.sqrt(1-a*a)*i/n)['h1']/closed(a,math.sqrt(1-a*a)*i/n)['d'],math.sqrt(1-a*a)*i/n) for i in range(1,n))
lo,hi=.6,.7
for _ in range(30):
    m=(lo+hi)/2
    if mx(m)[0]>0: lo=m
    else: hi=m
print("window closes at a=",lo,mx(lo))
