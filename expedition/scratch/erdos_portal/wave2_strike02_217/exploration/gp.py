s=open('test.py').read().replace('if pal==t-1 and sorted(h.values())!=list(range(1,t)):return','').replace('if a<=3 and a+b<=3','if a==b==0')
exec(s)
