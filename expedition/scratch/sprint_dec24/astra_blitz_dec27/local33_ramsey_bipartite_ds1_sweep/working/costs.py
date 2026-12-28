exec(open('extend.py').read().split('for sets,edge')[0])
exec(open('extend.py').read().split("print('J67'")[1].split("\n",1)[1])
for a in (r,b,h,g):
 print('graph',len(a))
 for k in range(2,10):
  print(k,len(list(cl(a,set(range(len(a))),k))))
