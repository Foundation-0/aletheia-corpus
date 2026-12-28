for d in ([*range(1,8),29,37],[1,4,5]):
 p=[0]
 for i in range(1,160):p.append(1+min(p[i-c] for c in d if c<=i))
 print(d)
 for j in range(1,6): print(j, [i for i,c in enumerate(p) if c==j][:80])
