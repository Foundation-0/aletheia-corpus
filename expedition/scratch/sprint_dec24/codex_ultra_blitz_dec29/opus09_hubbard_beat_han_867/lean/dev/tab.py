G4=[(1,0,0,1),(0,-1,1,0),(-1,0,0,-1),(0,1,-1,0),(-1,0,0,1),(1,0,0,-1),(0,1,1,0),(0,-1,-1,0)]
M=lambda g,h:(g[0]*h[0]+g[1]*h[2],g[0]*h[1]+g[1]*h[3],g[2]*h[0]+g[3]*h[2],g[2]*h[1]+g[3]*h[3])
T=[[G4.index(M(g,h)) for h in G4] for g in G4];n=0
for g in range(8):
    for h in range(8): n|=T[g][h]<<(3*(8*g+h))
print(hex(n)); print([T[g].index(0) for g in range(8)])
