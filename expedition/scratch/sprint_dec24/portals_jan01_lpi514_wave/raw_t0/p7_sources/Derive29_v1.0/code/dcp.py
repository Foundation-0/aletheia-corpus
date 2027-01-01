from fit import *
P=predict(9.7892); Q=P['Q']; s12,s13,s23=[math.sqrt(x) for x in P['p']]; c12,c13,c23=[math.sqrt(1-x*x) for x in(s12,s13,s23)]
A=Q**2; cd=(A[1,0]-s12**2*c23**2-c12**2*s23**2*s13**2)/(2*s12*c23*c12*s23*s13); print('cos delta_CP = %.4f'%cd); print(np.round(Q,4)); print('lepton order e mu tau; |U|^2',np.round(A,4))
F=P['F']; W=F['B']; print('shares W (rows: families of the partners u c t; columns e mu tau)\n',np.round(W,4)); print('heavy masses GeV: triplets',['%.2e'%(x*P['z']['vR']) for x in F['tens'][0]],'doublets',['%.2e'%(x*P['z']['vR']) for x in F['tens'][1]],'k vR %.2e'%(P['z']['k']*P['z']['vR']),'Mc %.2e Mu %.2e'%(P['z']['Mc'],P['z']['Mu']),'WR %.2e'%(P['z']['WR']*P['z']['vR']))
# nu by full matrix: check of the form (116) with explicit states for the lepton doublets
k=F['k']; Y=F['Y']; M=-(k/math.sqrt(9.7892))*F['K']; vR=1.; v=1e-6
m=np.block([[np.zeros((3,3)),v*np.diag(Y)],[vR*np.diag(Y),vR*M]]); U,S,Vh=np.linalg.svd(m); print('light charged leptons, full 6x6 / formula',np.sort(S)[:3]/v,np.sort(F['ml']*np.array([1,1,1/math.sqrt(1-P['z']['shT'])]))) 
