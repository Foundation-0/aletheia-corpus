from fit import *; from scipy.stats import chi2 as c2
P=predict(9.7892); X,T=chi2(P); d=np.log(P['m']/P['y']); C=P['C']+np.diag([.005]*9)**2
def x9(idx): return float(d[idx]@np.linalg.solve(C[np.ix_(idx,idx)],d[idx]))
al=list(range(9)); nd=[i for i in al if RN.NM[i]!='d']; s23=[t for t in T if t[0]=='s23'][0][3]**2
rho=((math.log(P['z']['rho']/2.24))/.0089)**2
print('all 23: %.1f ; without theta23 %.1f (22) ; without m_d %.1f (22) ; without both %.1f (21)'%(X+rho,X+rho-s23,X+rho-x9(al)+x9(nd),X+rho-s23-x9(al)+x9(nd)))
for x,n in ((35.9,18),(37.0,20),(39.6,22),(39.9,22),(X+rho-s23-x9(al)+x9(nd),20)): print('chi2 %.1f for %d : p = %.4f'%(x,n,c2.sf(x,n)))
m=lambda a,b:a/b; from low import *; q=lowmass(P); print('m_s/m_ud %.2f m_u/m_d %.3f m_s/m_d %.2f'%(2*q['s']/(q['u']+q['d']),q['u']/q['d'],q['s']/q['d'])); a,b,c=q['e'],q['mu'],q['tau']; print('Koide from the rules %.5f'%((a+b+c)/(a**.5+b**.5+c**.5)**2),' measured %.6f'%((.51099895e-3+.1056583755+1.77693)/((.51099895e-3)**.5+.1056583755**.5+1.77693**.5)**2))
ms=[a for a in (1,)]; 
# what the sub-sets say when the two free K-forms are compared: one-loop size at v_R
