"""The numbers of the article with all rules, at the step read off all 23 data"""
from low import *
if __name__=='__main__':
    for r in(9.7892,R60):
        P=predict(r); X,T=chi2(P,True); rho=((math.log(P['z']['rho']/2.24))/.0089)**2; print('r %.5f chi2 22: %.2f ; with the dark energy %.2f'%(r,X,X+rho)); print('low',{k:float('%.5g'%v) for k,v in lowmass(P).items()},'force',{k:float('%.6g'%v) for k,v in lowforce(P).items()})
        print('m_nu',P['w']*1e3,'sum %.1f mbb %.2f'%(P['w'].sum()*1e3,P['mbb']*1e3),'signs',np.sign(P['sw']),'angles',P['p'],'V',P['V'])
