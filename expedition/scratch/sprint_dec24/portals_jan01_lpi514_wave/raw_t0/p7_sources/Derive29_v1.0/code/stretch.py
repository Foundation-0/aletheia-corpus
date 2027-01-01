"""Three normalized waves on a piece of a line, -a < x < b.  How do they answer to a stretch, x d/dx ?
Integration by parts: S_ab = (<a|x d/dx|b> + <b|x d/dx|a>)/2 = -1/2 delta_ab + b/2 psi_a(b) psi_b(b) + a/2 psi_a(-a) psi_b(-a), so the lowest eigenvalue of three waves is -1/2, whatever they are.
Checked with random waves; in d dimensions (a ball) the same number is -d/2 and the surface holds many waves."""
import numpy as np
rng=np.random.default_rng(1); print('lowest eigenvalues of S for random waves')
for t in range(6):
    a,b=rng.uniform(.1,1.),rng.uniform(1,10); x,w=np.polynomial.legendre.leggauss(400); x=(b-a)/2+(b+a)/2*x; w=w*(b+a)/2
    n=int(rng.integers(3,6)); f=[];g=[]
    for i in range(n):
        k,p,q=rng.uniform(-2,2),rng.uniform(0,6),rng.uniform(0,3); f.append(np.exp(k*x/b)*np.cos(p*x/b+q)); g.append(k/b*f[-1]-p/b*np.exp(k*x/b)*np.sin(p*x/b+q))
    f,g=np.array(f),np.array(g); G=(f*w)@f.T; L=np.linalg.inv(np.linalg.cholesky(G)); f,g=L@f,L@g; S=(f*w*x)@g.T; S=(S+S.T)/2
    print('  %d waves on (-%.2f, %.2f):'%(n,a,b),np.round(np.linalg.eigvalsh(S),6))
