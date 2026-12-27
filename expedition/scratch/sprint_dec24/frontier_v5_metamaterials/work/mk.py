from par import *
rho=0.15; D,W,H,lt=suite(rho,8,10,False); g=norm(braced_kagome(lt/2,W,H,0.3),rho)
open('prof.txt','w').write(solver_input(g,'tension',MAT,(0.03,1e-3,1e-2,5e-5,0.05,1e-9,1500),3))
