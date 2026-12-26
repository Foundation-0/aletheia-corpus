import sys, importlib.util
spec=importlib.util.spec_from_file_location('v','verify_strong_bsd_cr.py'); v=importlib.util.module_from_spec(spec); spec.loader.exec_module(v)
fr=v.Fraction
for ai,gens in [([1,0,0,-1,0],[(fr(1),fr(0))]),([1,0,0,4,1],[(fr(1),fr(2))]),([1,1,0,-6,0],[(fr(-3),fr(3)),(fr(-2),fr(4))]),([1,1,0,24,30],[(fr(-1),fr(3)),(fr(1),fr(7))])]:
    E=v.EC(ai); tors=E.torsion_points()
    print(ai,[v.saturated_at(E,gens,tors,l) for l in (2,3,5,7)])
    # diagnose ell=2: for each q, structure
    for q in v.primes_upto(80):
        if q==2 or E.disc%q==0: continue
        n=q+1-E.ap(q)
        # count 2-torsion points mod q
        two=sum(1 for x in range(q) if (4*x**3+E.b2*x*x+2*E.b4*x+E.b6)%q==0)
        rp=[v.red_point(P,q) for P in gens]; rt=v.red_point(tors[0],q)
        res=[]
        for P in rp:
            res.append((v.mul_mod(E,n//2,P,q) is not None, v.mul_mod(E,n//2,v.add_mod(E,P,rt,q),q) is not None))
        print('  q',q,'n',n,'#2tors',two,res)
