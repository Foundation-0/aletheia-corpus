import sys, runpy
sys.argv=['x']
g=runpy.run_path(sys.argv_path if False else '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hr3519_blinded_audit_r1/audit_scripts/hr3519_brute.py', run_name='lib')
try:
    res,nodes,fam=g['search'](13,5,True,int(sys.argv[1]) if len(sys.argv)>1 else 4000000)
    print('(5,13) engine B:', 'FEASIBLE' if res else 'INFEASIBLE', 'nodes', nodes)
except RuntimeError as e:
    print('(5,13) engine B: node cap reached', g['NODES'][0])
