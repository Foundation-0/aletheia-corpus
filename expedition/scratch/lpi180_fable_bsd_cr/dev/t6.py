import sys; sys.path.insert(0,'..')
import importlib.util
spec=importlib.util.spec_from_file_location('v','../verify_strong_bsd_cr.py'); v=importlib.util.module_from_spec(spec); spec.loader.exec_module(v)
for ai in [[0,-1,1,-10,-20],[0,-1,1,-7820,-263580],[0,-1,1,0,0],[0,1,1,-23,-50],[1,1,0,-1154,-15345],[1,1,0,-2369,20862],[1,0,0,-1,0],[0,1,1,-2,0],[0,0,1,-7,6],[1,1,0,-6,0],[1,1,0,-21,0],[1,1,0,84,105],[0,-1,1,-929,-10595]]:
    E=v.EC(ai); tp=E.torsion_points(); print(ai, len(tp)+1, E.torsion_upper(), [(str(p[0]),str(p[1])) for p in tp])
