import sys,cProfile,pstats
sys.path.insert(0,'.')
import independent_verifier as V
c=V.Case(V.read_json('specs/domain_b.json'),V.read_json('certs/domain_b.cert.json'))
pr=cProfile.Profile(); pr.enable(); c.run(('cell',0)); pr.disable(); print(len(c.cert['envelope']['cells'][0]['candidate']['steps'])+len(c.cert['envelope']['cells'][0]['baseline']['steps']))
pstats.Stats(pr).sort_stats('tottime').print_stats(10)
