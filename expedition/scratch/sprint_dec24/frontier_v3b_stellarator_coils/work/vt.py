import sys,json,time; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from independent_fieldline_verifier import *
from multiprocessing import Pool
def f(t): return verify(json.load(open('js/%s.json'%t)),turns=120,full=False)
if __name__=='__main__':
    with Pool(8) as p:
        for r in p.imap(f,sys.argv[1:]): show(r)
