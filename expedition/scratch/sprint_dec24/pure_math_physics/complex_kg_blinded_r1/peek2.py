import gzip,json,sys
S=sys.argv[1]
def g(n): return json.load(gzip.open(S+'/cert_'+n+'.json.gz'))
for d in (9,10):
    r=g('real_%d'%d)
    print(d,{k:v for k,v in r['dual'].items()})
    print('cover',[len(c) for c in r['cover']],[c.count(0) for c in r['cover']],set(sum(r['cover'],[])))
    print('witness_rule',r['witness_rule'],'pivots',str(r['pivots'])[:700])
    print('coeff',[ (str(c).rstrip('0'),len(str(c))) for c in r['coeff']])
    print({k:(str(v)[:60]) for k,v in r['result'].items()}); print(str(r['tail_enclosure'])[:900])
    print(r['grid']['L'],r['grid']['W'],r['grid']['N'])
for d in range(2,7):
    r=g('complex_%d'%d); print(d,r['params'],r['cap'],min(r['weights']),max(r['weights']),r['grid']['kernel'],list(r))
r=g('real_gaussian'); print(r['params'],str(r['pivots'])[:1500]); 
r=g('complex_gaussian'); print(min(r['weights']),max(r['weights']),r['weights'][-3:])
print(g('complex_3')['pivots'][0],g('complex_3')['pivots'][8])
