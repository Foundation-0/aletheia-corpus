import sys,json; sys.path.insert(0,'deliverable')
import verify_carbon_certs as V
c=V.load('deliverable/certs')
json.dump({"certs":{n:c[n]['sha256'] for n in V.NAMES},"params":{n:V.param_digest(c[n]) for n in V.NAMES}},open('deliverable/certs/PINS.json','w'),indent=1,sort_keys=True)
