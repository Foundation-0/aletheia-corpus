from crawl import *
import random
extra=set(json.load(open('citations.json'))+json.load(open('links2.json')))
extra={u for u in extra if ' + ' not in u and ' ' not in u and not u.endswith('\\')}
if __name__=='__main__':
 l=sorted(extra)
 random.Random(19).shuffle(l)
 crawl(l,6)
