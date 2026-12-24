import pickle,json,zlib,base64,hashlib,os,sys,glob
def nat(o):
    if isinstance(o,dict):return {str(k):nat(v) for k,v in o.items()}
    if isinstance(o,(list,tuple)):return [nat(v) for v in o]
    return o if isinstance(o,(str,type(None))) else int(o)
C={}
fl={'K3':('cert49.pkl',3),'K4':('cert81.pkl',4),'K5':('cert121.pkl',5),'B25':('cert25.pkl',3)}
for a in ('certT_7_20.pkl','certT_9_25.pkl','certT_2_5.pkl'):
    if os.path.exists(a):fl['TR']=(a,3);break
txt='\nCERTS = {\n'
for n,(f,nc) in fl.items():
    if not os.path.exists(f):continue
    d=nat(pickle.load(open(f,'rb')));d['ncol']=nc;raw=json.dumps(d,separators=(',',':'),sort_keys=True).encode();b=base64.b85encode(zlib.compress(raw,9)).decode()
    txt+="    %r: (%r, (\n"%(n,hashlib.sha256(raw).hexdigest())+''.join('        %r\n'%b[i:i+110] for i in range(0,len(b),110))+'    )),\n';print(n,len(raw),len(b))
txt+='}\n\n\nif __name__ == "__main__":\n    main()\n'
open('../probe_erdos23_neighbors.py','w').write(open('probe_body.py').read()+txt)
