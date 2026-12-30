"""claims.py : read cert_u*.json.gz sums printed by the rounding logs -> claims.json; claims.py U=tag ..."""
import sys,re,json,hashlib,shutil,os
H=os.path.dirname(os.path.abspath(__file__));out=[]
for a in sys.argv[1:]:
    U,tag=a.split('=')
    dyn=None
    if ':' in U: dyn,U=U.split(':')
    f=('cert_u%s.json.gz'%U if dyn is None else 'cert_docc_u%s_v%s.json.gz'%(dyn,U)).replace('/','_')
    if tag!='-':
        shutil.copyfile('%s/../cert_%s.json.gz'%(H,tag),'%s/../%s'%(H,f));m=re.search(r'EXACT (-?\d+)/(\d+)',open('%s/log/%s.round'%(H,tag)).read());n,d=m.groups()
    else: n,d='-669497305724815777794505','1208925819614629174706176'
    out.append(dict(U=U,file=f,sha=hashlib.sha256(open(H+'/../'+f,'rb').read()).hexdigest(),num=n,den=d,**({'dyn':dyn} if dyn else {})))
json.dump(out,open(H+'/claims.json','w'))
