from pathlib import Path
import json,urllib.request as u,urllib.error as e
def probe():
    try:
        key=(Path.home() / "Documents/aletheia/setup/chabi/b10.txt").read_text(encoding="utf-8-sig").strip()
    except Exception as err:
        print(type(err).__name__)
        return
    class Direct(u.HTTPRedirectHandler):
        def redirect_request(self,*args): return None
    op=u.build_opener(Direct)
    def get(path,field=None,cred=None,host='api'):
        try:
            req=u.Request('https://'+host+'.baseten.co/v1/'+path,b'{"scopes":["sandboxes"]}' if path=='token' else None)
            req.add_unredirected_header('Authorization',('Bearer '+(cred or key)) if cred or host=='inference' else 'Api-Key '+key)
            req.add_header('Content-Type','application/json')
            with op.open(req,timeout=12) as r:
                obj=json.load(r)
                if path=='token':
                    val=obj.get('token') or obj.get('access_token')
                    print(path,r.status,bool(val))
                    return val
                rows=obj.get(field)
                print(host,path,r.status,len(rows) if isinstance(rows,list) else 'unknown schema')
        except e.HTTPError as err: print(host,path,err.code)
        except Exception as err: print(host,path,type(err).__name__,type(getattr(err,'reason',None)).__name__)
    get('models','models')
    get('training_projects','training_projects')
    t=get('token')
    if t:
        get('sandboxes/instances','items',t)
        get('sandboxes','items',t)
    get('models','data',host='inference')
if __name__=='__main__': probe()
