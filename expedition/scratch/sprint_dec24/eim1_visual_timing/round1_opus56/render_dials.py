"""Render Bronze-Dial pages from their exact vectors. usage: python -I -B render_dials.py"""
import json, os, collections
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import to_rgba
HERE=os.path.dirname(os.path.abspath(__file__))
d=json.load(open(os.path.join(HERE,"..","artifacts","bronze_dial_full.json"),encoding="utf8")); L=d["plots"]; P=d["pages"]
def at_xy(at,t):
    if isinstance(at,dict):
        t=at["time"]  # place the light at the page clock
        st=at["steps"]; t=min(max(t,st[0][0]),st[-1][0]); p=st[0]
        for s in st:
            if s[0]<=t: p=s
        return p[1],p[2]
    return at
def col(ink,x,pal):
    if isinstance(ink,str): return to_rgba(pal.get(ink,ink))
    xs=[s[0] for s in ink]; cs=[to_rgba(pal.get(s[1],s[1])) for s in ink]
    if x<=xs[0]: return cs[0]
    for a,b,p,q in zip(xs,xs[1:],cs,cs[1:]):
        if x<=b: f=(x-a)/(b-a); return tuple(u+(v-u)*f for u,v in zip(p,q))
    return cs[-1]
def draw(ax,i,ox,oy,ink,io,pal,t,k):
    n=L[i]; dx,dy=at_xy(n["at"],t); ox+=dx; oy+=dy
    if n["ink"] is not None: ink,io=n["ink"],ox
    c=lambda x: col(ink,x-io,pal)
    if "parts" in n:
        for q in n["parts"]: draw(ax,q,ox,oy,ink,io,pal,t,k)
    elif "writing" in n:
        for j,l in enumerate(n["writing"].split("\n")): ax.text(ox,oy+j+.5,l,color=c(ox),fontsize=k*.62*72/100,family="monospace",va="center")
    else:
        s=[(x+ox,y+oy) for x,y in n["stroke"]]; w=n["thickness"]
        if len(s)==1: ax.scatter([s[0][0]],[s[0][1]],s=(w*k*72/100)**2,color=[c(s[0][0])],lw=0)
        elif isinstance(ink,str): ax.plot(*zip(*s),color=c(0),lw=w*k*72/100,solid_capstyle="round")
        else:
            for a,b in zip(s,s[1:]):
                m=6 if len(s)==2 and abs(a[0]-b[0])>1 else 1
                for j in range(m):
                    p=[a[u]+(b[u]-a[u])*j/m for u in (0,1)]; q=[a[u]+(b[u]-a[u])*(j+1)/m for u in (0,1)]
                    ax.plot([p[0],q[0]],[p[1],q[1]],color=c((p[0]+q[0])/2),lw=w*k*72/100,solid_capstyle="round")
def page(key,out,ax=None,k=44):
    p=P[key]; x0,y0,x1,y1=p["plot"]["bounds"]; W,H=(x1-x0+2)/2,(y1-y0+1); own=ax is None
    if own: f=plt.figure(figsize=(W*k/100,H*k/100),dpi=100,facecolor=p["palette"]["paper"]); ax=f.add_axes([0,0,1,1])
    ax.set_xlim(x0-.5,x1+1.5); ax.set_ylim(y1+.5,y0-.5); ax.axis("off")
    draw(ax,p["plot"]["drawing"],0,0,"body",0,p["palette"],1e9,k)
    if own: f.savefig(out,facecolor=f.get_facecolor()); plt.close(f)
if __name__=="__main__":
    o=os.path.join(HERE,"renders"); os.makedirs(o,exist_ok=True)
    K=["opening","first","imagine","count","story","last","story.ABCDaawaw","story.ABCDaaawaa","story.ABCDaaaawaaaaw","story.ABCDaaaawaaaawr","Aawawawawawawawawr","ABCDawaawaawaawawr","story.ABaawaawaawaawr","story.ABCDawaaaawawaawr"]
    import multiprocessing as mp
    with mp.get_context("fork").Pool(4) as pool: pool.starmap(page,[(q,os.path.join(o,q+".png")) for q in K])
    f,axs=plt.subplots(2,3,figsize=(16,11),dpi=100,facecolor="#231a0c")
    ks=[q for q in K if q.endswith("r") and q in P][:5]
    for ax,q in zip(axs.flat,ks): page(q,None,ax,17); ax.set_title(q+"\n"+P[q]["caption"].split(". ")[0],color="w",fontsize=9)
    ax=axs.flat[5]; page("opening",None,ax,17); ax.set_title("union of all 108 rhythms (arc width ~ #rhythms)",color="w",fontsize=9)
    use=collections.Counter(); seen=set()
    for q,p in P.items():
        if p["title"]=="Rhythm" and p["plot"]["drawing"] not in seen:
            seen.add(p["plot"]["drawing"]); use.update(z for z in L[p["plot"]["drawing"]]["parts"] if z!=426)
    for z,c in use.items():
        s=L[z]["stroke"]
        if len(s)>1: ax.plot([x+13 for x,_ in s],[y+3 for _,y in s],color="#ffe9a0",lw=.4+c/14,alpha=.8)
    f.savefig(os.path.join(o,"contrast_rhythms.png"),facecolor=f.get_facecolor()); print(len(seen),"distinct rhythm drawings",sum(len(L[z]["stroke"])>1 for z in use),"arcs",sum(len(L[z]["stroke"])==1 for z in use),"dots")
