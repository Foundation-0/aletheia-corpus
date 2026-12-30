import sys,time; sys.path.insert(0,sys.argv[1]); from interior_solver import *
def chain(Q,a,Ec,n1,n2,tol,kmax=7.,limit=.01):
    t0=time.time(); I=Interior(n1,a,Q,Ec); R=Run(I,tol); o=dict(Q=Q,a=a,Ec=Ec,n=[n1,n2],tol=tol); pk=[0,0,0]; am=[1e99]
    def cb(R,d):
        if R.steps%3==0:
            h,mo,sz,_=I.constraints(d,R.Y); r=max((abs(h)/sz).max(),(abs(mo)/sz).max())
            pk[0]=max(pk[0],abs(h).max()/sz.max(),abs(mo).max()/sz.max())
            if r>pk[1]: pk[1]=r
            if off==0: am[0]=min(am[0],I.area(R.Y))
        return False
    off=0; R.go('phase',0,.99,cb); off=1; R.go('phase',-.01,.4,cb); logs=lambda Y:np.array([Y[2],Y[0]/2,Y[1]-Y[0]/2]); R.remap=False; Y4=logs(R.Y); R.go('phase',.4,.5,cb); Y=R.Y; k=np.array([-Y[5],Y[4]/2,Y[5]-Y[4]/2])/math.sqrt(Ec); x=I.measure(.5,Y); R.go('phase',.5,.6,cb)
    g=logs(R.Y)-Y4; T=math.sqrt(2/3)*math.log(math.tan(.3*math.pi)/math.tan(.2*math.pi)); R.remap=True
    o['bounce2']=dict(sigma2=x['sigma2']/Ec,twist=x['twist'],pole=[float(z) for z in k[:,0]],growth=[float(z) for z in np.exp(g[:,0])],worst=float(abs(g-T*k).max()))
    R.go('phase',.6,.9,cb); o['area_min']=am[0]; o['peak_slice']=pk[0]; o['peak_point']=pk[1]; x=I.measure(-.1,R.Y); o['late']=[dict(k=1.,peak=max(x['ham'],x['mom']),**x)]
    R.finer(n2); R.waves,R.smooth,R.modes,R.every=.3,.12,.2,5; pk[1]=0
    def stop(R,d):
        cb(R,d); return pk[1]>limit or time.time()-t0>600
    last=1.
    for k in (1.5,2,2.5,3,3.5,4,4.5,5,5.5,6,6.5,7):
        if k>kmax or not R.go('late',last*math.log(10),k*math.log(10),stop): break
        last=k; x=I.measure(-10.**-k,R.Y); o['late'].append(dict(k=k,peak=pk[1],**x))
    o['reached']=-R.d; o['steps']=R.steps; o['sec']=time.time()-t0; return o
if __name__=="__main__":
    import json; Q,a,Ec=map(float,sys.argv[2:5]); n1,n2=map(int,sys.argv[5:7]); o=chain(Q,a,Ec,n1,n2,float(sys.argv[7])); json.dump(o,open('prod_%g_%g_%g_%d.json'%(Q,a,Ec,n2),'w'))
    e=o['late'][-1]; print(sys.argv[2:],'%.0fs'%o['sec'],'peak slice %.1e point %.1e'%(o['peak_slice'],o['peak_point']),'Amin %.6f'%o['area_min'],{k:(v if not isinstance(v,list) else [round(z,5) for z in v]) for k,v in o['bounce2'].items()},'last k',e['k'],'peak %.1e'%e['peak'],flush=True)
