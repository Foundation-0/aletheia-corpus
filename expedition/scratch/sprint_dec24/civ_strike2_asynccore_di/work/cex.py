import sys,json,re
sys.path.insert(0,'.'); import yosys_verify_asynccore as v
t,goal,shows=sys.argv[1],sys.argv[2],sys.argv[3]
nl=json.load(open('netlists/'+t+'.json')); core,(jobs,prob)=v.core_jobs(t,nl)
for _,vl,goals in jobs:
    for k,m,o,e in goals:
        if k.startswith(goal):
            open('../work/%s_%s.v'%(t,goal),'w').write(v.ENC+vl)
            log,_=v.yosys("read_verilog -sv chk.v\nhierarchy\nproc\nflatten -noscopeinfo\nopt_clean\nsat %s %s -prove %s 1 %s\n"%(e,' '.join('-show '+s for s in shows.split(',')),o,m),{'chk.v':v.ENC+vl})
            print(log[log.find('Signal Name'):][:1800]); sys.exit()
