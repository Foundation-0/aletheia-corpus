from pathlib import Path
import json
p=Path('deliverable/data/templates.json')
a=json.loads(p.read_bytes())
t=json.loads(Path('work/parents.json').read_bytes())
for k in ['204-34-10','238-34-12','192-24-11']:a[k]=t[k]
p.write_text('{\n'+',\n'.join(json.dumps(k)+': '+json.dumps(v) for k,v in sorted(a.items()))+'\n}\n')
p=Path('deliverable/src/ceiling.cpp')
s=p.read_text().replace('limit=get(5,18)','limit=get(0,18)').replace('    vector<vector<Edge>>','''    bool hardware = limit==0;
    int capacity[17]{};
    if(hardware) for(int d=8;d<=16;d++)capacity[d]=get(0,C*p);
    vector<vector<Edge>>''')
s=s.replace('        bool ok=false;','''        int k=obj.n-obj.b[0].rank-obj.b[1].rank;
        if(hardware) {
            limit=7;
            while(limit<16 && capacity[limit+1]>=k)++limit;
        }
        bool ok=false;''').replace("            for(auto word:{v,z})", """            if(hardware)cout<<' '<<k;
            for(auto word:{v,z})""")
p.write_text(s)
p=Path('deliverable/src/ceiling.py')
s=p.read_text().replace('range(21,30)]','range(21,30)] + [("984-82-13",p,12) for p in range(21,27)]')
s=s.replace('for key,p,limit in tasks:', '''for key,p,limit in tasks:
        if len(sys.argv)>2 and key!=sys.argv[2]:
            continue''')
p.write_text(s)
