from pathlib import Path
from hashlib import sha256
from math import isqrt
import json,re
def sha(path):return sha256(Path(path).read_bytes()).hexdigest()
def rec(n,seq):return dict(enumerate(seq,n))
comp={
 'Marshall':rec(186,[1042,1052,1062,1072,1082,1092,1102,1112,1122,1132,1142,1152,1163,1173,1184,1195,1206,1218,1223,1227,1231,1236,1240,1245]),
 'Bong':rec(186,[1071,1080,1089,1099,1108,1118,1128,1138,1148,1158,1168,1178,1188,1198,1208,1218,1228,1238,1248,1258,1268,1278,1288,1298]),
 'Goedgebeur':rec(186,[1088,1094,1101,1107,1114,1120,1126,1133,1139,1146,1153,1160,1166,1173,1184,1195,1206,1218]),
 'Jacklinge12':{198:1167},
 'Larkin198':{198:1167},'Larkin199':{199:1174},
 'Pullagurla':rec(187,[1095,1102,1108,1115,1122,1130,1137,1144,1152,1160,1168,1177,1185,1193,1200,1207])|rec(204,[1225,1232,1240,1247,1255,1263,1271]),
 'Exoo':{203:1218}
}
comp['House']={}
for obj in json.load(open('deliverable/sources.json'))['sources']['House']['matches']:
 n=obj['n']
 comp['House'][n]=max(comp['House'].get(n,0),obj['m'])
gains={n:(a,b) for n,m,a,b in (map(int,l.split()) for l in open('logs/gains'))}
small=[0,0,1,2,3]+[int(x) for x in re.findall(r'c34_n\d+e(\d+)',Path('refs/anu').read_text())][:36]
def cap(v,d,n):return v*d//2-(v-n)*d+small[v-n]
corpus = {n:(count,existing,add,delete) for n,count,existing,add,delete in (map(int,s.split()) for s in open('logs/nearby'))}
rows=[]
for line in open('logs/cpp'):
 n,m,g,mn,mx,cycles=map(int,line.split())
 vals={k:r[n] for k,r in comp.items() if n in r}
 best=max(vals.values(),default=None)
 masks=list(map(int,open('deliverable/masks.txt').readlines()[n-186].split()))[1:]
 cut=sum(s.bit_count() for s in masks[:11])
 edges=[tuple(map(int,l.split())) for l in open(f'deliverable/graphs/{n}.edges').readlines()[1:]]
 incidence=sum(i<cut<=j for i,j in edges)
 attach=1298+small[n-208] if n>=210 else None
 c226=cap(226,13,n)
 c203=cap(203,12,n) if n<=203 else None
 gap=m-best if best!=None else None
 row=dict(n=n,edges=m,previous=vals,direct_max=best,gain_over_direct=gap,
  bong_with_attachment=attach,induced_cap_226=c226,induced_cap_203=c203,
  best_by_adding_one=corpus.get(n,(0,0,0,0))[2] or None,best_by_deleting_one=corpus.get(n,(0,0,0,0))[3] or None,
  line_vertices=cut,cross_edges=incidence,internal_edges=m-incidence,
  gain_over_best_restriction=gains[n][0],gain_over_fixed_pattern=gains[n][1],
  girth=g,minimum_degree=mn,maximum_degree=mx,pentagons=cycles,sha256=sha(f'deliverable/graphs/{n}.edges'))
 print(n,best,m,gap,m-c226,cut,incidence,m-incidence)
 rows.append(row)
d={'date':'2026-12-27','quantity':'ex(n, {C3,C4}) lower bounds, simple undirected graphs',
'source_keys':'sources.json. Each previous entry is a direct count. The Pullagurla entries include graph files outside Table 10. The last ten direct comparisons are null.',
'other_comparisons':'Attachment identifies one vertex of an extremal graph on n - 208 vertices with one vertex at order 209. The caps are upper bounds only for induced subgraphs of the indicated regular graphs, not attainable values in general. See WHY_PEEL.md.',
'small_exact_source':'AfzalyMcKay, indexed from zero. The first five values follow by acyclicity.',
'archive_check':'Each add or delete field describes the best one-step result at the row order from the adjacent orders in the four Goedgebeur archives and the Pullagurla girth5 archive entries. Null means no input order. Repetitions count as separate files or graph6 lines.',
'archive_input_counts':{n:count for n,(count,*_) in corpus.items() if count},
'small_exact':small,'rows':rows}
Path('deliverable/baselines.json').write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
