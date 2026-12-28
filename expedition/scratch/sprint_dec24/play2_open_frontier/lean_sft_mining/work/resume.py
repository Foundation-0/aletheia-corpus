import runpy
b=runpy.run_path('deliverable/miner/build_init_lean_sft.py')
src=b['sources']()
w=b['WORK']
tables=b['load'](w/'syntax.json')
for m in sorted(src, key=lambda x: ('ClockTable' in x or '.Part' in x, x)):
    if m in tables:continue
    text=src[m]
    if 'theorem ' not in text:
        tables[m]=[]
        continue
    tables[m]=b['inspect_module'](m,text)
    b['save'](w/'syntax.json',tables)
b['save'](b['REC']/'syntax.json',tables)
