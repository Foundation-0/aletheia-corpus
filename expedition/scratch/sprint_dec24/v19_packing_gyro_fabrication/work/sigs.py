import re,sys
for f in sys.argv[1:]:
    print("=====",f.split('/')[-1])
    L=open(f).read().split('\n')
    i=0
    while i<len(L):
        s=L[i]
        if re.match(r'(@\[.*\] )?(private )?(theorem|def|structure|inductive|instance|abbrev|class)\b',s):
            is_t='theorem' in s.split('(')[0]
            j=i; out=[]
            while j<len(L) and L[j].strip()!='':
                out.append(L[j])
                if is_t and (':= by' in L[j] or L[j].rstrip().endswith(':=') or ' := ' in L[j]): break
                j+=1
            print(f"{i+1}: "+' '.join(x.strip() for x in out))
            i=j
        elif s.startswith(('namespace','open','variable','section','end','import')): print(s)
        i+=1
