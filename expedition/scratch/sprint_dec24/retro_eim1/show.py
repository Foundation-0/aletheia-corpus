import re,sys
blocks=re.split(r'(?m)^(?=### L)',open('transcript_eim1_records.txt').read())
D={int(b.split('\n')[0].split()[1][1:]):b for b in blocks if b}
for a in sys.argv[1:]:
    ln,_,n=a.partition(':')
    b=D[int(ln)]
    m=re.search(r'\[content\] (.*?)(?=\n\[thinking\]|\n\[tool_calls\]|\Z)',b,re.S)
    print('@@@',b.split('\n')[0]); print((m.group(1) if m else b)[:int(n or 6000)])
