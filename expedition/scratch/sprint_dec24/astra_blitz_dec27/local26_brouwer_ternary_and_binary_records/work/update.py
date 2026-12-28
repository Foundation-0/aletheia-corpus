from pathlib import Path
p=Path("deliverable/verify/check.py")
s=p.read_text().replace('def dual(q, n, d, w, b, fields):','''def dual(q, n, d, w, b, fields, nested):
    if nested:
        require(len(fields) >= 10)
        A, B, u = map(natural, fields[1:4])
        v = int(fields[4])
        z = natural(fields[5])
        require(str(v)==fields[4] and A > 0 and B > 0)
        fields = [fields[0], "0", *fields[6:]]''')
s=s[:s.index('    # Balance')]+'''    if nested:
        require(r < w)
        p, y = n-r, w-r
        gap = A*y*y - B*p
        require(gap > 0 and z==max(0,(p*u//gap-p)//2+1))
        # On each residue class modulo p, the excess is a quadratic.
        # Locate its integer minimum without a cut-off on parent sizes.
        for residue in range(p):
            q0, rem = divmod(residue*y,p)
            base = A*(p*q0*q0+rem*(2*q0+1))-B*residue**2-u*residue-v
            linear = 2*residue*gap-u*p
            quad = p*gap
            first = max(0,(-linear)//(2*quad))
            for j in (first,first+1):
                require(quad*j*j+linear*j+base>=0)
        total = c*(u*perm(w,r)*size+v*perm(n,r))
    else:
'''+''.join('    '+l for l in s[s.index('    # Balance'):s.index('    tab = orthogonal')].splitlines(True))+s[s.index('    tab = orthogonal'):]
s=s.replace('return c * perm(x, r) + sum','part = perm(x,r)\n        if nested: part *= A*(x-r)-B\n        return c * part + sum')
s=s.replace('if row[6] == "D":','if row[6] in ("D","N"):').replace('dual(q, n, d, w, b, row[7:])','dual(q, n, d, w, b, row[7:],row[6]=="N")')
p.write_text(s)
p=Path("deliverable/verify/check.cpp")
s=p.read_text().replace('check(f[6]=="D" &&','bool nested=f[6]=="N";\n            check((nested || f[6]=="D") &&').replace('int r=small(f[7]), t=small(f[8]), top=w ? w : n;', '''int r=small(f[7]), top=w ? w : n;
            Z A=0, B=0, u=0, v=0;
            if (nested) {
                check(f.size()>=17 && w>r);
                A=number(f[8]); B=number(f[9]); u=number(f[10]); v=number(f[11],true);
                int z=small(f[12]), p=n-r, y=w-r;
                Z g=A*y*y-B*p;
                check(A>0 && B>0 && g>0 && z<=1500 && g*(2*z+p)>=u*p);
                if (z) check(g*(2*z-2+p)<u*p);
                // Exhaust all possible loads, including the finite proof prefix.
                for (int e=0; e<=std::max(m,z+p); ++e) {
                    int j=e*y/p;
                    Z moment=Z(2*j+1)*e*y-Z(j)*(j+1)*p;
                    check(A*moment >= B*e*e+u*e+v);
                }
                f.erase(f.begin()+8,f.begin()+12);
                f[8]="0";
            }
            int t=small(f[8]);''')
s=s.replace('check(used/slots==t);','if (!nested) check(used/slots==t);').replace('if (w==0 && q==2 && m%2)','if (nested) low=c*(u*used+v*slots);\n            if (w==0 && q==2 && m%2)').replace('Z z=product(x,r)*c;', 'Z z=product(x,r)*c;\n                if (nested) z*=A*(x-r)-B;')
p.write_text(s)
