#!/usr/bin/env python3
"""ASTRA121 exact replay. Python 3.11+ on Linux. Embedded binary AlphaTensor
masks, integer lifts, and detectors. Ternary routines adapted from ASTRA119.
"""

from collections import defaultdict, Counter
from itertools import (
    combinations,
    permutations,
    product,
    chain,
    combinations_with_replacement,
)
from functools import cache
from hashlib import sha256
import multiprocessing as mp
import base64
import zlib
import json
from math import prod


def need(ok, why="failed check"):
    if not ok:
        raise ValueError(why)


def unpack(data):
    return json.loads(zlib.decompress(base64.b85decode(data)))


def xor(L):
    z = 0
    for t in L:
        z ^= t
    return z


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def red(x, B):
    while x:
        a = B.get(x.bit_length())
        if not a:
            break
        x ^= a
    return x


def add(B, x):
    x = red(x, B)
    if x:
        B[x.bit_length()] = x
    return x


def basis(V):
    B = {}
    for x in V:
        add(B, x)
    return B


def col(d, t):
    u, v, w = t
    y = sum(w << (j * d[2]) for j in bits(v))
    return sum(y << (i * d[1] * d[2]) for i in bits(u))


def cols(d, t, mode=None):
    u, v, w = t
    if mode in (0, None):
        y = sum(w << (j * d[2]) for j in bits(v))
        for i in range(d[0]):
            yield y << (i * d[1] * d[2])
    if mode in (1, None):
        y = sum(w << (i * d[1] * d[2]) for i in bits(u))
        for j in range(d[1]):
            yield y << (j * d[2])
    if mode in (2, None):
        y = col(d, (u, v, 1))
        for j in range(d[2]):
            yield y << j


def tangent(d, S):
    return basis(x for t in S for x in cols(d, t))


def planes2(d, T):
    a = b = 0
    for t in T:
        x = col(d, t)
        b ^= a & x
        a ^= x
    return a, b


def det(B, c):
    r = red(c, B)
    if not r:
        return 0
    u = 1 << (r.bit_length() - 1)
    for j, x in sorted(B.items()):
        if (x & u).bit_count() % 2:
            u |= 1 << (j - 1)
    need(
        (u & c).bit_count() % 2
        and all((u & x).bit_count() % 2 == 0 for x in B.values())
    )
    return u


def change(s, j, z):
    return s[:j] + (z,) + s[j + 1 :]


def flip(i, s, t):
    j, k = (i + 1) % 3, (i + 2) % 3
    return change(s, j, s[j] ^ t[j]), change(t, k, s[k] ^ t[k])


def moves(S):
    for i in range(3):
        groups = defaultdict(list)
        for t in S:
            groups[t[i]].append(t)
        for g in groups.values():
            for s, t in permutations(g, 2):
                a, b = flip(i, s, t)
                if all(a) and all(b):
                    yield i, s, t, a, b


def law(d, i, s, t):
    j, k = (i + 1) % 3, (i + 2) % 3
    need(s[i] == t[i])
    a, b = flip(i, s, t)
    h = change(s, j, t[j])
    # Exact signed equality checked by integer multiplicities in the small tests.
    return (
        col(d, h)
        ^ col(d, change(s, j, s[j] & t[j]))
        ^ col(d, change(t, k, s[k] & t[k]))
    )


def small():
    d = 2, 2, 3
    cases = Counter()
    for u, v, w, x, y in product(
        range(1, 4), range(1, 4), range(1, 8), range(1, 4), range(1, 8)
    ):
        s, t = (u, v, w), (u, x, y)
        a, b = flip(0, s, t)
        h = (u, x, w)
        ll = [a, b, (u, v & x, w), (u, v & x, w), (u, x, w & y), (u, x, w & y)]
        rr = [s, t, h, h]
        need(
            Counter(j for z in ll for j in bits(col(d, z)))
            == Counter(j for z in rr for j in bits(col(d, z)))
        )
        need(planes2(d, [s, t])[1] ^ planes2(d, [a, b])[1] == law(d, 0, s, t))
        if not all(a + b):
            continue
        U, V = tangent(d, [s, t]), tangent(d, [a, b])
        for B, pair, other in [(U, (a, b), V), (V, (s, t), U)]:
            need(not red(law(d, 0, s, t), B))
            Q = B.copy()
            for z in cols(d, h, 0):
                add(Q, z)
            need(all(not red(z, Q) for z in other.values()))
        r = bool(red(planes2(d, [s, t])[1], U))
        need(r == bool(red(planes2(d, [a, b])[1], V)))
        cases[r] += 1
    s, t, g = (3, 3, 1), (3, 1, 3), (1, 3, 5)
    a, b = flip(0, s, t)
    for S in [[s, t, g], [a, b, g]]:
        m, c = planes2(d, S)
        B = tangent(d, S)
        D = det(B, c)
        print("bit target", S, m, c, len(B), D)
        need((len(B), D) == ((11, 4095) if s in S else (12, 0)))
    # A canonical pair can also stay obstructed.
    d = 1, 3, 3
    for S in [[(1, 3, 3), (1, 5, 5)], flip(0, (1, 3, 3), (1, 5, 5))]:
        need(red(planes2(d, S)[1], tangent(d, S)))
    # Arbitrary target E111+E122+2*(E211+E221) (indices one-based).
    d = 2, 2, 2
    s, t = (1, 1, 1), (1, 2, 2)
    U, V = tangent(d, [s, t]), tangent(d, flip(0, s, t))
    z = col(d, (2, 3, 1))
    need(red(z, U) and not red(z, V))
    print("ordered nondegenerate pairs", sorted(cases.items()))


def target(tag):
    m, n, k = map(int, tag)
    d = m * n, n * k, k * m
    return d, sum(
        1 << (((i * n + j) * d[1] + j * k + h) * d[2] + h * m + i)
        for i, j, h in product(range(m), range(n), range(k))
    )


def integer(d, M, W):
    a, b, c = d
    E = [0] * (a * b * c)
    for t in W:
        need(tuple(map(len, t)) == d)
        for (i, x), (j, y), (k, z) in product(
            *[[(h, x) for h, x in enumerate(g) if x] for g in t]
        ):
            E[(i * b + j) * c + k] += x * y * z
    for j in bits(M):
        E[j] -= 1
    need(all(x % 4 == 0 and x % 8 == 0 and x % 16 == 0 and x == 0 for x in E))


def parity(W):
    return tuple(
        tuple(sum((a % 2) << j for j, a in enumerate(g)) for g in t) for t in W
    )


def signed(d, M, T, C):
    V = [x for t in T for x in cols(d, t)]
    B = {}
    mask = [(v >> j) & 1 for t in T for i, v in enumerate(t) for j in range(d[i])]
    for i, (x, b) in enumerate(zip(V, mask)):
        if not b:
            continue
        y = 1 << i
        while x:
            j = x.bit_length()
            if j not in B:
                B[j] = x, y
                break
            a, z = B[j]
            x ^= a
            y ^= z
    y = 0
    while C:
        a, z = B[C.bit_length()]
        C ^= a
        y ^= z
    it = iter([b - 2 * (y >> i & 1) for i, b in enumerate(mask)])
    integer(d, M, [[[next(it) for _ in range(n)] for n in d] for t in T])


def audit(tag, T):
    d, M = target(tag)
    need(all(0 < x < (1 << n) for t in T for n, x in zip(d, t)))
    m, C = planes2(d, T)
    need(m == M)
    if tag not in DET:
        signed(d, M, T, C)
        return
    need(not list(reductions(T)))
    B = tangent(d, T)
    D = sum(1 << i for i in DET[tag])
    need(D.bit_length() <= prod(d) and (D & C).bit_count() % 2)
    rows = {i: 0 for i in bits(D)}
    for j, z in enumerate(x for t in T for x in cols(d, t)):
        need((z & D).bit_count() % 2 == 0)
        for i in bits(z & D):
            rows[i] |= 1 << j
    need(len(basis(rows.values())) == D.bit_count() - 1)
    ranks = []
    for k, n in enumerate(d):
        X = [0] * n
        for i in bits(D):
            q, r = divmod(i, d[2])
            p, q = divmod(q, d[1])
            X[(p, q, r)[k]] |= 1 << ((q * d[2] + r, p * d[2] + r, p * d[1] + q)[k])
        ranks.append(len(basis(X)))
    print(tag, len(T), C.bit_count(), len(B), "circuit", D.bit_count(), ranks)
    need(len(B) == {"444": 2117, "445": 3269, "555": 6836}[tag])
    return d, M, C, B


# Packed F2 masks in archive order.
DATA = unpack(
    b"c-n1RS*|2Gj=W2M`-gT>eU(C<q%n6NTPQ^~(5OVc2oHCOtI<gLfBw~4``5q!`KPu||NeacjIYj*AKJ%{_)zhe|M>C4fBcJEK3yoE"
    b"{{8v$VXe-!2A=C&AijoA`p|KAXz~8>Z~yAb#mjfR<X6K>;?w@x_BNG^>*BzDOE>n#Pug)v`to%MxQnF5%5CP-t>Ajs0+1@o|59P_"
    b"c0AQ`!}hJAg`#|`SpO4PUc$BSte>H%N8VB=uAjW84qQ0RGR`YwPg%w{&%iGJTuZ|bEhJmq&6}2+DY+D<gCNKFS;jjLn5*_GL)YG}"
    b"Nb;XQLXq{&R{qO#kYWd}UbRjJK>H@X?rSVsbLDz=8kOpDHNU4d;Jh}6S3X~d%lS}GnXPHZM`|=_obDilr&n{l^cN<$QoqK~nManG"
    b"{M=xb0#$ee4CTne6I^^@xrwzLNgbaYl3fAP)1I<E79Wj<x(4Tt__e<TXmzh|O^LLIMXI<DG2m#Ph_~yz@yV_b6cO-Kdm;iPnQhds"
    b"iRddY@*)<(4Q+mGyaoGp>s0BYVUt0Zm2t9c)sq&)U9_DQR<!vB2|g94Yud)NY-zbcQ=me_vupyXW4q#GYN`0!Po6IMSGBsc_SCV^"
    b"P1R-@NK9wjK%CAP3@KXx;j7s9Q;zaxz4!R`)u<#)K)Anx5-v`pz)p4?TwP;~_`;T_wFjc4E3WDIf*;Q|ATdFtD<8s-+iS=uqbOZy"
    b"#G$Cc?e!)_oea_qZ&*Y|i;@!?u3q3w!<(c`x8we(xuF(XJ#I9ug6KFI7lWy>*Y#*69Kn69Xsa^mfRM#D6vOwb>yUS!29QflM<?1T"
    b"q?mvBWys~swp}w(kXJTb#eRcZA4LMLmq{7*+a7YwP?QwmNP<w^0?@8l1^%@fE8Q8JF^u1|1hbK*Z{1q(u5X6zYe<AmY+<WSm3Qg="
    b"CTgX9O0U>@tzWt+K8M^4p=aD2qt_jPG2x|I%1P(~*6cP2a4jOW)eY<G&%~9LXr;dGoYJxo)NWT9nP}KPk)jfrfmVhwiLth6LYE<I"
    b"<p?2GT}Z~IH~}R94|?9XE1^pUh+~qGI_aa9p$mz2Gb%w+MvEaDShf~DA47;mW7SPD^>xyiK&7lCwR9&Y6q0)!-H59-ff89H5--m-"
    b"22yS*Fzffi2o(n?vgOY?oiBj$TlwfNIX8D!K+-Uwn!`Uk;}EGEu}UIwW4zW`t8>r!No&+Wu#nw4ZB`GXK%m*7BERnlM=9;-lw!2-"
    b"uho;by%W-wLZJiHVCHYh%7e8*&?+|2k8o{AbIK8bv5oUA9BJVzOkRmUm;vzPMDTEp(-^k1EdEty^dmlmn{G%f=4w&{k_Y%@?v+Vq"
    b"xJ0TqIe^8Y29RYWvg|D(@e8F@Jn!dRiO>!bb738Vl{2DOGMBw~gYKscJ>;EtY?pB&910Vdmzm0D$%Y-h<Pp>z`-dCgE-KVZ%{WG&"
    b"(?YbJcOtim1f*W0+_bRvmEo=5dmqj?gt7Ko76hOhKXMd;>TV)}@`l3XlHI0?wg6;)E}zKPy-`?`I&2p|JZxkkaUoQxGB9JL2>$lW"
    b"X6Og{DgPFw!&DC8>iXiBFg;d=_~;`|Ez*R1Y)ZTM9w8N%TM0=j7XVY&FkrfoX^0US;g^Z^RFG+v&%}(RgF4$DDqSRbQ=XzZln3pa"
    b"p(MM2ZKmUTZGcA>SE^xEQj<=4sg)S@1mnb95e%e!Ngn}43Hh=NRXB=4leB{Gs1{+P^|*YX=>fPmlK3kzF52UPPx{JMs)*ylJp<Q<"
    b"6y!1>RFXoadCP;e^@*g;WR7<&++jpSQ6SAvPlXH2(9?`kO4sdl<x?-NAKUz^&SA>Yrpmh=;M#_Vx2=3oFfySk5{BUKN{W0s3BdHy"
    b"VU3;nb;AJ{AqU*FrbA56fg)C!{suX~#RTNAO_}!BU?0UuK`uRVf^VywBxb>i&rIWYq{lFG%Pxwy3UmOGV>|8z9jqe2+bAcAO>-db"
    b"PigdQtVIm^EX_Myr0Ft7kx_J;z3j^cw;=$KK%N~5M6T`!7-I7e2Fh4bGh*qt5T{#NFB<eDK^ldR>?Z0RhNhciBa-=D5Mnl3=emS%"
    b"(X}8KH=qI>r4Vlwq~C;9ICgW@`B}QIfVgDR^$5~R!NPifSkhX}r%1?}L+zNAK!`<te&e1j1O%Ew_iR-p)sj`QCICV#VVJ6nPJWmg"
    b"(o@u_&P!crQ}TR0yDvfQ`8#W=Yo?6Oo(RNkCudTo;2L0;-HV-$gh9aLyW~e45@DO2f?9+aS5lyoGlmd>Wh;i{(8I5)M1(19)?Jg2"
    b"+BM^fQZzLXVQyDkBSg_6PNA<?F~(o(>}CZd20xl=01QP~6jfw_EIW^|oIX`xS=%lbL>Uo03V0w|&N^x}d1lozB8D28G+uE<b63;Y"
    b"L*3qds;`a^{dT;#gX6@7TsT}5U=z@(p%N|SQO#Dr-Xy^}<#>H6HE%1xNE}(O*pnWFWy&nnT62kA$VF;kYomD{4h&{~x5t+wg8A<*"
    b"v>0B*Q?PAATR7D#x-mYLb)_WO7d*NT)TFZ8i8a;yAA<AoV~`aUr#@g(yUM-*25!xjVwzeaS#I$p^PJ;`I$efBt^rdf9RR;)eY+LB"
    b"%KU>tT6=PE)`GY(6u~+Qi>uhzsSXe(+c^#?s(Qzah@>k?rn$Z7wD{VLm!3NoYr3GvCBZDKm@Vs4Gm$1jtz~_Jse~5hyJ8Jity`|6"
    b"JcJ;G=iKOAI!>fjNU}0yqZ#8!3x*JLzufKJE+ZZuR}7KIe!Dy_nCtG9qY=7ioLAJ@$f60k^j%1Qsmm22hFfrj{OupW$$x_l5?hp`"
    b"Eo3@9aUI4YqZ+17oYl<2=HJ8~Jf?y>w-klSa6WcsS4Glvs5N#EC`of)6;)2_QZ5ds+t{WY!)dw%6UIld8I5E<#&*dNOLW(8j<qCv"
    b"9Kb+IvLt4lw0JVQi8eIi8J`xofluK}w!HnEmsDkuW=Va7bakhe%u%Bz)<WM6o>E<fJy@NwO~$(~>!Fw#gKnw~4MApP-abNL%{z%;"
    b"HPDDwwTisNJRE1LaE(ia8NHl`%@<MlekULTUN%TTy*)Im@nC^-g&Bq#k{ABm7co|pmm?+EfqmyCmdXNbMk|yzQ)&fnIi9o4SGt=^"
    b"Ib;7|(_-Romx59?G<)t9LX#6<!V=@tB|<1PE!xWLjj;jbBFpGgca3s0BZ&(Tucwwf2U>95*+jc>!Jjl@tI^Nqcc6Xm!<F2w=$ecM"
    b"C{4O%|6BvK7R&*EV*YwM+^fQef~B#_HJLhR<Xh8-%rM?m`WJD&no|Om_OI1Vrkrj1xkO%At)Y=0V&@BcoF8Lg5ZvBA3vrFVWW=-8"
    b"GYX1uASuycm@thbgvnK!0?kY|hKHDLM3{VIoAZ)(qX;GYI7z(4OjMuLg3*Ozy!rw>VD(8Yh)>AJl4CX1Tmr6XZQtw<4I0=T%vfkD"
    b"0<Dg<!S!qt+yn(JtM$9_iUnlJN<<8|)ykB1i)uff1-tbsx+ZGKvW&O{5RXd^hw^ZomYp6#pGZzgT2A<IA5{fy5nLWs6|sYM6r*^0"
    b"B+7&~11fJ-+9j!dO(1jz34kv!|GP(w<HQ}1N@3tnHq9Pvvc7w;e)xc4t<Pof$uTJMs$N>$iJ3soZT_d($}8<?VWvijNIDa}aR!ev"
    b"lrlX`=0#RL-tyQ9jQ~ZPanGhU>s!ky(LFaxoa_2w1(~;^^5R5GEV~{1CULoaty&h@R_zq)MPp~saoe5USbDg@Q<xrF1&FE^R)Z@V"
    b"vZ>K_GPpG6Fbtr(!d01W+ZRYe5+gQt$<i0(OSmGnyN3^1`#oxT_R~}wIC)%MJ(=XyO+GX3)Md;HmbBhTj)A;My4q`>$&%T#wCP3&"
    b"#HZ_=E32VO9)aiB!fBYX0Y|#%p}Cvhlt1FR-c#5MTVUvmbN4P<X9Fd{&dHztf1Rgk1fGuxIx_Pj{M7_bNXU^F2?kBqHmZ=Wp)`IT"
    b"T6vf)PpV^LPMGbjqp3u<fjyctBv=GZ>T6Rrf|y2**|8BgW2@QNxldz^;6{m$xHdQU>R<@9+@{yyh7>Ic7^pSF=XOy%*5KUGy<$}-"
    b"Ni@RZ`%IrFaKtiuA?@(I*>@t!QBOilS?Mi~z(Wfo1S$}$Px60H7)i&Mhn&+^La$5(h)+51KxNDHM-0Eth-kZXjzKDSuXSiOazEE-"
    b"HJtTM7l4fxuVj})_{&|^Wnc5K0oD>Edn~hj=IlJlm@K5?<SGSnDKsrPxL4ILRl|uVhnxx)(j5vM01~i!_6*#g*$i*yISo7HB+rfg"
    b"5crm;MzTDZADF5bj7wpVuYEpsP`m2hc}kA&>`e89zq36RhFj0mE*JIpV8{&lrDv#4PN&tXkhTeC%)n)N{+#j-9#DwBtBx>#i;@Ff"
    b"k7D=wmZut;T%4_zPyNT%8RsRg8o^U6(Xyj+9^Su%8ngQhNIANeA^?Ek6HFhOXmNl7(sHZBSI=0Bx(%O7(06R$K!1kgB9=#`&GUYC"
    b"Y+xIGdlYPDSV_uL%zF?5Iyf~ay_0F6jv8silpB0gy#Zew5olBt?SP~z<B=zXjHkWKe8i+Yqf@R&=-s+f6OS0WSs_=a=gLJA6n7P&"
    b"=-GEsGM<%^5x>x>WAPLUJZ$7^73>4Z`EG}gbym}9*p;KzOs{#-P24+pmV^gK0#14vj@g>LGI7`)48mSX8AzRYs1Vt8-t5(x1|9}B"
    b"mN);_AuNZic`#G5IuZ~`-F4@g=>ep#4<&p(3L{?tPM>+ytbOr)yT2W#K#O5=Z_*650+EsS_42M!*?^#yPuA?b*!I+fjvk6vuNKl#"
    b"qtX&<{>s?$3l;94J|Bdsl`Qa3@#w9qu5&CrGyMCwLn3q%JVGUy?Avn$vUc5bHJ1_6137T7-}OaW2R*&4B5NvO5ZD}zXL|`UGo_>^"
    b"OY#;Qfp*Zr&7{g}UnI|`Y;Ow7!t_@yCp7W!39<DXGE#ipSR&I};dRt+Afh;qe$Q)+d`9#~#e0A9jeW1?cx0kH64P&viSC~MdU$2S"
    b"(pwU}-fN7#`E5V6&k>KFXU`gsX&5b$IWv>NY39LLl8p)1EHkj?Ss9Ox5PRrTO`^gI{$>vg@U%U8QYE<}dWAbQ<%EpJ<zVX$Eqn$("
    b"piMlxa+0h5g2I;{Z9OPqki(NaS{q<K=ba#G?!`M@O4d?8GBht6>0RVBi$C)-j7CjW7>UI9I~Y%Wa&wni24gH&P<rxIw>ZqpWdkzV"
    b"DEK%)`Sw@vw);j!DLJ)ef4o>o&~ctD)tbpqHm>EVsrif!CrhY0`qVm_WKMAL6eAZlUDL!ayBY+;Za*M0VB(v*Q*<%lKfmDQaWik@"
    b"99MeYe*HDHGN;=ty{G_u(vikv0>Q?FJGchrbenmka-vc#w0G%RgRfJ(I%jfGb{R?T?ugG!()~Xpr{%2Hv+Git$UtBBtqK;NK(9`w"
    b"gUacfkNN`g@S+2VnNpx+!yTO`mZSlyp^)qpztG?r#mu16U8nwz?Xmjd`yhIH=XpO*Vdi4Z`cQW{F|k;IE-mMg)`#Tv{Uid<<_n46"
    b"atZ^>hXy2bRv|*pbRazd5UZf!P%i<j819lfSp0gg*C;Kg=f9-8p7L_?Q}|*}@%SE+xRmqAXfo}xH{l%g#Qy8}qryFU35Lfg9^b0|"
    b"@}+`zIS(K-_+wjjiIvX`=%{rAj&k|2RmYp16*lSFxGkq<S=wQavUc}u6hyG>JmCpEpphxWZtFN3SNF@8hRx#rxq>BBT070yvJuiw"
    b"GERhcd9Nk#2fu)1J_hv3^LZ6PbPX%nI@itteU5zgCd8L)H~q_*Yy7sIbMI`$;0GOJ$jVG;O)ke9$RPn$_bO>n%~QKpcCAB={cR1l"
    b"aExd;IHmXODjG+NSdFh@Uip-@uw7_E$41u31#nhdz~s<z!hqL&e3N5dwon==tURKq8{sWvg_wzwjw!e)$eNDd;?RKGr!$o`{n-lS"
    b"f{lSQLa+Pi=l~X|`8JpmCGOFrGq}x53xKsEOt(AEuE5sXKL(4mqvY{B(NRq5koc0=4%a(YGG&Z`nO56ijHb5fz=Rr@6WuM`@<^lG"
    b"3x>{5nVUUd;;D?C?g$1^g&(`qQ(Ondbk$!$WDam*Y?<bBbd#GS=T=*d?X_qfXxE*lFdYkEp6m1M@7x+$Joulp98Zi<pwaK~nCRqD"
    b"vk%X<Nc26?c}uuo05=c=yA0cgNQ{XeHlI9IfKN-Fw@*@?3tEL%V<mBfRPvd8zvf*xjlTKG44NK+0*lqOryIGRk1i0ToUbS+@ZWhj"
    b"*hr~&`)RrUJ8tHmKmYgtbcqFB"
)

DET = {
    "444": [
        55,
        77,
        118,
        133,
        134,
        153,
        589,
        629,
        633,
        695,
        1382,
        1399,
        1463,
        1493,
        1494,
        1495,
        1510,
        1533,
        1534,
        1535,
        1685,
        1717,
        1719,
        1721,
        1725,
        1765,
        1769,
        1770,
        1773,
        1789,
        1790,
        1813,
        1817,
        1821,
        1829,
        1845,
        1849,
        1853,
        1894,
        2005,
        2022,
        2037,
        2041,
        2045,
        2089,
        2109,
        2117,
        2121,
        2183,
        2297,
        2357,
        2361,
        2407,
        2422,
        2423,
        2487,
        2517,
        2518,
        2519,
        2521,
        2549,
        2550,
        2554,
        2557,
        2558,
        2559,
        2657,
        2709,
        2710,
        2711,
        2713,
        2727,
        2731,
        2741,
        2742,
        2743,
        2745,
        2749,
        2750,
        2789,
        2790,
        2793,
        2794,
        2796,
        2798,
        2813,
        2814,
        2838,
        2842,
        2846,
        2858,
        2919,
        2966,
        2974,
        2998,
        2999,
        3006,
        3029,
        3030,
        3031,
        3033,
        3049,
        3051,
        3061,
        3065,
        3070,
        3101,
        3129,
        3293,
        3313,
        3447,
        3575,
        3579,
        3681,
        3689,
        3709,
        3758,
        3769,
        3771,
        3822,
        3869,
        3879,
        3883,
        3895,
        3899,
        3903,
        3922,
        3925,
        3926,
        3928,
        3930,
        3940,
        3941,
        3946,
        3965,
        3991,
        3993,
        3994,
        3999,
        4014,
        4023,
        4025,
        4026,
        4031,
        4061,
        4078,
        4087,
        4091,
    ],
    "445": [
        24,
        25,
        26,
        65,
        73,
        84,
        86,
        93,
        96,
        98,
        112,
        124,
        126,
        132,
        196,
        198,
        224,
        227,
        228,
        274,
        275,
        285,
        293,
        296,
        298,
        374,
        390,
        398,
        484,
        485,
        490,
        550,
        570,
        574,
        584,
        585,
        624,
        625,
        626,
        673,
        675,
        682,
        686,
        688,
        696,
        698,
        699,
        726,
        774,
        786,
        812,
        832,
        872,
        884,
        893,
        896,
        934,
        1024,
        1025,
        1026,
        1034,
        1073,
        1074,
        1086,
        1090,
        1093,
        1096,
        1184,
        1186,
        1187,
        1246,
        1276,
        1292,
        1306,
        1358,
        1386,
        1534,
        1550,
        1565,
        1570,
        1585,
        1590,
        1598,
        1676,
        1772,
        1796,
        1825,
        1829,
        1837,
        1876,
        1897,
        2085,
        2090,
        2134,
        2185,
        2190,
        2385,
        2406,
        2413,
        2432,
        2433,
        2435,
        2476,
        2485,
        2489,
        2638,
        2676,
        2685,
        2690,
        2738,
        2774,
        2798,
        2805,
        2877,
        2905,
        2907,
        3034,
        3038,
        3134,
        3138,
        3226,
        3286,
        3298,
        3314,
        3326,
        3334,
        3398,
        3438,
        3764,
        3864,
        3986,
        4072,
        4074,
        4075,
        4088,
        4090,
        4096,
        4098,
        4099,
        4164,
        4226,
        4264,
        4286,
        4298,
        4304,
        4305,
        4307,
        4308,
        4370,
        4385,
        4386,
        4390,
        4391,
        4406,
        4492,
        4494,
        4506,
        4507,
        4508,
        4986,
        5290,
        5334,
        5385,
        5390,
        5424,
        5426,
        5427,
        5472,
        5491,
        5498,
        5499,
        5885,
        5890,
        5971,
        5974,
        5991,
        5998,
        6044,
        6045,
        6184,
        6334,
    ],
    "555": [
        58,
        107,
        182,
        287,
        357,
        443,
        927,
        977,
        1555,
        1562,
        1617,
        1622,
        1626,
        1627,
        1649,
        1657,
        1689,
        1711,
        1716,
        1749,
        1933,
        1946,
        2155,
        2156,
        2159,
        2169,
        2172,
        2174,
        2189,
        2230,
        2232,
        2234,
        2240,
        2245,
        2246,
        2305,
        2317,
        2320,
        2322,
        2415,
        2424,
        2445,
        2447,
        2448,
        2449,
        2557,
        2558,
        2562,
        2592,
        2842,
        2862,
        2872,
        2876,
        2877,
        2887,
        2936,
        2947,
        2949,
        2982,
        2992,
        2997,
        3058,
        3062,
        3067,
        3070,
        3072,
        3107,
        3117,
        3122,
        3184,
        3234,
        3241,
        3244,
        3442,
        3457,
        3667,
        3692,
        3709,
        4472,
        4684,
        4742,
        4751,
        4752,
        4762,
        4811,
        4812,
        4816,
        4862,
        5541,
        5546,
        5707,
        5722,
        5741,
        5742,
        5744,
        5934,
        6234,
        6241,
        6242,
        6244,
        6305,
        6309,
        6359,
        6606,
        6607,
        6609,
        6680,
        7404,
        7479,
        7809,
        7856,
        7869,
        7876,
        7877,
        7899,
        7906,
        7907,
        7909,
        7932,
        7939,
        7945,
        7947,
        7981,
        7984,
        7994,
        8034,
        8045,
        8124,
        8180,
        8184,
        8407,
        8481,
        8482,
        8492,
        8494,
        8497,
        8532,
        8555,
        8606,
        8607,
        8609,
        8617,
        8619,
        8622,
        8867,
        8881,
        8931,
        8956,
        9047,
        9049,
        9179,
        9182,
        9189,
        9197,
        9249,
        9282,
        9357,
        9367,
        9372,
        9695,
        9744,
        9831,
        9834,
        9919,
        9939,
        9969,
        10131,
        10352,
        10881,
        11073,
        12006,
        12172,
        12607,
        12619,
        12859,
        13082,
        13256,
        13306,
        13331,
        13782,
        13872,
        14006,
        14057,
        14059,
        14092,
        14117,
        14122,
        14157,
        14159,
        14166,
        14181,
        14182,
        14184,
        14186,
        14187,
        14189,
        14192,
        14194,
        14206,
        14216,
        14317,
        14630,
        14680,
        14782,
        14784,
        14792,
        14806,
        14807,
        14809,
        14820,
        14824,
        14831,
        14842,
        14859,
        14867,
        14869,
        14874,
        14924,
        14945,
        14949,
        15299,
        15432,
        15434,
        15442,
        15445,
        15449,
        15532,
        15534,
        15542,
        15570,
        15574,
        15607,
        15609,
        15622,
        15624,
    ],
}
# Each entry is a 63-term integer scheme in gl445 enumeration order.
LIFTS = unpack(
    b"c-rmV3$o)Tw+7G&nJS^_r0)Euar1Zj*p>tcB=qp{s#KCrw{x&w2(k2S{`u#he}+fyuMq$Dum5|@J`!{P!}F7I_UZ8R8)5wU-T(Xd"
    b"!~eWK6JoyY`22a<mJ{Fd&ksoc50j>cV$<RI&Hnx7|NTc;{>(pLaPb9(mi8w<HL>6S?zpDLLri^>S?lTJp8R>qjZ1toPFtV19190B"
    b"rVnF?RiDj#@aJrcrH?$fI+o6|pFc}|&CLHcZF+J3#Gfs!XgqhS=P$_Du`ciN_jXfz{J%es*@L}yj?XUh<z9UKeyrN$?BR~dv+Q|z"
    b"LT*c1n;x<)XD)`<Hjit4S>c+VY;*3Kj?;Y|@<*?&>Dt~TE-sew?@!Jj=2E+{^889)q+7125VKeHpO!<c_<^x-dwIV*{rllKziBOQ"
    b"n2Xk9e&ZL{RrWNmYWn93zfSN%AG&CLa=vbCK2B~Qbz459+8%Ok|82gm@ysA#-g@n5C3`qy;Y^=?gSVgezl|9uo3+^Zzn{(weE$7w"
    b"eB1VC`->hmf5y#59<gw(#lp}cz2%ePU~!Ptw%OsQgPLu3cF%{J_TTqY@e9P+&7#!)>l<h95@X`>%XElw(kU&k_R<yqr*Dsw8+hrs"
    b"$NBv@-OnwXjw^>gcZ#f^a?gVlvv<;AGVWjO_2T`!cq^UW336LK?_+Z9rMCL*TnvkG`TOndZP=6<$FH33^A5H&+?bDH7Uz2M63K3Q"
    b"m<}ygw|%~&UL*AR3Gy1R7Wez4bIjj^7XS04Z%zGsESx}bF+eGt=fyo9XQTeOzRTCn^N>77^Btc0)Oz2R9>=V1dAeiEotXcACjZPm"
    b"eMI{6GwZtcx+n0qk?`Z6zY`PV?2rF^|LNahOf(+Lqm#^4{<CGJsfW~sR(il3svbU?dYGSYve@oLe^qGtz57o+yDl%FbO$q^<%y+%"
    b"bN$6u7>(yo_V??t@T8d@HP2fde@>LiKgJzr`jBk<b?LwE%Fo_EzR%FTZTn&-Dy)qTa<e%N(_)jS#1IQx6pPbGjfZ^Ny@cF-rDjXw"
    b"v}>z5K(qZ_@#r&7Zp}4gh!E2!@~iO>6PN9<epiW^6K?v5SiGaoZ=fyBmnIowcIqcHgh}uCwX<wFA@LgD7Um<`4tcD7ET6X@=D%1B"
    b"V%E2M?U_6#x4QUzQZsM3zI(EL_;jO-^KJQESUxbh$)?F~WS_><+q{A{D|2&y8y;7NOL6iTy8MA*{$v`PW(Di!7~A%B#gSecAjahB"
    b"6_02*_Z+r9NQxEbc6o2N4A6$;{jIItZ4V<MG5OJOQoJ4jw~vSSw7YF|of}N7KPCQY7&#+n<cyq=Gjc}G$Qd~!XXK2Wku!2e&d3=#"
    b"BWL7{oRKqfM$X6?IU{G}{Kg-%tMU-~P4#!DU^jDS&dixPGiT<^oS8FoX3or+IWuSG%$%7sb7s!WnK?6O=FFU#GjnFn%$Yee=L5_+"
    b"#P{LXMd&;n-!OEB&c73#6JxG-a}Hb3xraHwlQVJtXmJj)%3i}3aV~@N9RC)No$+Ui>>6+mYvLS`GjjeWa$XVVdT@@b)6+4@52tE#"
    b"zUh71ytw{0G{04wW8rO}N!zm-pIqDTQ(0@<-ZD_h-`_sfo9nqb@aE6=<`5srw`)q`JRb<0D$e06$@zT*bO<?zuI8NH^4w$4<YnMk"
    b"v-v3$3MHfc+58%ZjH^n}lb*w>J%=mt`BHlh@cAfw4%12H560(48Vd1|=jV5ty2hWw_W|^4r}r1=(2=0a4Zq*A?nuz#B!iBH{eG@N"
    b"hY~`^`3O6CV~xeP@-_nWVkR?gdn-O{Bk0iGperBN+YGw!)DpHSbodyC4zaSUiisie9wqE4-~fEXjOTBz^IhM6#>6x^gJ#eSnn5#Y"
    b"2F;)uG=pZ)44OeRXa>!o88m}t&<vVEGiV0QpcyoSX3z|pK{M#uvEo-0{)W&H8bU*82o0ejG=zrG5E?>5Xb26VAvA=B&=49zLud#M"
    b"p&>MchR_fiLPKZ>eFj2*OC@j$O`$0?g{IIHnnF`(3QeIYG=-+n6q-U)XbMfCDKv$q&=i_NQ)miJp(*rL3LTq!sy!>`B51X^PXOrp"
    b"p)r64&;S}h184vZpaC?12G9T+Km%w14WI!ufCkV28bAYR01co4G=K)s02)98=#4=5C55;NG=V121e!n-XaY^32{eHw&;*)56KDcW"
    b"pb0dACeQ?$Koe*JO`r)hfhN!dnm`{c(BD&q8$o{`L2ni4<)h!cYl*W*-?9U55$I4$&?WnR^XHg(1ijFoD_f6U&$ALg&jv^P__;}+"
    b"OZXhup3P=wSqnagvOd2(t}h<7{~r8`#`oy++GdAEf4v-~hf@GLv@&o%fDX43=uqdeM+kK2LD2JApP#J`FNIF-@Nh4O4l58H_DS??"
    b"wtBkLVtzFK>{seMHa{0yz~Imkqr>u1ee+kCf^_XSm|r#(A{{D7Iy+Z%GDzniy~fD~hf0-QwdmAaFpu&<&$hmUqeGq~$N5xW!-m&t"
    b"biIX7XFN)+S5x%+&2(-4echqMPKf?HahQ0?FVwkcva4I*SX?{o<)K+0imp55Ize=7*4XA<UMbOaXM0zMPTsi+n;sV%SKRbfg^tTz"
    b"u+EX6Ptc1i`A~okIf1SM=x_&tt^w%t{JCn{XBR%#*>fvB*B<ho_?&ns&o^Bw&t-Vd-W>19&S`b7JIQvP;AL`tAEp1Ga~NO0WX_*z"
    b"&NbtQRdJ5{uI?_{oC=%p=0%sc4wj+Dn`7lglX^Pc%QfFD-Nd;l&Oz1f?G5Li{#M@#+`pjtmRE)Lyu#70&2iVIN1JIgZKln%nKsjA"
    b"+Dw~iGi|2Lw3#;3X4*`fX)|r6&9s>|(`MRCn`tv`{!(rJk`mjv88_o*+>D!XGj7JsxEVL&X55UMaWihl&A1si<7V89n{hL4#?81H"
    b"H{)j9jGOy%^S9K~=FPl$w>J-;=*`2G+&p}YHkYwEzch0PZVo%Vc@H;NF64YaZT`jBoB*yHar1iD{2RG>z|G~E>BVg5u=*ZL*tV{7"
    b"Vve?=@x>hN)^(k?Hea`}b7Dvu$`816jz}EuRO7c;*E#>lmG1efsd;Fk=5UEM=NFn?c0&ytKbf)Iw6gQC^t{m9o14}<4b9@*3eMA+"
    b"_RaP=6uJ4e!E5_|+j$q_WZn7fSbfdAx0v(vj!?U@bFRHmwV3v7nZsC`MT`yS{BqUA1D1Bq-rIJYbIq#G*&*m-_ma+GqdEV5C%TV0"
    b"XV-MDomhCR&KxD!dGn&qo7lNkowJ=_^^(q?jn4B?ai~}4kY?xQ_dIMd=YDHBhrBvhp>rszbHL84qVZ>nI?hJyub%&XP3N}_Z$RfU"
    b"ji1}hIaHu?xxt<0+)B=`MY!MhM6)^XSi`wu^pL%yBvx^5!GjVzhdOr-g#pIqC7iEC=W+E!t3TRt?SVWN=<zCW&OrM~;@pB4J;8Zc"
    b"^X5>yZgfmNjThQ3?(d_md;Q*Z40R99(miyL?y6l~?jC9`{kU_O(A&9tSaYXkqhT{_hRv`UHp6Dv44YvyY=+IS88*Xa*bJLtGi-*<"
    b"uo*VPX4njyVKZ!o&9M2mWAg!Jylba(dsp$M&9s>|(`MRCn`tv`rp>gOHq&O>Oq*#lZKln%nKsjA+Dw~iGi|2Lw3#;3X4-s#HV=nm"
    b"GxYs)=L=OGc1PC#Y4`xvr_HpPHq&O>Oq*#lZKln%nKsjA+Dw~iGi|2Lw3#;3X4*`fX)|r6&9s>|f2}qjv1WAbd@koc*|}>C05{|2"
    b"E4Vq7y}8so?9}ER*c|p~bBL=b^m-h+6*q^Iy*W7xxXYVE9-QNBXdbTO<}iEc*w4+O)|=ye3jG3a{teuGOKmPr^)zeqY~C<)FMgl0"
    b"3LUYzruE!R!hUU@&Pjw=-TXIr^OQV8ezIjRIPdf3uH5|Wr7E@g5Ns~D9Upt7x!CmLN<Ye(!v<)Mk3P(tc&TC?nb%La+cR@aTo<u0"
    b"Zx|QT<eiB5Y+;_mY1x?Lat9nM%vq4wC(N;OkI%LsbnxX^Ag%1%a+TfMiY=$MI@zm{<s)P{4a=eMWZ4gwXV=fcxEvO`ob6d=Z|;On"
    b"yqtdk_(ixpOyBYfapB1?=8y9?rQ*ss`6yZrSKD$p8JEMcx?KDAaW7ep`FCqGuH4wQtkZH}%im$k-%iWlE6c$e&44$3+Y7NcJJ)qN"
    b"?0Agfqh++*jg}>u)8ju$W=ZB=v@FSdGA&CozxNH2%#zHD&q^{&GD|Xl4lzqIOEOnTvm`TbmSk?gW=ZB#uvwCMlQv5-@API#X4-s?"
    b"HcK)~GJjB#dCS+_rl69{heLO)gupu`nQ1d^rp>gOHq&O>Oq*#lZKln%nKsjA+Dw~iGi|2Lw3#;3X4*`fX)|r6&9~R)GsDeU4qSUM"
    b"rp^0VU)^lne0OeEH#<3VrEc~^-Rxf6tZw$n+^lZ4y4mVxr$#I4X0MZ@y4e}@Q#bp3W>z;lYhUVSKh(`8%ll<n-R!j&L)FbzH~XP("
    b"wz}EF`g|B$RyX^%)3UnRcctYgMk$>AIHz#-e0J@`%Gn33x(%1%ayML-WloO(WtnA}d*QMy^U1g@%lzIq$TG_^FFq^FEXyp*{5i-h"
    b"%Ph-WVa>A4#95ZPftzKSPvK@+=1tx#%e+&ZWtn;NIo>SGEX#aLaDLfOH~=Go^9nd`IUiaZjtOq=_DX@u*|eE9(`MRCn`tv`rp>gO"
    b"Hq&O>Oq*#lZKln%nKsjA+Dw~iGi|2Lw3#-4uQn&*&4*R6PR+r|RUgjWDre(n+>D!XGj7JsxEVL&X55UMaWihl&A1si<7V89n{hL4"
    b"#?81HH{)j9jGK=PH<z=`uOHe;n?p>+s=F~LZ=Sc!n|bryz1d35$*C(VH9xG>+{>G-)O@lxTdCPf%~onojaIDGyl#$GYR;&im733Y"
    b"W-B#k@yklh4=XjJ<^8m5rRKFaL#@<orRIl~nyu74tj~wRWh*uRc3ZYm^L=bt{pxELOpec{j}LDrcIToGu~0KxX3K1uEwg2|%$C_Q"
    b"TV~5_nJu$rw#=5<GFxWLY?&>yWwy+g*)m&Z%WRn~x7hNQ!_wODbD(|B0@%y_{aLuomet9wc)sk0%j#q|+Oj&?XV|hj*&lDq>SVw7"
    b"4eDg8lfC$?I@#)EtCRgX#;i`ZI@uM}tWGv?Rwuhbo7KraMVr;h-o(x7WbXuLb+U2uIozyHwmR9CW&ZYZ)lYA}D$9I;u*)*@X5P%3"
    b"c{6Y3&Agd6^Jd=6n|U*D=FPmBH}huR%$s>LZ|2RsnK$!h-u$)R{L=-F$An*bb82wA5^p}EX1CheyqP!iX5P%3c{6Y3&Agd6^Jd=6"
    b"n|U*D=FPmBH}huR%$s>LZ|2RsnK$$14&FTcc=HKWo`Lg!;5?oT&K7G1&cGQs183k2oPjfN2F}14I0I+k44i>8a0br688`!H;0&CB"
    b"GjImZz!^9n2F}A3vD=tDvpIKX=Z=*Sc&B>WwD}9QIh47%)H&?L<{j1?_F!{}t0we%8oHG>hm*NEISIInn?v54<7{LeuF~c(d*;}$"
    b"&7qc?<9r7F0&e~d+I&lFF3$8cWAkj<Fmo?{pRo!Zt+}T4+(g2DY@SX@gjn7DH*oV*JVSo2Wv@5y<L0i~{OqMFvH1{dF1H;Yd!V`4"
    b"^x{fCikZU(XO53P%A9zoV%?b6Pq^DFb4*+pu`q2I7qjG@g!yb>p1Wz8nB#H>91F}@kJtyyv2u^kwjgxi<ya7{?8|bM-P#H*r?xuT"
    b"tAXVsU^(r|q3~qc&z5J`&%w4F7Py@4S!OTpgigAge*pMJwmeK<@(OXm$uH%P^B1M!$~gHbSq@jzayZ$R!?Czr`|@!wSdRHuYcs6e"
    b"*tM+7azM-9LCfDR%ijyj;nuR8>K(#Sz?&R)O>Y|(i9W=Z>ukVU&2Skm!)3S(m*Fy8hRbjnF2iNG442_DT!zbV87{+RxD1!!GF*ns"
    b"a2YPcWzbr<{e)PYCF{iL!*hoIgo5O0TW-6a*fLvY%WRn~vt_o-mf12}X3K1uEwg2|%$C_QTV~5_nJu$rw#=5<GFxWL-)+mO13nec"
    b"<FHk6>Wf`_=+D~9V$<bbx@-~V^bpV@%obtprOOs!K3SJ7!u;MhScKUk%!|)jgxMm@7GeGzWwr>jMVKqF*&@uy*&@sh-fR)(Q@q(C"
    b"%$va3BFsC<*&@uq`5bVz2(v|)Zz;}iKowSsW%pLl@LGmBRP|w~yC-#b+tKpO#JQU|%QGh@ujH8@^31)&S)Tc1ah7M6XO?G9jaKBD"
    b"*VR#;Ipcov%;!t9Jad-6<e4Ax%y4->F3U5oy&EdeEYJLqXO?Fk*5||UvOM!|*JXL;Ps%eR-jj&;oHTR%z%(;l7H1Y`7H3}G5yYAI"
    b";j%dM$+#@e{N6W+GmA4XJ}b^F&MeOSImj%|EY4hE&Em|&S)93no5h(=;bw8>P2Mcdyi=UTnR)X$-Ym{6&U{yJ{(CZ<BF<@cdi%yl"
    b"<*2`$y6eE;PHAS|%$s>LZ|2RsnK$!h-preMGjHb2yqP!iX5P%3c{6Y3&Agd6^Jd=6n|br?y*UX~f%+bxzOO}-Plo-M7qneYxEVL&"
    b"X55UMaWihl&A1si<7V89n{hL4#?81HH{)j9jGJ*YZpO{H88_o*+}vDG`;^t1Bk4Y0x@#FgL2cqpoQX4WCeFl}I1^{$Oq_``aVE~h"
    b"nK%<?;!K>0GjS%)#F;n~XW~qpiE|VCs%m|L`i5!FxZ66)<(CSU0q1Uqm^brg-preMGjHb2yqP!iX5P%3c{6Y3&Agd6^Jd=6n|U*D"
    b"=FPmBH}huR%$wKtHE-TIF#5S8@@C%5n|U*D=FPmBH}huR%$s>LZ|2RsnK$!h-preMGjHb2yqP!iX5P%3dGqIbGxq(DX^szcrygof"
    b"k^Nun&EqF}^WSIri@^DBkMIfN9LnTedP3O=&O5w0>;dNxS6%4!M06{04!@Y37s_=ba2~%BoJZi?0?si%9?s9tZuaJwnQDF;jfTba"
    b"Z0IP?bzdMip|BsFr&ALX(OPN$7Vey#JNwTe7IXJa_B`h7IXCZ;J@!Yya~}WZ!=|?Fo=jP8V&`Q0*T8ca6JyOvdJajK$xpG2@7H(O"
    b"fzM-kf+wyV{yp*>-{~NIdtGtwakD&6$+A|S#};|c@AD))x4854q(4QTbB{;w*V|Tm4mJ3ke?IHL&l~l5e&mnQ=k=j%4U;TRxtKYe"
    b"2jX*R)#r+Xejk2*iq3oYH2ph_%>bRh*4G6(4bZ7q(hno(aEd{PDugb-p?3j7Pxe9cEN{#b=Hwsa>ggU@Eqa*UoZ}<Dz47<+tNGO)"
    b"8Zde&jQiU)x&otD8r-STp_QYPd!kvR!?7G)`?_*3imsFBIGrQyBhlenik@&)#;(r5=*2Hi)ac<#j1J>P8a><N8{c0m8CGoG+ecIM"
    b"`_4YqqMz^o)MND60i(A~xVG)<iZiUH^z`zyjz=^c8wTXRu*i2E5u#`mjiOOBibl~W8bzaM6pf-$G>S&iC>lkhXcUd2Q8bE1(I^^4"
    b"qi7V3qEU1&ihik3=v5rL(xT%dZaT^=nnkl{7R{nrG>c}@ESg2LXco<)Su~4g(JY!pvuGC0qFFSHX3;E~MYCuY&7$va(IGLHc{)Z9"
    b"$2Sb4VKj_}(J&fD!)O@&@fe+$rEbIMdW#NMV{~GP_AVUVrqKsrbasm9HY-DqlMU{s(8-0NFIg8lCz0cPhVKA|u0`-E@O3ii_nT=w"
    b"%<S^#(zMF>NX_5$1n8K!nO*|Wb*Ee>evZuqdz3%do$ZU~<~{bDymJ*cy~BFYAr?kj6+3?ZhS?|5b7sEkAb1Y(QCc(l=I}ge|MxBj"
    b"ox8|;qI2yb@5#=Ihw>VX+C$FSo1?{`tEKsUl>V~<bQoX1M9rT{%{AkPGBi&{XyGzyUL4Qxi?O-oaL30Dv^k9?thvpanXgjVM~QFl"
    b"*>B}JKkhK!VZ#ebJzk>7+|O7uYi7-?nKiR!*36n&GizqeteG{lX4cG_Su<;9&8(R<vu4)JnprbzX3eZwt!vl}o6pDQw9O>$gzw}V"
    b"wqWyqYkvDy;X-U4KE|5M)Er{zxo9UghmtmjSnl)U{5(5?n^WV@mjZ?hxH+-e$uegjXUz%Ux{)@och0|2n}^TS<`rzNx8|^Td<!LR"
    b"j^*KFz7pm7#MPLX^sH!kF+JN*VLQAYDdM)aYpZJ)iffO_C)+Tamxz^($4qt2jl`Voe6|sDy3eaN=Ap@$Q*RbD81p7#&KLPzc0Uc9"
    b"KAEW8R9JghGTt?1wNr<z4w_q?dDvJ~J3dN-vUH)}s)N7j#Cr|TVsVtd=G<GXd8!n(WwmqdB{w_OCk&}^X=?T`R-g1^Uu>@5@Hc7r"
    b"?^~>&a1GR)c&#HWix!uqIn+>dXt(C^vAAy)PW0{dv}-36wovn?dfMrM%<6`>I&-%FyHzdi*RW)Kj0qIj;mq$n;P`fE#tLZ;X=+{`"
    b"^TR4>cPXTu*zWm|E5zLUP=#~7UnT8pt$9pbnpHKlca+eMZ*y|t9iQX;5^s>^L}$9&nR8Q@f0&}s+)icQj?B+*)lAGy!u;yt>qZUP"
    b"_mLKrvzxB%aYdO!X*r>cGKap*9LmnTe)e=w=Ai>JuRM##0ytiS%o$o=8|iN|=CSIsK3bTE^ME<jZ}G9fJT&|A(7~6BCs&QQ?DORk"
    b"wbtIGr^}0^koWI!w0fI+G4J?aQ{#He;V9`{z9iFza3MBq^|m9Om;vkfBEgl&EYU2{d;~H}G`AA7MDsPqEYbXsXnsgEOEjk+4<(xG"
    b"xmluFqFJK3VzVWhC7LUtS)%zN(JawiKv{`qiRLD0mS`?@EfUQY)GW~~(Jaw?G&ox^`8F#ii!_Tg@7Crt&WJP@w0Za#Y!+!Qc(X{e"
    b"NV7<@NV7<DYuh5tBF)JcX+@evnm1arNONjjD$<<k;vOQ+50U0v?<&&#s2MqnG>bI%&}Nb5)r(uCx$fE)X%=Y~Y0hlANOQfe9U5uw"
    b"zdmz`T5E68BF#;2$!tZqG@JF#G!F?Q=$4wN%#@ijQ)bFcnJF`6rp%O?GE-*COqnS&Wv0xOnKDym%1oIlGi9dCl$kQ0t<32h^Omo<"
    b"4Ih>4{`I~cEBWtES!T!#nISV|hRl!|GDBv_44EM_WQNR;88Sm=$PAewGh~L$kQp*VX2=YgA#>XmT668~CFayRuDJ<9$o$bE>N+D("
    b"Fq<+{X39*NDKllJ%#@ijQ)bFcnJF`6rp%O?GE-*COqnS&Wv0xOnKD!64^ieP3#pj>%dz+81{h*N346hQ+L?Q;`pua+GiT<^oS8Fo"
    b"X3or+IWuSG%$%7sb7s!WnK?6O=FFU#GjnFn%$YeeXTH#xU*ZxDFhI_Hb7$UiKDH`zOek}=HyM=7hRl!|GDBv_44EM_WQNR;88Sm="
    b"$PAewGh~L$kQp*VX2=YgAv0u#%#itXWKM*c4=Y`rn*Wlb{`I=8WHx1{%#@ijQ)bFcnJF`6rp%O?GE-*COqnS&Wv0xOnKDym%1oIl"
    b"Gi9dCze<@;j4~(3N#|s1IrD|i962**=FFU#GjnFn%$YeeXXebDnKN@{&dixPGiT<^oS8FoX3or+IWuSG%%ASe%=JQZecgvnUm-a@"
    b"n?622p4g#_j>O8$m>Dx;X3UJ4F*9by%$ON7V`j{ZnK3hF#>|)*Gh=4VjF~YrX2#5z88c&M%)F7Ax11KO*!%4B&yTLh4|HbCjF~Yr"
    b"X2#5z88c&M%#4{aGiJujm>Dx;X3UJ4F*9by%$ON7V`j{ZnKARqL*hwmGXw4mf%}b_uSzo?0PE7sm>Dx;X3UJ4F*9by%$ON7V`j{Z"
    b"nK3hF#>|)*Gh=4VjF~YrX2#5z88e^F%+J2=kfbSPzK=4$Zh*I_)~#wbXXebDnKN@{&dixPGiT<^oS8FoX3or+IWuSG%$%7sb7s!W"
    b"nK?6O=FFe$%!?^2(EQ7xc{tsft<KDuIWuSG%$%7sb7s!WnK?6O=FFU#GjnFn%$YeeXXebDnKN@{&dixP^H)0aG59D*{p)=@R`TDS"
    b"s%ArG$PAewGh~L$kQp*VX2=YgAv0u#%#ax}LuSYfnISV|hRl!|GDBv_44GT5&~TLXCdWzZ^Ho-b{&;4tQv!=Kb7s!WnK?6O=FFU#"
    b"GjnFn%$YeeXXebDnKN@{&dixPGiT<^oS8FoX3l(DXJ)P!nrrGlbWZ8&;W<}-LV5HwGq+vOm>Dx;X3UJ4F*9by%$ON7V`j{ZnK3hF"
    b"#>|)*Gh=4VjF~YrX2#5z88c(%52~4coO>ef3yC}4fVe9Z^(N8`nn5#Y2F;)uG=pZ)44OeRXa>!o88m}t&<vVEGiV0QpcyoSX3z|p"
    b"K{IGxc}Pq_^U?SiUduCwSba$mZtF9j;>;4wpcyoSX3z|pK{IFu&7c`HgJ#eSnn5#Y2F;)uG=pZ)44OeRXa>!o88kO0nrZKsXzw|B"
    b"<|xmMnK3hF#>|)*Gh=4VjF~YrX2#5z88c&M%#4{aGiJujm>Dx;X3UJ4F*9cFV2??VIxI*HxGx3nIwiPMoEbA?X3UJ4F*9by%$ON7"
    b"V`j{ZnK3hF#>|)*Gh=4VjF~YrX2#5z88c&M%nW<K9(!MFB%l03!3zo6u4l?jnJF`6rp%O?GE-*COqnS&Wv0xOnKDym%1oIlGi9dC"
    b"l$kP9X39*NDf8!qnNL}qIRftQ1MZfMzSfy7&J3DCGiV0QpcyoSX3z|pK{IFu&7c`HgJ#eSnn5#Y2F;)uG=pZ)44Ogn>a*<X!nv^b"
    b"S72|Lri!~Qk-Yvw!Ft1(88c&M%#4{aGiJujm>Dx;X3UJ4F*9by%$ON7V`j{ZnK3hF#>|)*Gh^nDVCJ__@$sdUG4qAY9A6-HE;ENz"
    b")ojd+nK3hF#>|)*Gh=4VjF~YrX2#5z88c&M%#4{aGiJujm>Dx;X3UJ4G4n?;Gwr=ldw&k(De>{tbigSu6fF05_$|ylCQ&9PhY_!H"
    b"b_+9y{m%THl^GuwGV|XH<P)4Zl%cuwTE<RhE-7;?YwJ^)k3{B}(c7xV4?*Ve^zAY;hYxh-#lyjklzIG0Wgb6InZpV*hk9p@MOv7W"
    b"=lsteW3KIXWlrt-w}C}m+>&0Sw8aE%XrSh}>`gX&fm&`3u{6zJdd7X9u&Qf6+5d;_<eb0hmFYG8^Fn+ZJ%nxSJm%OrH~W%3_N(?6"
    b"+SNG^fAe8e+jdW8EH{~Rvi)n+dG=;YlRJl`%;aZT#*OYA;;gS6vt9jL18eTP?Zk_d3C85@b%ngg&FVaT|EN}-#};+Y@AD)&x0v(v"
    b"q+fQ@2e@<Y@#y_}ixpeH3eSuA-cbGm^J7`OC*<h4U7m;3jj43LZ^!5Lq3kAnj+w(*_j*kz>vMY3L#sbm9P~Q?^nZITjF07e5!1iJ"
    b"*euZbYkggy(*PY}x-UM2phFjfUT*ku1U5a;sZEc?d*v>I4x0>mvJaZ)d6RR!%YUpxbl4%$&-cRO^!3p9k^9`sDlB>^jQh81bj%#B"
    b"*BvVy<I!O|NWb@*tt1_qOgc_ls~A$0-xhu!G}e1c*`t@ih82(ALOBJDE?acPR7L2Z(HY9AKi0AKK|QZXr)zX+QmXKNZrH}rvt1m<"
    b"i$Hp|zY{%qh?ToLrk>HOG<-N5!^eUSpNips8*b6?v4e(hn{jR1*A*vOO{MAelHy$&uJ5;F;tin<r}a?)zfHmGjF3gMXco<)Su~4g"
    b"(JY!pvuGC0qFFSHX3;E~MYCuY&7xT}i)PU*nnkl{7R{o&S@esALa(aOl^Fe6-}(dvhta<VqlZt#=;5LKb_GS>wfy!9M(?rcGDU}&"
    b"J9#dr=wB?+s&A{leP4@C*Xmr%ie6EDJKy%6`rEH@eTZ9I-(G=x(fW{WJu~H#n#i~XLEpFncQ{s{)!@Ea4et0zb#;vrn(y2XslXk+"
    b"vIKWrly&S}f;(JPgL}FmTlKjHpOc+sZc&X^eBM-pJFFGq?u5^^(+Vpc{HbNQ!#CF9UKBoDA39f;;cj*3Us8p;LY-%q|JhZzx3Tl*"
    b"mf?Q$=Dt<9L%%ZIp+cL>4erF|J%zZ#DV4b23UP-^D{+SsH-|cJF0Jvg*_*HB=H7L<SDwf}tPc0#+}t7;J+*nb44bPeB_E~D>+_3W"
    b"yV!L9{PA$S_%2tZ`IH*quRCBkyA=0N!@X$#N^q8bmVQ1$oTZ;z$yxgO8gZ6>en>w{KX3Q~($CV*`T0`mXX$6@=bG)7ey;Ur>1XNZ"
    b"v_MNgOFvgSwDhy|b8bK@{oG{I($A?5=1Pv1ejcvmXz6F^=iCW<cKSIaCNocuKM%(@EdDJ1e5FQ<KUZ0__;Y#?DE=(|+|V_PKmTTo"
    b"7Jn9h?qks6&xHv~@#oY*6MxR0cjC|a>0<Hc<#vldZ}u?p=Y#B7{CUV7Z1HFD=ZE;S__O$Pqc@8`i$9A$AFa(pGd2$$u(>IZ+kf5X"
    b";dt@=4e{p^7;cu|)tq}gCg)C^i8FB~&cvBG6KCQ~oQX4WCeFl}I1^{$Oq_``aVE~hnK%<?;!K>0GjaY-aZcx(w|vcQ1gg~cN!A@J"
    b"E$~hmXW$H+firLh&cGQs183k2oPjfN2F}14I0I+k44i>8a0br688`!H;0&CBvxswPB)1Iv9+CA0&X1u|3>4KS&cvBG6KCQ~oQX4W"
    b"CeFl}I1^{$Oq_``aVE~hnK%<?;!K>0GjS%)#F;oZOsPI~N>%Ms;P>YiIKS(hSXR5&THVZ<IWuSG%$%7sb7s!WnK?6O=FFU#GjnFn"
    b"%$YeeXXebDnKN@{&dixPGv}{2=NJ5h10<3;SDEvcv!Yd;V?vy}y<4EHHgE>cz!^9LXW$H+firLh&cGQs183k2oPjfN2F}14I0I+k"
    b"44i>8a0bp_3eJg;^I_$!Q&Vu#)h9`}vf9L%I1^{$Oq_``aVE~hnK%<?;!K>0GjS%)#F;n~XW~qpi8FB~&cvBG6X)*Yd}72oIq*6s"
    b"?aQ1WkvTJG=FFU#GjnFn%$YeeXXebDnKN@{&dixPGiT<^oS8FoX3or+IWuSG%$$3eGk<-%6P>=Ia(p&@e7ZZaLl-@Xm7I|?az@U`"
    b"895_o<cyq=Gjc}G$Qd~!XXK2Wku!2e&d3=#BWL7{oRKqfM$X9jLl#tij<(Mamd6h?XXK2Wku!2e&d3=#BWL7{oRKqfM$X6?IU{G}"
    b"jGU1(az@U`895_o<cyq=v$dRIcVhf}VaoXcWS4SA&d3=#BWL7{oRKqfM$X6?IU{G}jGU1(az@U`895_o<cyq=Gjc}G$oV_T`Pt7N"
    b"l6@u4`4R3dDtfD|&77Gtb7s!WnK?6O=FFU#GjnFn%$YeeXXebDnKN@{&dixPGiT<^oS8Fo-fPZ_X*1}23OWy`o3quNnKN@{&dixP"
    b"GiT<^oS8FoX3or+IWuSG%$%7sb7s!WnK?6O=FFU#GjnFnmznc11S(*Cl6A*Q3%pZhZQu-?firLh&cGQs183k2oPjfN2F}14I0I+k"
    b"44i>8a0br688`!H;0&CB^S!}2)jfox+&4M!TE=~?B7G1!*O`IEoS8FoX3or+IWuSG%$%7sb7s!WnK?6O=FFU#GjnFn%$YeeXXebD"
    b"nKN@{&iwVR<*kS3%>4<4%+uuDc2OZ`<cyq=Gjc}G$Qd~!XXK2Wku!2e&d3=#BWL7{oRKqfM$X6?IU{G}jGU2kV_ogz^c8m}D_oz="
    b"-9vxvR$Ci7Lucp=ouM;yhR)C#IzwmZ44t7fbcW8*89GB}=nS2qGjxW|&>1>I=dVQPH=PPA)wO#QXm~B>9AfnaO}ii8w4Sr1GjxW|"
    b"&>1>IXXp%_p)+)b&d?b;Lucp=ouM;yhR)C#IzwmZ44t7fbcW6!nRF(<zcA+<<(!c-az@U`895_o<cyq=Gjc}G$Qd~!XXK2Wku!2e"
    b"&d3=#BWL7{oRKqfM$R8i&RGpydoqUIJ+QmZ4DJ+jM$X6?IU{G}jGU1(az@U`895_o<cyq=Gjc}G$Qd~!XXK2Wku!2e&d3=#e@tm@"
    b"@OuXQzSdMenfPC1&~{M~XW~qpi8FB~&cvBG6KCQ~oQX4WCeFl}I1^{$Oq_``aVE~hnK%<?;!K>0^V)dog2kL8?7j-S>-*2E&Dmnk"
    b"&>1>IXXp%_p)+)b&d?b;Lucp=ouM;yhR)C#IzwmZ44t7fbcW8*89Lt|on!I@1HT8tZ<wZyyDh1_PW<Z)BWL7{oRKqfM$X6?IU{G}"
    b"jGU1(az@U`895_o<cyq=Gjc}G$Qd~!XXK2Wk#nm=uJ3E)+=ZNfZj7gsb4XRzM$X6?IU{G}jGU1(az@U`895_o<cyq=Gjc}G$Qd~!"
    b"XXK2Wku!2e&d3=#Bj@H_O@5!d^OSIRYF^+J;$QCX@LR}v{6up8GcdZ$oc~@RpMcJxtj?uZG<KTv4ss5A%sIqW8~Xd9yP<RV#p)dA"
    b"C~_ln9>3C@N9LS0h6KIF{HQoTNxN>&sa^jzu!xIW(rc8qn4}FG*!itD+3*Ew;W;s}FzMp*gVXnEtGf1YfzR0qwEum}aXEqC1khs+"
    b"pmVb?*<*i%KIa8+K5S~+?#aC6CVNh{e~muRK&;81LsDn*6D{Lx)_t=;kL78exN`XS@N;~;_fpB*>k594oB4U_7Pb65w(xU)pC|RX"
    b"1)rxU{j!rjz@KxENAK6$R)G#R1f73A>p;-$0zIT|Ove!P`cSsUN*1SF%pA_T*KEQTf)1?)U2)LwfYAT#wI}SncTdy5!`RHw`D=aM"
    b"q0<bVdMo`fhz@5-^lU(%d($P{38E+apn0A*IoG@V$GS#`tsEWRJUYJpSBR65``pYbM0zNU``bynLZnw3+)2`5yGg(Inyn}uwyAXO"
    b"kfP?b;Z_tbfpncm$LSntACC^#g7idhGL%z)tYhtidR~!E7wO?jkPhQTB0byR8{c6o307?0+edTs`_4YqqyIMC0@7m#klr@k+P1GN"
    b"&aj&D)9cl~yEGgdhT}znuie#0>H9VUuLD954WdCbhz8Lh8bpI=5DlV1G>8V#AR0u2Xb=seK{SX4(I6T`gJ=*9qCqr>?gP;;6AHa*"
    b"Lsv@lYu)J+2%JQJvP5qx!oAm_w=#4%uLgHwns(?=fjcO{-N4W%l;B?07E*%yFoXW`65O+=HAT1;;ZC<bw6tBX(9K1-<I;E1^VEx3"
    b"ga-ayDfktqFK=YqF6#3>e7;!)?x}u;;xx;i3fy-pz#ZayUB}A`aDPYr?XaN$cPDj@8LuoC->x|CHrL<IG#@i3OKSn{!hWxm=k>bd"
    b"jn%i;%(=MPVXkU5<~)bgaslou>ThRJBJ3)_9V>Txi1Vv$Wy3chnDW~Pf%DG@W_%o0eESawEnb&w#^xIo-;R%MrFmm!emSnc%%bde"
    b"J-U_3ZclJIzHVS^vV3;U?QnI`?Qm+<?TxNnIcTU~lqtc~TdQu*pH){&Znv~uo?KLPJM|mCwdnST)Z9MCmA|*%cDVH#&;4`8`F2A`"
    b"-5n=K`9sQlzwUhD>}uOT4fitqlVw@PIoq_1b1z+%ac<>h8Ru(sS;qMx<1FL6;S0z(%Q)xfNoAa6oMoI_saeKZ##zQ$##zQW`SRMZ"
    b"e#Xf-FNV@G&b1aT<J@G?GR~<E=1Pc`aUM>EXc_10ELz5Sbrs}mL(aqT4GTF7IX{G)>zWpFZgFTK=ii0ULe4_Y4<TnE=iwpb{19?("
    b"#AhLAA!i}y!l+)zS;%>_f(bbvB+f$4nL{n)Tp~3gXCddro)B^taxR=_Le4#HS;+Y!SYDq>{N9jr|5cpx?Fu<3?tCE@C+Rw+oQH%B"
    b"bjz}%WweZz(K1>_%V-%bqh+*=meDd=M$2d!Eu&?$jF!<dT1Lxg87-q_w2YR2JuRm*%UizYHtkfo`xMlUmF{<^)G}En%Ve1>lV!3@"
    b"mdP?%Cd*`*ER$ujOqR(qStiS5nJklKvP_oAGFc|eWcfC-d}e4l>u<#g`W~V!E?sE@>S3d0w2YR~GFnE<Xc;Y|WweZz(K1>_%V-%b"
    b"qh+*=meDd=M$2d!Eu&?$jFwB1sv!0`!uxaUn@_TxSP{F|dfIRqF2iNG442_DT!zbV87{+RxD1!!GF*nsa2YPcWw;EN;WAu?%WxSk"
    b"!{u+n<rnjW1JDsJSK#uNbE1`&V}h2uy+WWOHd!XiWSK0JWwK0`$ue0c%Ve1>lV!3@mdP?%Cd*`*ER$ujOqR(qStiTBUzQWG<-;md"
    b"r#g3e=~GBsMQpT;meDd=M$2d!Eu&?$jF!<dT1Lxg87-q_w2YR~GFnE<Xc;Y|WweZz(efTzJ~6bM9Q&V>;Qe}Bj&K<+!)3S(m*Fy8"
    b"hRbjnF2iNG442_DT!zbV87{+RxD1!!GF*nsa2YPcWw_jk%Tm10JJ9K?9>-_X$EURuJG5##k}b1kw#=5<GFxWLY?&>yWwy+g*)m&Z"
    b"%WRn~vt_o-mf12}X3K1uEwg2|%$C`5&X%_vnpWX`KJA<z6ptT>%WRn~vt_o-mf12}X3K1uEwg2|%$C_QTV~5_nJu$rw#=5<GFxWL"
    b"Y?&>y<x6cj<6tMOx2!bv%a*UoEgzuia?5O)Ewg2|%$C_QTV~5_nJu$rw#=5<GFxWLY?&>yWwy+g*)m&Z%WRn~|9V?~PJA7bXGP1o"
    b"G3_miaVv@qm*Fy8hRbjnF2iNG442_DT!zbV87{+RxD1!!GF*nsa2YPcWw;EN;WAuqz~#mCAYDE|mxt4F*^0|>87{+RxD1!!GF*ns"
    b"a2YPcWw;EN;WAu?%WxSk!)3S(m*Fy8hRbjnF2m(BaQPVR6q!B+wPU6G-Ki)xStiS5nJklKvP_oAGFc|eWSK0JWwK0`$ue0c%Ve1>"
    b"lV!3@mdP?%Cd*{`HnN=R8p2V)n;iQuBfM66KE#&mbijhka2YPcWw;EN;WAu?%WxSk!)3S(m*Fy8hRbjnF2iNG442_DT!zbV87{+R"
    b"&|0_yol}{5c+SzEP=P#c%Wc;bTV~5_nJu$rw#=5<GFxWLY?&>yWwy+g*)m&Z%WRn~vt_o-mf12}X3K2(du=&2vY2Y;anLG2d;{06"
    b"z|))XGF_(2beS&GWx7n4=`vlW%XFD8(`C9$m+3NHrpt7hF4JYYOqc00U8c))`8K-zhEZXqFm`Y446h}ZLu@#~u=dxixh%U(m+3NH"
    b"rpt7hF4JYYOqc00U8c))nJ&|1x=fepGF_(2beS&GWx7n4>GFMaIh|cbyeAUxImzWHxy+W?GFxWLY?&>yWwy+g*)m&Z%WRn~vt_o-"
    b"mf12}X3K1uEwg2|%$C_QTmBSV&I(*{ik@nBQSCY%xKnVMEwg2|%$C_QTV~5_nJu$rw#=5<GFxWLY?&>yWwy+g*)m&Z%WRn~vt_n?"
    b"8(Sv4rwZ?D-Q$xb|Ahl>*A!Yt%V-%bqh+*=meDd=M$2d!Eu&?$jF!<dT1Lxg87-q_w2YR~GFnE<Xc;X(a<S!87F>>0`x@15xtg!V"
    b"WeYCTWx7n4=`vlW%XFD8(`C9$m+3NHrpt7hF4JYYOqc00U8c))nJ&|1x_m2Lj#cwigtwdUhG~Ad+p@>&lE2<CTV~5_nJu$rw#=5<"
    b"GFxWLY?&>yWwy+g*)m&Z%WRn~vt_o-mf12}X3K1uEtd>;b!W5X4z~Pr13BH6L#ik?TV~5_nJu$rw#=5<GFxWLY?&>yWwy+g*)m&Z"
    b"%WRn~vt_o-mf12}X3K1uEhFCbQsD8Fuy)EIPLcfO{tidk^8fum&aG00"
)


def kmplus(s, t, i, j):
    k = 3 - i - j
    a, b, c = list(s), list(t), list(s)
    a[j] ^= t[j]
    b[i] ^= s[i]
    c[j] = t[j]
    c[k] ^= t[k]
    return tuple(a), tuple(b), tuple(c)


def plusses(T):
    for s, t in combinations(T, 2):
        if all(a != b for a, b in zip(s, t)):
            for i, j in permutations(range(3), 2):
                yield s, t, kmplus(s, t, i, j)


def reduce2(a, b):
    return tuple(x if x == y else x ^ y for x, y in zip(a, b))


def reductions(S):
    for i in range(3):
        g = {}
        for s in S:
            key = s[:i] + s[i + 1 :]
            for prev in g.get(key, ()):
                yield prev, s, reduce2(prev, s)
            g.setdefault(key, []).append(s)


def radius(tag, T, d, M, C, B):
    # Nonmembership after a linear projection proves nonmembership.
    A = []
    for i in range(prod(d)):
        if i + 1 in B:
            A.append(xor(A[h] for h in bits(B[i + 1] ^ (1 << i))))
        else:
            A.append(int.from_bytes(sha256(str(i).encode()).digest()[:16], "little"))

    def project(x):
        return xor(A[j] for j in bits(x))

    need(all(project(x) == 0 for x in B.values()))
    rhs = project(C)

    @cache
    def block(i, u):
        return list(basis(project(z) for z in cols(d, u, i)).values())

    # Sparse signed difference from seed, one serial number per distinct term.
    idx = {t: i for i, t in enumerate(T)}

    def number(t):
        return idx.setdefault(t, len(idx))

    def update(key, s, t, a, b):
        w = set(key)
        w.symmetric_difference_update((number(s), number(t), number(a), number(b)))
        return tuple(sorted(w))

    seen = {()}
    L = [(frozenset(T), (), ())]
    counts = []
    tests = 0
    hits = []
    Joint = B.copy()
    supports = set()

    @cache
    def ruled(i, u):
        Q = Joint.copy()
        for z in cols(d, u, i):
            add(Q, z)
        return bool(red(C, Q))

    for j in range(4):
        nextL = []
        for S, key, path in L:
            R = None
            for i, s, t, a, b in moves(sorted(S)):
                need(a not in S and b not in S and a != b)
                k = update(key, s, t, a, b)
                if k in seen:
                    continue
                seen.add(k)
                u = change(change(s, (i + 1) % 3, t[(i + 1) % 3]), i, 1)
                supports.add((i, u))
                if tag == "555":
                    if j < 3:
                        nextL.append((S - {s, t} | {a, b}, k, path + ((i, u),)))
                        continue
                    if ruled(i, u):
                        continue
                if R is None:
                    R = basis(z for h in path for z in block(*h))
                Q = R.copy()
                for x in block(i, u):
                    add(Q, x)
                if not red(rhs, Q):
                    U = S - {s, t} | {a, b}
                    if not red(planes2(d, U)[1], tangent(d, sorted(U))):
                        hits.append((j + 1, sorted(U)))
                    tests += 1
                if j < 3:
                    nextL.append((S - {s, t} | {a, b}, k, path + ((i, u),)))
        L = nextL
        counts.append(len(seen) - sum(counts) - 1)
        if tag == "555":
            for i, u in sorted(supports):
                for x in cols(d, u, i):
                    add(Joint, x)
            supports.clear()
            need(bool(red(C, Joint)) == (j < 3))
            print(tag, "joint through", j + 1, len(Joint), det(Joint, C).bit_count())
        print(tag, "shells", counts, "fallback", tests, "hits", len(hits), flush=True)
    need(hits == ([(4, sorted(parity(LIFTS[0])))] if tag == "445" else []))


def orbit(S, i):
    L = [frozenset(S)]
    paths = {L[0]: []}
    for U in L:
        for k, s, t, a, b in moves(sorted(U)):
            if k == i:
                V = U - {s, t} | {a, b}
                if V not in paths:
                    paths[V] = paths[U] + [(i, s, t)]
                    L.append(V)
    need(len(L) == {2: 3, 3: 28, 4: 840}[len(S)])
    return L, paths


def gl445(T, d, M, C):
    groups = [[52, 57, 58, 59], [44, 49, 56, 60], [16, 17, 24], [29, 35, 41]]
    G = [[T[i] for i in g] for g in groups]
    fixed = [t for t in T if all(t not in g for g in G)]
    need(sum(len(g) * (len(g) - 1) for g in G) == sum(i == 2 for i, *_ in moves(T)))
    O, P = zip(*(orbit(S, 2) for S in G))
    B = {}
    for t in T:
        for i in range(3):
            if i != 2 or t in fixed:
                for x in cols(d, t, i):
                    add(B, x)
    good = []
    for j, L in enumerate(O):
        Q = B.copy()
        for k, g in enumerate(G):
            if j != k:
                for t in g:
                    for x in cols(d, t, 2):
                        add(Q, x)
                for i, s, t, a, b in moves(g):
                    for x in cols(d, a, 2):
                        add(Q, x)
        h = []
        for U in L:
            R = Q.copy()
            for t in U:
                for x in cols(d, t, 2):
                    add(R, x)
            if not red(C, R):
                h.append(U)
        good.append(h)
    need(list(map(len, good)) == [3, 9, 28, 1])
    ans = []
    ranks = Counter()
    lens = Counter()
    for H in product(*good):
        R = B.copy()
        for U in H:
            for t in U:
                for x in cols(d, t, 2):
                    add(R, x)
        if not red(C, R):
            path = sum([P[h][U] for h, U in enumerate(H)], [])
            R0 = fixed + sorted(set().union(*H))
            ans.append((len(path), len(ans), path, R0))
            ranks[len(R)] += 1
            lens[len(path)] += 1
    need(len(ans) == len(LIFTS) == 127)
    costs = Counter()
    for length, j, path, R0 in ans:
        W = LIFTS[j]
        need(parity(W) == tuple(R0))
        integer(d, M, W)
        z = list(chain.from_iterable(chain.from_iterable(W)))
        need(max(map(abs, z)) == 2)
        costs[sum(abs(x) == 2 for x in z)] += 1
    print(
        "445 product",
        prod(map(len, O)),
        "hits",
        len(ans),
        "lengths",
        sorted(lens.items()),
        "ranks",
        sorted(ranks.items()),
        "twos",
        min(costs),
        max(costs),
    )
    length, j, path, R0 = min(ans)
    S = list(T)
    log = []
    for i, s, t in path:
        m, c = planes2(d, S)
        need(m == M)
        R = tangent(d, S)
        log.append((S.index(s), S.index(t), len(R), bool(red(c, R))))
        S[S.index(s)], S[S.index(t)] = flip(i, s, t)
    need(sorted(S) == sorted(R0))
    print("445 shortest in product", j, log, len(tangent(d, S)))
    need(all(z[-1] for z in log))
    need(j == 0 and length == 4)
    W = LIFTS[j]
    u = list(parity(W))
    ordered = [W[u.index(x)] for x in S]
    need(parity(ordered) == tuple(S))
    X = {
        "shape": [4, 4, 5],
        "order": ["A[i,j] i*4+j", "B[j,h] j*5+h", "C[i,h] h*4+i"],
        "flip_pairs_mode_2_zero_based": [[a, b] for a, b, *_ in log],
        "terms": ordered,
    }
    data = json.dumps(X, separators=(",", ":")).replace("]],[[", "]],\n[[") + "\n"
    need(
        sha256(data.encode()).hexdigest()
        == "c55b9bb48af6c550cc94fb96456ca716cf312a6fda56028993adc57a18bbfac5"
    )
    print("445 JSON", sha256(data.encode()).hexdigest())
    return j


def direct(T, d, M, C, B, tag):
    H = Counter()
    Q = B.copy()
    # Omit the two blocks replaced by a flip. Reuse all other mode blocks.
    V = {(i, t): tuple(cols(d, t, i)) for t in T for i in range(3)}
    obs = {}
    for i, s, t, a, b in moves(T):
        if (i, t, s) in obs:
            R = obs[i, t, s].copy()
        else:
            R = basis(x for k, u in V if k != i or u not in (s, t) for x in V[k, u])
            obs[i, s, t] = R.copy()
        for u in (a, b):
            for x in cols(d, u, i):
                add(R, x)
                add(Q, x)
        m, c = planes2(d, [u for u in T if u not in (s, t)] + [a, b])
        need(m == M and (C ^ c) == law(d, i, s, t) and red(c, R))
        H[i, len(R)] += 1
    print(
        tag,
        "neighbors",
        sum(H.values()),
        sorted(H.items()),
        "joint",
        len(Q),
        det(Q, C).bit_count(),
    )
    need(sum(H.values()) == {"444": 0, "445": 58, "555": 66}[tag])
    if tag == "555":
        need(red(C, Q))
        used = set()
        sizes = []
        all_terms = set()
        for i in [1, 2, 0]:
            for x in sorted(set(t[i] for t in T)):
                g = [t for t in T if t[i] == x and t not in used]
                if len(g) > 1:
                    L, _ = orbit(g, i)
                    terms = set().union(*L)
                    need(not (all_terms & terms))
                    all_terms.update(terms)
                    for u in terms:
                        need(all(not red(z, Q) for z in cols(d, u, i)))
                    sizes.append(len(L))
                    used.update(g)
        need(not (all_terms & (set(T) - used)))
        print("555 disjoint", sorted(Counter(sizes).items()), prod(sizes))
    if tag == "445":
        need(not red(C, Q))


def walk555(T, d, M, C, B):
    S = set(T)
    seen = {frozenset(S)}
    ranks = [len(B)]
    state = 121

    def choose(n):
        nonlocal state
        state = (state * 1664525 + 1013904223) & 4294967295
        return state % n

    # Score candidates exactly for the initial steps.
    for _ in range(16):
        pool = list(moves(sorted(S)))
        choices = []
        while len(choices) < 4:
            i, s, t, a, b = pool.pop(choose(len(pool)))
            U = frozenset(S - {s, t} | {a, b})
            if U in seen:
                continue
            R = tangent(d, sorted(U))
            m, c = planes2(d, U)
            need(m == M and red(c, R))
            choices.append((len(R), U))
        r, S = max(choices, key=lambda z: z[0])
        ranks.append(r)
        seen.add(S)
    print("555 greedy", ranks)

    # A common dual test for each segment, split if necessary.
    def test(S, L):
        if len(L) > 512:
            out = []
            for j in range(0, len(L), 512):
                segment = L[j : j + 512]
                out.extend(test(S, segment))
                for i, s, t, a, b in segment:
                    S = S - {s, t} | {a, b}
            return out
        R = tangent(d, sorted(S))
        m, c = planes2(d, S)
        need(m == M)
        for i, s, t, a, b in L:
            for x in cols(d, a, i):
                add(R, x)
        if red(c, R):
            return [(len(L), len(R))]
        need(len(L) > 1)
        p = len(L) // 2
        U = S
        for i, s, t, a, b in L[:p]:
            U = U - {s, t} | {a, b}
        return test(S, L[:p]) + test(U, L[p:])

    prev = S
    L = []
    for _ in range(8192):
        pool = list(moves(sorted(S)))
        i, s, t, a, b = z = pool[choose(len(pool))]
        S = S - {s, t} | {a, b}
        need(len(S) == len(T))
        L.append(z)
        seen.add(S)
    print("555 walk", len(seen), test(prev, L))


def full(d, t, i):
    for j in range(d[i - 1]):
        yield from cols(d, change(t, i - 1 if i else 2, 1 << j), (i + 1) % 3)


def protected(d, t, B, C):
    Q = B.copy()
    for i in range(3):
        for x in full(d, t, i):
            add(Q, x)
    need(red(C, Q))
    return Q


def cube(T, d, M, C, B):
    base = frozenset(T)
    for t in T:
        protected(d, t, B, C)
    start = [base - {s, t} | set(q) for s, t, q in plusses(T)]
    need(len(set(start)) == len(start) == 6486)
    need(not any(next(reductions(S), None) for S in start))
    seen = set()
    boundary = set()
    hist = Counter()
    certs = 0
    inc = 0
    back = 0

    def certify(L):
        Q = B.copy()
        for i in range(3):
            H = {}
            for a in chain(T, sorted(set().union(*L) - base)):
                if add(H, col(d, change(a, i, 1))) and a not in base:
                    for x in cols(d, a, i):
                        add(Q, x)
        if red(C, Q):
            D = det(Q, C)
            for S in L:
                m, c = planes2(d, S)
                need(m == M and (c & D).bit_count() % 2)
            return 1
        h = len(L) // 2
        need(h)
        return certify(L[:h]) + certify(L[h:])

    for V in start:
        if V in seen:
            continue
        L = [V]
        seen.add(V)
        n = 0
        r = 0
        for S in L:
            for i, a, b, c, e in moves(sorted(S)):
                n += 1
                U = S - {a, b} | {c, e}
                need(len(U) == 48)
                if U in seen:
                    continue
                Z = list(reductions(U))
                if Z:
                    need(len(Z) == 1)
                    x, y, z = Z[0]
                    need(U - {x, y} | {z} == base)
                    r += 1
                    boundary.add(U)
                else:
                    seen.add(U)
                    L.append(U)
        hist[len(L), n, r] += 1
        certs += certify(L)
        inc += n
        back += r
    need(len(seen) == 12729 and back == 12972)
    splits = len(T) * 3 * ((1 << 15) - 1)
    print(
        "444 plus",
        len(start),
        "core",
        len(seen),
        sorted(hist.items()),
        "degrees",
        inc,
        "exit",
        back,
        "boundary",
        len(boundary),
        "splits",
        splits,
        "certificates",
        certs,
    )


def anchor_job(item):
    s, L = item
    d, C, B, cross = anchor_info
    bad = defaultdict(set)

    def certify(Q, L, s):
        R = Q.copy()
        for i, t in L:
            for x in cols(d, t, i):
                add(R, x)
        if red(C, R):
            return
        if len(L) == 1:
            bad[s].add(L[0])
            return
        h = len(L) // 2
        certify(Q, L[:h], s)
        certify(Q, L[h:], s)

    Q = protected(d, s, B, C)
    certify(Q, sorted(cross), s)
    certify(Q, sorted(L - cross), s)
    return s, bad[s]


def changed(J, s, t, q):
    for a in q:
        for i in range(3):
            for b in J[i, a[i]]:
                if b != s and b != t:
                    yield i, a, b
                    yield i, b, a
    for a, b in permutations(q, 2):
        for i in range(3):
            if a[i] == b[i]:
                yield i, a, b


def keys(a):
    x, y, z = a
    return ((0, y, z), (1, x, z), (2, x, y))


def pf(tag, T, d, M, C, B):
    # Record cross blocks enough for all PF incidences. Test batches per anchor.
    base = frozenset(T)
    J = defaultdict(list)
    for u in T:
        for i in range(3):
            J[i, u[i]].append(u)
    H = list(moves(T))
    extra = defaultdict(set)
    bad = defaultdict(set)
    # Dictionary of seed pairs sharing two legs with a proposed term.
    K = {k for u in T for k in keys(u)}
    out = set()
    Pcount = PFcount = PRed = dead = paths = 0
    Pset = set()
    # On a disjoint flip only the two new products can introduce new reductions.
    edit = [(a, b, c, e, keys(c) + keys(e)) for i, a, b, c, e in H]
    for a, b, c, e, ks in edit:
        need(not list(reductions(base - {a, b} | {c, e})))

    def count_reduces(P, a, b, c, e):
        nonlocal paths
        U = P - {a, b} | {c, e}
        need(len(U) == len(P))
        for x, y, z in reductions(U):
            need(x != y)
            paths += 1
            out.add(U - {x, y} | {z})

    def block(i, a, b, s=None, t=None):
        u = change(a, (i + 1) % 3, b[(i + 1) % 3])
        u = change(u, i, 1)
        if s is not None:
            u = tuple(
                x if j == i or x != s[j] ^ t[j] else t[j] for j, x in enumerate(u)
            )
            if any(u[j] == s[j] for j in range(3) if j != i):
                return None
        if (i, *u[:i], *u[i + 1 :]) in K:
            return None
        return (i, u)

    cross = set(block(i, a, b) for i, a, b, c, e in H) - {None}

    def necessary(s, t, q):
        for i, a, b in changed(J, s, t, q):
            c, e = flip(i, a, b)
            if all(c + e):
                z = block(i, a, b, s, t)
                if z:
                    yield z, block(i, a, b)

    for s, t, q in plusses(T):
        P = base - {s, t} | set(q)
        need(len(P) == len(T) + 1)
        Pset.add(P)
        Pcount += 1
        isred = bool(next(reductions(P), None))
        PRed += isred
        keysQ = {k for u in q for k in keys(u)}
        for a, b, c, e, ks in edit:
            if a == s or a == t or b == s or b == t:
                continue
            PFcount += 1
            if isred or not keysQ.isdisjoint(ks):
                count_reduces(P, a, b, c, e)
        for i, a, b in changed(J, s, t, q):
            c, e = flip(i, a, b)
            if not all(c + e):
                dead += 1
                continue
            PFcount += 1
            z = block(i, a, b, s, t)
            if z:
                extra[s].add(z)
            count_reduces(P, a, b, c, e)
    need(Pcount == len(Pset))
    del Pset
    global anchor_info
    anchor_info = d, C, B, cross
    with mp.get_context("fork").Pool(6) as pool:
        bad = {
            s: Z
            for s, Z in pool.imap(anchor_job, [(s, extra[s]) for s in T], chunksize=1)
            if Z
        }
    del anchor_info
    # A failed relaxation is retried without the full slices.
    retries = 0
    for s, t, q in plusses(T):
        if s not in bad:
            continue
        L = (bad[s] & cross) | {
            raw for z, raw in necessary(s, t, q) if z in bad[s] and raw
        }
        if not L:
            continue
        Q = B.copy()
        for a in q:
            for x in cols(d, a):
                add(Q, x)
        for i, a in L:
            R = Q.copy()
            for x in cols(d, a, i):
                add(R, x)
            need(red(C, R))
            retries += 1
    print(
        tag,
        "P distinct, reducible, PF, zero-producing, PFR, endpoints, retries",
        Pcount,
        PRed,
        PFcount,
        dead,
        paths,
        len(out),
        retries,
    )


# Binary cancellations from zero restrictions of the 444 tensor.
def lines():
    D = set()
    for x, y in combinations(range(1, 16), 2):
        h = tuple(sorted((x, y, x ^ y)))
        if h not in D:
            D.add(h)
            yield (
                h[:2],
                tuple(
                    z
                    for z in range(1, 16)
                    if all((z & t).bit_count() % 2 == 0 for t in h)
                )[:2],
            )


def projects():
    T = tuple(map(tuple, DATA["444"]))
    for i in range(3):
        for a, b in lines():
            f = lambda x: sum(
                ((x & (t << (4 * j))).bit_count() % 2) << (2 * j + k)
                for k, t in enumerate(a)
                for j in range(4)
            )
            g = lambda y: sum(
                ((y & (sum(1 << (j + 4 * r) for r in bits(t)))).bit_count() % 2)
                << (4 * k + j)
                for k, t in enumerate(b)
                for j in range(4)
            )
            S = [(f(t[i]), g(t[(i + 1) % 3]), t[(i + 2) % 3]) for t in T]
            yield [t for t in S if all(t)]


def proj2():
    for S in projects():
        for m in [5, 6]:
            for start in range(8):
                for j in range(8):
                    A = [
                        (x, y, z)
                        for x, y, z in S
                        if x & (((1 << m) - 1) << start | ((1 << m) - 1) >> (8 - start))
                        and y & (((1 << m) - 1) << j | ((1 << m) - 1) >> (8 - j))
                    ]
                    if len(A) < 16:
                        continue
                    for k in range(16):
                        n = 5 + (k % 2)
                        U = tuple(
                            (
                                ((x | x << 8) >> start) & ((1 << m) - 1),
                                ((y | y << 8) >> j) & ((1 << m) - 1),
                                ((z | z << 16) >> k) & ((1 << n) - 1),
                            )
                            for x, y, z in A
                            if (z | z << 16) >> k & ((1 << n) - 1)
                        )
                        if 16 <= len(U) <= 27 and tuple(
                            len(basis(z)) for z in zip(*U)
                        ) == (m, m, n):
                            yield U, (m, m, n)


def upper():
    D = Counter()
    for S, d in proj2():
        D[d] += 1
        m, c = planes2(d, S)
        need(not m and not red(c, tangent(d, S)))
    print("zero restrictions", sorted(D.items()))
    need(sum(D.values()) == 50487)


def endpoints():
    # Diagonal examples in ASTRA119 section 3.
    S = []
    D = 0
    for x in range(1, 8):
        I = [j for j in range(7) if not (x & (j + 1)).bit_count() % 2]
        m = sum(1 << j for j in I)
        S.append((x, m, m))
        S.extend((x, 1 << j, m ^ (1 << j)) for j in I)
    d = 3, 7, 7
    for j in range(7):
        D |= col(d, (j + 1, 1 << j, 1 << j))
    M, C = planes2(d, S)
    need(not M and len(S) == 28 and (C & D).bit_count() % 2)
    need(all(not (x & D).bit_count() % 2 for t in S for x in cols(d, t)))
    labels = [(1, b, -i) for b in [0, -1] for i in range(3)] + [(0, 1, 0), (0, 1, -1)]
    X = []
    for i in range(3):
        X.extend(
            [
                ((i, 0, 1), {i: 1, 3 + i: -1, 6: -1}),
                ((i, 1, 1), {i: -1, 3 + (i - 1) % 3: 1, 7: 1}),
            ]
        )
    X.extend([((0, 1, 0), {0: 1, 1: 1, 2: 1}), ((1, 1, 0), {3: -1, 4: -1, 5: -1})])
    L = []
    for x, a in X:
        L.append(
            (
                x,
                tuple(int(j in a) for j in range(8)),
                tuple(a.get(j, 0) for j in range(8)),
            )
        )
        for i in a:
            L.append(
                (x, unit3(8)[i], tuple(-a.get(j, 0) if i != j else 0 for j in range(8)))
            )
    need(len(L) == 32)
    total = 0
    for i, j, k in product(range(3), range(8), range(8)):
        s = sum(x[i] * y[j] * z[k] for x, y, z in L)
        need(s % 3 == 0)
        if j == k:
            total += s // 3 * labels[j][i]

    def value(x, y, z):
        return sum(
            a * b * sum(t * w for t, w in zip(x, l)) for a, b, l in zip(y, z, labels)
        )

    need(
        total % 3
        and all(
            value(*change(t, i, e)) % 3 == 0
            for t in L
            for i in range(3)
            for e in unit3(len(t[i]))
        )
    )
    print("endpoints", len(S), (C & D).bit_count() % 2, len(L), total % 3)


def indices(v):
    for i, x in enumerate(v.to_bytes((v.bit_length() + 7) // 8, "little")):
        if x:
            for j in bits(x):
                yield i * 8 + j


def times(v, c):
    return tuple(a * c % 3 for a in v)


def normal(v):
    return times(v, next((a for a in v if a), 1))


def plus(v, w, c=1):
    return tuple((a + c * b) % 3 for a, b in zip(v, w))


@cache
def unit3(n):
    return tuple(tuple(int(j == i) for j in range(n)) for i in range(n))


@cache
def points3(n):
    return tuple(
        sorted(
            (v for v in product(range(3), repeat=n) if any(v) and normal(v) == v),
            key=lambda v: v[::-1],
        )
    )


def left3(n, r):
    pts = points3(n)
    ids = {v: i for i, v in enumerate(pts)}
    U = unit3(n)
    ui = tuple(ids[u] for u in U)
    group = []
    for i in range(n):
        j = (i + 1) % n
        group.append(
            tuple(ids[normal(v[:i] + (2 * v[i] % 3,) + v[i + 1 :])] for v in pts)
        )
        group.append(
            tuple(
                ids[
                    normal(
                        tuple(
                            v[j] if a == i else v[i] if a == j else v[a]
                            for a in range(n)
                        )
                    )
                ]
                for v in pts
            )
        )
    exch = defaultdict(list)
    for x, v in enumerate(pts):
        for i, c in enumerate(v):
            if c and v not in U:
                # put v into position i and express the old unit and others in that basis
                w = plus(U[i], v, -1)
                g = tuple(ids[normal(plus(y, w, c * y[i]))] for y in pts)
                need(g[x] == ui[i] and len(set(g)) == len(pts), "exchange")
                exch[x].append((g, ui[i]))
    lookup = {}
    for q in combinations_with_replacement(range(len(pts)), r - n):
        if q in lookup:
            continue
        ref = tuple(sorted(q + ui))
        todo = [q]
        lookup[q] = ref
        while todo:
            h = todo.pop()

            def mark(s):
                key = tuple(sorted(s))
                if key not in lookup:
                    lookup[key] = ref
                    todo.append(key)

            for g in group:
                mark(g[t] for t in h)
            for x in set(h):
                for g, i in exch[x]:
                    tmp = list(h)
                    tmp.remove(x)
                    mark([g[i]] + [g[t] for t in tmp])
        yield ref, lookup


def right3(n, r):
    def rec(d, lab, V, free):
        if len(V) == r:
            yield V, free
            return
        if d < n:
            yield from rec(d + 1, lab + (d,), V + (unit3(n)[d],), free)
        if n - d >= r - len(V):
            return
        for x in points3(d):
            used = {}
            for t, c in zip(lab, x):
                if c:
                    used.setdefault(t, c)
            if 2 in used.values():
                continue
            l = next(iter(used))
            yield from rec(
                d,
                tuple(l if t in used else t for t in lab),
                V + (x + (0,) * (n - d),),
                free + (len(V),),
            )

    yield from rec(0, (), (), ())


def powers3(n):
    v = 1
    for i in range(n):
        yield v
        v *= 3


@cache
def extend(n, prefix, v):
    e = unit3(n)[next(j for j in range(n) if len(prefix) == 3**j)]
    return prefix + tuple(
        (plus(u, v, c), plus(w, e, c)) for c in (1, 2) for u, w in prefix
    )


def better3(n, y, lookup):
    pts = points3(n)
    ids = {v: i for i, v in enumerate(pts)}
    ref = tuple(sorted(y))
    masks = []
    for x in range(len(pts)):
        mask = 0
        for i in range(len(y)):
            if x == y[i]:
                continue
            prefix = (((0,) * n, (0,) * n),)
            b = dict(prefix)
            extra = []
            d = 0
            for j, h in enumerate(y):
                v = pts[x if i == j else h]
                if v in b:
                    extra.append(ids[normal(b[v])])
                else:
                    prefix = extend(n, prefix, v)
                    b = dict(prefix)
                    d += 1
            if d == n and lookup[tuple(sorted(extra))] < ref:
                mask |= 1 << i
        masks.append(mask)
    return masks


def packed(v):
    pos = neg = 0
    for i, x in enumerate(v):
        if x % 3 == 1:
            pos |= 1 << i
        if x % 3 == 2:
            neg |= 1 << i
    return pos, neg


def insert3(B, h):
    p, m = h
    while p | m:
        i = (p | m).bit_length() - 1
        if m >> i:
            p, m = m, p
        if i not in B:
            B[i] = p, m
            return
        b, a = B[i]
        z = ~(p | m)
        t = ~(a | b)
        p, m = (p & t) | (a & z) | (m & b), (m & t) | (b & z) | (p & a)


def ann3(B, N):
    for i in range(N):
        if i in B:
            continue
        p, m = 1 << i, 0
        for j in sorted(B):
            if j < i:
                continue
            a, b = B[j]
            c = (
                (a & m).bit_count()
                + (b & p).bit_count()
                - (p & a).bit_count()
                - (m & b).bit_count()
            ) % 3
            if c == 1:
                p |= 1 << j
            if c == 2:
                m |= 1 << j
        yield p, m


@cache
def outer3(y, z):
    return tuple(i * j for i in y for j in z)


@cache
def tangent3(y, z):
    return tuple(packed(outer3(e, z)) for e in unit3(len(y))) + tuple(
        packed(outer3(y, e)) for e in unit3(len(z))
    )


def dot3(v, w):
    a, b = v
    p, m = w
    return (
        (p & a).bit_count()
        + (m & b).bit_count()
        - (a & m).bit_count()
        - (b & p).bit_count()
    ) % 3


def solve3(Y, Z, events):
    a, n = len(Y[0]), len(Z[0])
    L = [outer3(y, z) for y, z in zip(Y, Z)]
    T = [tangent3(y, z) for y, z in zip(Y, Z)]
    W = {}
    for v in L:
        insert3(W, packed(v))
    need(len(W) == len(L), "ternary independence")
    equations = []
    fail = False
    for s, x in events:
        v = [0] * (a * n)
        for j, t in enumerate(s):
            if t:
                for i, h in enumerate(L[j]):
                    v[i] += t * h
        i = x.index(1)
        z = tuple(h % 3 for h in v[n * i : n * (i + 1)])
        P = outer3(x, z)
        need(any(z) and all((u - h) % 3 == 0 for u, h in zip(v, P)), "ternary purity")
        B = W.copy()
        for g in tangent3(x, z):
            insert3(B, g)
        if len(B) == a * n:
            continue
        k = packed((u - h) // 3 for u, h in zip(v, P))
        for f in ann3(B, a * n):
            c = dot3(k, f)
            if c:
                fail = True
            equations.append((s, f, c))
    if not fail:
        return 0
    E = {}
    for s, f, c in equations:
        row = [c]
        for t, G in zip(s, T):
            if t:
                row.extend(t * dot3(g, f) for g in G)
            else:
                row.extend([0] * (a + n))
        insert3(E, packed(row))
    need(0 not in E, ("ternary obstruction", Y, Z))
    return 1


@cache
def echelon(n, k):
    if not k:
        return ((),)
    if n < k:
        return ()
    return tuple(
        [tuple(v + (0,) for v in row) for row in echelon(n - 1, k)]
        + [
            tuple(v + (0,) for v in row) + (x + (1,),)
            for row in echelon(n - 1, k - 1)
            for x in product(range(3), repeat=n - 1)
            if all(not x[max(i for i, t in enumerate(v) if t)] for v in row)
        ]
    )


def planes(R):
    full = (1 << len(R)) - 1

    def vec(row, j, c):
        b = bytes(int(x[j] == c) for x in row)
        return sum(int.from_bytes(b[k::8], "little") << k for k in range(8))

    base = [[(vec(row, j, 1), vec(row, j, 2)) for j in range(5)] for row in zip(*R)]
    work = [full] * 6561
    for j in range(5):

        def visit(r, idx, p, m):
            if r == 8:
                work[idx] &= ~(p | m)
                return
            b, a = base[r][j]
            z = ~(p | m)
            t = ~(a | b)
            visit(r + 1, idx, p, m)
            visit(
                r + 1,
                idx + pow3[r],
                (p & t) | (b & z) | (m & a),
                (m & t) | (a & z) | (p & b),
            )
            visit(
                r + 1,
                idx + 2 * pow3[r],
                (p & t) | (a & z) | (m & b),
                (m & t) | (b & z) | (p & a),
            )

        visit(0, 0, 0, 0)
    return work


pow3 = tuple(powers3(8))


def prep3(a):
    L = list(left3(a, 8))
    for y, g in L:
        c = Counter(y)
        if max(c.values()) < 5:
            Y = tuple(sorted(y, key=lambda x: (-c[x], x)))
            yield tuple(sorted(c.values(), reverse=True)), Y, better3(a, Y, g)


P5 = points3(5)
ix5 = {x: i for i, x in enumerate(P5)}
I5 = bytes(range(121))


def actions5():
    return tuple(
        bytes(ix5[normal(x[:i] + ((x[i] + x[j]) % 3,) + x[i + 1 :])] for x in P5)
        for i in range(5)
        for j in range(5)
        if i != j
    )


@cache
def spaces5(m):
    D = {}
    for H in echelon(5, m):
        v = tuple(
            sorted(
                ix5[
                    normal(
                        tuple(sum(c * y for c, y in zip(v, col)) % 3 for col in zip(*H))
                    )
                ]
                for v in points3(m)
            )
        )
        D[bytes(v)] = tuple(normal(h) for h in H)
    return D


@cache
def subflags(G, m, last):
    if not G:
        return tuple((H, ()) for H in spaces5(m).values())
    seen = set()
    out = []
    for v, H in spaces5(m).items():
        if v in seen:
            continue
        seen.add(v)
        st = set()
        todo = [v]
        tab = {v: I5}
        while todo:
            s = todo.pop()
            for g in G:
                u = bytes(sorted(g[i] for i in s))
                if u not in seen:
                    seen.add(u)
                    if not last:
                        tab[u] = bytes(g[i] for i in tab[s])
                    todo.append(u)
                elif not last and len(st) < 12:
                    h = tab[u]
                    k = bytes(h.index(g[i]) for i in tab[s])
                    if k != I5:
                        st.add(k)
        out.append((H, tuple(sorted(st))))
    return tuple(out)


def flags5(p, square):
    limit = p[0] - 1 if square and p[1] == 1 and p[0] <= 2 else 99

    def rec(G, V, i):
        if i == len(p):
            yield V
            return
        for H, K in subflags(G, p[i], i + 1 == len(p)):
            W = V + H
            if limit == 99 or len(W) - len(set(W)) <= limit:
                yield from rec(K, W, i + 1)

    return rec(actions5(), (), 0)


def clean3(V):
    # list of coefficients of all linear combinations with row directions and signs
    return tuple(sum(v * w % 3 * p for v, w, p in zip(V, s, pow3)) for s in points3(8))


@cache
def ratios(V):
    return clean3(V)


def masksfast(a, y, wh, bad):
    r = len(y)
    ok = wh[0] if a == 3 else full_span
    P = points3(a)
    A = list(zip(*(P[i] for i in y)))
    events = []
    keys = [ratios(v) for v in A]
    neg = {(j, i): ratios(plus(A[j], A[i], -1)) for j in range(a) for i in range(j)}
    pos = {(j, i): ratios(plus(A[j], A[i])) for j in range(a) for i in range(j)}
    for t, s in enumerate(points3(r)):
        use = sum(1 << i for i, w in enumerate(s) if w)
        if use.bit_count() < 2:
            continue
        live = ok
        for i, key in enumerate(keys):
            z = live & wh[key[t]]
            m = live ^ z
            live = z
            if not m:
                continue
            todo = [(m, (0,) * i + (1,))]
            for j in range(i + 1, a):
                q = wh[keys[j][t]], wh[neg[j, i][t]], wh[pos[j, i][t]]
                todo = [
                    (z, b + (k,))
                    for u, b in todo
                    for k, h in enumerate(q)
                    if (z := u & h)
                ]
                if not todo:
                    break
            for m, x in todo:
                if bad[P.index(x)] & use:
                    ok ^= m
                else:
                    events.append((s, x, m))
            if not live:
                break
        ok ^= live
        if not ok:
            return 0, []
    at = [ok] + [0] * 5
    for s, x, m in events:
        for j in range(5, 0, -1):
            at[j] |= at[j - 1] & m
    ok = at[-1]
    edges = [
        ([j for j, t in enumerate(s) if t], v) for s, x, m in events if (v := m & ok)
    ]
    reached = [ok] + [0] * 7
    for _ in range(7):
        old = reached[:]
        for ix, v in edges:
            h = 0
            for i in ix:
                h |= reached[i]
            h &= v
            for i in ix:
                reached[i] |= h
        if reached == old:
            break
    for h in reached:
        ok &= h
    return ok, events


def runrow(args):
    a, y, bad = args
    ok, E = masksfast(a, y, wh, bad)
    ixs = {i: [] for i in indices(ok)}
    for s, x, m in E:
        for i in indices(ok & m):
            ixs[i].append((s, x))
    Y = tuple(points3(a)[i] for i in y)
    adj = sum(solve3(Y, R[i], H) for i, H in ixs.items())
    return a, len(ixs), adj


def run8():
    global R, wh, full_span
    G = defaultdict(list)
    for a in (3, 4):
        for p, y, bad in prep3(a):
            G[p].append((a, y, bad))
    totals = Counter()
    for p, rules in sorted(G.items(), reverse=True):
        if p[1] == 1 and p[0] <= 2:
            R = [v for v, f in right3(5, 8) if p[0] == 1 or v[0] != v[1]]
        else:
            R = list(flags5(p, False))
        wh = planes(R)
        # For 4 by 5 retain exactly the lists of right rank five.
        # Count the kernel elements in parallel at every list position.
        count = [0] * 13
        for h in wh:
            i = 0
            while h:
                h, count[i] = h & count[i], h ^ count[i]
                i += 1
        full_span = wh[0]
        for i, h in enumerate(count):
            full_span &= h if 27 >> i & 1 else ~h
        with mp.get_context("fork").Pool(min(9, len(rules))) as pool:
            res = list(pool.imap_unordered(runrow, rules))
        for a in (3, 4):
            section = [(n, m) for k, n, m in res if k == a]
            n = sum(x for x, y in section)
            m = sum(y for x, y in section)
            print(a, p, len(R), len(section), n, m, flush=True)
            totals[a] += n
            totals[-a] += m
        del R, wh
    print("ternary systems", sorted(totals.items()))
    need(totals[3] == 82064 and totals[-3] == 7240)


def worker(job):
    import io, contextlib

    stream = io.StringIO()
    with contextlib.redirect_stdout(stream):
        tag, kind = job
        T = tuple(map(tuple, DATA[tag]))
        d, M = target(tag)
        C = planes2(d, T)[1]
        B = tangent(d, T)
        if kind == "upper":
            upper()
        elif kind == "direct":
            direct(T, d, M, C, B, tag)
        elif kind == "cube":
            cube(T, d, M, C, B)
        elif kind == "gl":
            gl445(T, d, M, C)
        elif kind == "walk":
            walk555(T, d, M, C, B)
        elif kind == "radius":
            radius(tag, T, d, M, C, B)
        else:
            need(False)
    return stream.getvalue()


def run_pf():
    for tag in ["445", "555"]:
        T = tuple(map(tuple, DATA[tag]))
        d, M = target(tag)
        pf(tag, T, d, M, planes2(d, T)[1], tangent(d, T))


def main():
    small()
    endpoints()
    need(len(DATA) == 20)
    for tag, X in sorted(DATA.items()):
        audit(tag, tuple(map(tuple, X)))
    print("20 trace targets, 17 exact signings")
    jobs = [
        ("444", "upper"),
        ("444", "direct"),
        ("444", "cube"),
        ("445", "direct"),
        ("445", "gl"),
        ("445", "radius"),
        ("555", "direct"),
        ("555", "radius"),
        ("555", "walk"),
    ]
    proc = mp.get_context("fork").Process(target=run_pf)
    proc.start()
    with mp.get_context("fork").Pool(9) as pool:
        series = pool.map_async(worker, jobs)
        proc.join()
        need(proc.exitcode == 0)
        for s in series.get():
            print(s, end="")
    run8()


if __name__ == "__main__":
    main()
