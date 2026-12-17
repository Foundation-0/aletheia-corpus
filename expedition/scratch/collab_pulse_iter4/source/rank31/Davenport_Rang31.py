#!/usr/bin/env python3
"""Davenport-Projekt · Andreas Volkmann · 13. Dezember 2026
Paket 10 · zwei vollständige Zeugen für Rang 31

Es gilt d(E_2 × C_3^r) = 2r+11 für alle r >= 31. Hier ist E_2 die
extraspezielle Gruppe der Ordnung 243 und des Exponenten drei.
Der Existenzbeweis bei 31 ist computergestützt. Die obere Schranke
und die Fortsetzung sind rein mathematisch.

Aufruf mit Python ab 3.10 ohne Zusatzpakete. Assertions aktiv lassen.
Ohne Argumente werden zwei verschiedene 73-stellige Listen A und B
jeweils auf zwei Wegen geprüft. --json liefert die erste Originalliste.
--json --zeuge B gibt die zweite aus. --rang R mit R>=31 liefert die
entsprechende Fortsetzung mit zwei neuen Zentralstellen je Dimension.

Jede Zeile enthält 35 Raumziffern gefolgt von genau einer Höhenziffer.
Die ersten vier Raumziffern sind physisch, die übrigen 31 zentral.
Alle Rechnungen erfolgen modulo drei. Für v,w im Raum ist das Produkt
(v,h)(w,k) = (v+w,h+k+2*(v1*w2-v2*w1+v3*w4-v4*w3)).

Beide Listen haben 47 Einzelplätze und 13 Paare. Acht der
Einzelplätze haben nichtzentrales Bild. In der Liste A verwenden
die Stellen 20 und 26, 22 und 25 sowie 27 und 34 gegenüber 35
entgegengesetzte Vorzeichen. In B sind es die Stellen 21 und 27,
23 und 26 sowie 28 und 34 gegenüber 35. Die beiden Listen unterscheiden
sich unter anderem durch die Größe ihrer kürzesten nichtleeren
raumneutralen Masken. Die Höhen aller Paarplätze sind null.
Keine der folgenden Prüfungen benötigt die heuristische Suche, das
Stufenmodell oder einen früheren Beweis für kleinere Gruppenränge.

Prüfung I eliminiert die 35 Raumgleichungen von rechts. Der letzte
besetzte Index einer Zeile ist aus den vorigen Bits eindeutig bestimmt.
Der Wert 2 ist unzulässig. Auf den übrigen Stellen werden beide Bits
verfolgt. Jede nichtleere raumneutrale Originalauswahl erscheint genau
einmal. Die zentralen Faktoren dürfen an beliebigen Stellen stehen.
Sämtliche Reihenfolgen der nichtzentralen Faktoren werden überprüft.
Im rein zentralen Fall zählt die leere Permutation einmal.

Prüfung II benutzt eine andere Parametrisierung und multipliziert
obere Dreiecksmatrizen. Beide Prüfungen müssen dieselben Mengen von
Originalmasken liefern.

Seien u=(x1,x3), v=(x2,x4), z=h+2u·v über F_3. Diese Koordinaten
identifizieren E_2 mit der Gruppe der oberen Blockdreiecksmatrizen
der Blockgrößen 1,2,1 mit Einheitsdiagonale, u und v unmittelbar
über der Diagonale und z oben rechts. Die Matrixmultiplikation
addiert u und v und ergibt z+z'+u·v'. Im h-System erhält man genau
h+h'+2(u·v'−u'·v). Die übrigen 31 Raumkoordinaten addieren sich.
Bei räumlicher Summe null ist das Produkt genau dann die Eins, wenn
oben rechts null steht.

Gleiche Raumzeilen werden zusammengefasst. Ein Paar erlaubt jede
Ziffer in F_3, ein Einzelplatz nur null und eins. Die 13 Paarspalten
und 22 Einzelspalten sind die Pivotspalten. Für die freien 25
Einzelbits werden alle 2^25 Möglichkeiten in zwei Hälften getestet.
Für jedes eingeschränkte Pivotbit und jeden Summanden der ersten
Hälfte gibt es genau einen verbotenen Rest der zweiten Hälfte.
Die Masken speichern restklassenweise alle Indizes der zweiten
Hälfte und entfernen exakt die verbotenen. Alle Realisierungen
jeder Paarziffer werden unabhängig nach Originalindices aufgelöst.
Bei der Multiplikation genügt jede Permutation der nichtzentralen
Positionen, weil die übrigen Positionen überall vertauscht werden dürfen.

Obere Schranke. Für eine räumliche Nullauswahl sind die Zeilensummen
der schiefsymmetrischen Paarungsmatrix null. Ihr Graph hat keine Blätter.
Zwei disjunkte Kanten liefern durch unabhängige Vertauschungen nebeneinander
gelegter Endpunkte alle drei Höhen. Bleiben Kanten ohne disjunktes Paar,
ist der Graph ein Dreieck mit Isolierten. Die drei zyklischen Paarungen
sind gleich und ungleich null, die möglichen Höhenkorrekturen sind ±1.
Bei Produkteinsfreiheit müssen nichtleere neutrale Masken also entweder
kantenlos mit additiver Höhe ungleich null sein oder genau ein solches
Dreieck bei additiver Höhe null besitzen.

Für 2m+4 Originalstellen mit m=r+4 seien L_j die m Raumgleichungen,
eta die Höhenform und C die Summe der quadratfreien Monome vom Grad 3
über alle Dreiecke. Auf dem Binärwürfel wäre bei Produkteinsfreiheit
(1-eta²-C) mal dem Produkt der (1-L_j²) genau der Indikator des Ursprungs.
Sein Grad ist höchstens 2m+3. Die alternierende Summe über den Würfel
verschwindet, weil jedem Monom eine Variable fehlt. Der Indikator hätte
Summe 1. Das beweist d(G_r) ≤ 2r+11.

Fortsetzung. Pro weiterer Dimension werden alle alten Stellen mit null
ergänzt und zwei Kopien ihres neuen zentralen Basisvektors der Höhe null
angehängt. Eine neutrale Maske kann keine dieser Kopien verwenden.
"""
from itertools import product, permutations, combinations
from collections import Counter
import json, argparse
if not __debug__:
    raise RuntimeError("Python ohne -O starten")
RANG=31
DATEN={}

DATEN["A"]="""
000012202000000002121111001010200010
000002002121212211000022010212201020
000022222200212221002211101121121120
000012112002212201001100121000121222
000010000000000000000000000000000000
000001112010000001000000001212100121
000001000000000000000000000000000000
000000120100121112000000110120021010
000000100000000000000000000000000000
000000011110121111211111011012101120
000000010000000000000000000000000000
000000001210212220212222002200201002
000000001000000000000000000000000000
000000000102212212121122102220121212
000000000100000000000000000000000000
000000000011121100002222002110000200
000000000010000000000000000000000000
000000000001212200001122221121111202
000000000001000000000000000000000000
010000000000001122121111100022121210
000000000000120020210000102221121000
022000000000122201122222002002000120
000000000000112100000000000000000001
000000000000100000000000000000000000
011000000000012100000000001001000000
020000000000010000000000000000000000
110100000000001000000000000000000000
000000000000000100000000000000000000
000000000000000010000000000000000000
000000000000000001121122001101000010
000000000000000001000000000000000000
000000000000000000110000102002120000
000000000000000000100000000000000000
110100000000000000010000001002000020
220200000000000000010000000000000000
000000000000000000001222112200222101
000000000000000000001000000000000000
000000000000000000000111001001020122
000000000000000000000100000000000000
000000000000000000000012000002000201
000000000000000000000010000000000000
001200000000000000000001000000000002
000000000000000000000001000000000000
000000000000000000000000101000210000
000000000000000000000000100000000000
000000000000000000000000010102201000
000000000000000000000000010000000000
000100000000000000000000001000000000
000100000000000000000000001000000000
002000000000000000000000000100000000
002000000000000000000000000100000000
020100000000000000000000000010000000
020100000000000000000000000010000000
011200000000000000000000000001000000
011200000000000000000000000001000000
100000000000000000000000000000100000
100000000000000000000000000000100000
200100000000000000000000000000010000
200100000000000000000000000000010000
202000000000000000000000000000001000
202000000000000000000000000000001000
101200000000000000000000000000000100
101200000000000000000000000000000100
220000000000000000000000000000000010
220000000000000000000000000000000010
112000000000000000000000000000000000
112000000000000000000000000000000000
221200000000000000000000000000000000
221200000000000000000000000000000000
210200000000000000000000000000000000
210200000000000000000000000000000000
121000000000000000000000000000000000
121000000000000000000000000000000000
"""

DATEN["B"]="""
000021110222000000120001111121120201
000010122011121000001102112000210002
000010221000212002121110220012002012
000002101011212000211111110120122102
000012210111000001120020110210201221
000010000000000000000000000000000000
000001202011112220002202222112010200
000001000000000000000000000000000000
000000111011221110001120112101001000
000000100000000000000000000000000000
000000011222221110212200111010100001
000000010000000000000000000000000000
000000001022112222211102111001210110
000000001000000000000000000000000000
000000000122000000121102220121210201
000000000100000000000000000000000000
000000000012000000001100000020000000
000000000010000000000000000000000000
000000000001112220000010220011101202
000000000001000000000000000000000000
010000000000121112211102112101210210
000000000000100000000000000000000000
022000000000012221122201221002120120
000000000000011210000000110001000100
000000000000010000000000000000000000
011000000000001210000000111002000102
020000000000001000000000000000000000
110100000000000100000000000000000000
000000000000000010000000000000000000
000000000000000001121122112202111211
000000000000000001000000000000000000
000000000000000000110010110201102102
000000000000000000100000000000000000
110100000000000000010010111201102122
220200000000000000010000000000000000
000000000000000000001200000000000200
000000000000000000001000000000000000
000000000000000000000100001000020020
000000000000000000000100000000000000
000000000000000000000011002102021000
000000000000000000000010000000000000
000000000000000000000001001000210000
000000000000000000000001000000000000
000000000000000000000000120002000201
000000000000000000000000100000000000
001200000000000000000000010000000002
000000000000000000000000010000000000
000100000000000000000000001000000000
000100000000000000000000001000000000
002000000000000000000000000100000000
002000000000000000000000000100000000
020100000000000000000000000010000000
020100000000000000000000000010000000
011200000000000000000000000001000000
011200000000000000000000000001000000
100000000000000000000000000000100000
100000000000000000000000000000100000
200100000000000000000000000000010000
200100000000000000000000000000010000
202000000000000000000000000000001000
202000000000000000000000000000001000
101200000000000000000000000000000100
101200000000000000000000000000000100
220000000000000000000000000000000010
220000000000000000000000000000000010
112000000000000000000000000000000000
112000000000000000000000000000000000
221200000000000000000000000000000000
221200000000000000000000000000000000
210200000000000000000000000000000000
210200000000000000000000000000000000
121000000000000000000000000000000000
121000000000000000000000000000000000
"""


def liste(r=RANG, zeuge="A"):
    if type(r)!=int or r<RANG:raise ValueError("Rang mindestens 31 erforderlich")
    rows=[list(map(int,s)) for s in DATEN[zeuge].split()]
    assert len(rows)==73 and all(len(row)==36 for row in rows)
    out=[v[:-1]+[0]*(r-RANG) for v in rows]
    for j in range(RANG+4,r+4):
        e=[0]*(r+4)
        e[j]=1
        out.extend([e,e.copy()])
    return dict(r=r,coordinates=out,height=[v[-1] for v in rows]+[0]*(2*(r-RANG)))

def check(obj):
    r,V,H=(obj[k] for k in ('r','coordinates','height'))
    if type(r)!=int or r<0: raise ValueError('Rang')
    n=2*r+11
    m=r+4
    if len(V)!=n or len(H)!=n or any(len(v)!=m for v in V):
        raise ValueError('Dimensionen')
    if any(type(x)!=int or x not in (0,1,2) for v in V+[H] for x in v):
        raise ValueError('Keine ternären Daten')
    print('Gruppenrang',r,'Raumdimension',m,'Originalstellen',n)
    # Elimination der m Gleichungen von rechts. Der letzte nichtverschwindende
    # Koeffizient jeder verbleibenden Gleichung erzwingt ein einzelnes Bit.
    equations={}
    for col in zip(*V):
        row=list(col)
        for j in range(n-1,-1,-1):
            if row[j]:
                if j in equations:
                    row=[(x-row[j]*y)%3 for x,y in zip(row,equations[j])]
                else:
                    equations[j]=[(row[j]*x)%3 for x in row]
                    break
    if len(equations)!=m: raise ValueError('Raumrang zu klein')
    # Mengenmasken nur für das schnellere Auswerten der bekannten Präfixe.
    eq={i:tuple(sum(1<<j for j in range(i) if row[j]==u) for u in (1,2))
        for i,row in equations.items()}
    active=[0]*(n+1)
    found=set()
    heights=Counter()
    lengths=Counter()
    geom=Counter()
    suffix=0
    while 2*suffix+2<=n and V[n-2*suffix-1]==V[n-2*suffix-2]:
        suffix+=1
    def visit(i,bits):
        active[i]+=1
        if i<n:
            if i in eq:
                p,q=eq[i]
                bit=((bits&q).bit_count()-(bits&p).bit_count())%3
                if bit!=2:visit(i+1,bits|(bit<<i))
            else:
                visit(i+1,bits)
                visit(i+1,bits|(1<<i))
            return
        if not bits:return
        found.add(bits)
        ids=[j for j in range(n) if (bits>>j)&1]
        if any(sum(V[j][a] for j in ids)%3 for a in range(m)):
            raise ValueError('Fehler in der Elimination')
        t=sum(H[j] for j in ids)%3
        # Die radikalen Stellen liefern nur die feste additive Höhe.
        # Die nichtzentralen Indizes werden in jeder Permutation geprüft.
        loc=[j for j in ids if any(V[j][:4])]
        lengths[len(ids)]+=1
        geom[len(loc)]+=1
        for perm in permutations(loc):
            a=b=c=d=0
            h=t
            for j in perm:
                x,y,z,w=V[j][:4]
                h+=2*(a*y-b*x+c*w-d*z)
                a+=x;b+=y;c+=z;d+=w
            h%=3
            if h==0:
                order=list(perm)+[j for j in ids if j not in loc]
                raise ValueError('Einswort (Indizes ab 1)',[j+1 for j in order])
            heights[h]+=1
    visit(0,0)
    print('Abschließende Paare',suffix,'Präfixlänge',n-2*suffix,'Präfixe inkl. leer',active[n-2*suffix])
    print('Besuchte Präfixe',sum(active),'Nichtleere neutrale Masken',active[-1]-1)
    print('Masken nach Anzahl nichtzentraler Stellen',sorted(geom.items()))
    print('Permutationen nach Endhöhe',sorted(heights.items()))
    print('Die Liste ist produkt-eins-frei.')
    return found

def halves(A):
 for bits in product(range(2),repeat=len(A[0])):
  yield bits,[(-sum(s*t for s,t in zip(row,bits)))%3 for row in A]

def check_matrix(obj):
 X=obj['coordinates'];h=obj['height']
 assert obj['r']==31 and len(X)==len(h)==73
 assert all(len(v)==35 for v in X) and all(all(type(x)is int and x in (0,1,2)for x in v)for v in X+[h])
 grouped={}
 for i,v in enumerate(X):grouped.setdefault(tuple(v),[]).append(i)
 col=sorted(grouped,key=lambda u:-len(grouped[u]))
 assert [len(grouped[u])for u in col]==[2]*13+[1]*47
 # Gauß-Elimination mit Paardaten zuerst
 R=[list(row)for row in zip(*col)];p=[]
 for j in range(len(col)):
  t=len(p)
  if t==len(R):break
  i=next((k for k in range(t,len(R))if R[k][j]),None)
  if i is None:continue
  p.append(j)
  R[t],R[i]=R[i],R[t]
  R[t]=[x*R[t][j]%3 for x in R[t]]
  for k,row in enumerate(R):
   if k!=t:R[k]=[(x-row[j]*y)%3 for x,y in zip(row,R[t])]
 assert len(p)==35 and p[:13]==list(range(13))
 f=[j for j in range(len(col))if j not in p]
 assert len(f)==25
 lo=list(halves([[row[j]for j in f[:12]]for row in R]))
 hi=list(halves([[row[j]for j in f[12:]]for row in R]))
 assert len(lo)*len(hi)==2**25
 forb=[[0]*3 for _ in R]
 for k,(_,y)in enumerate(hi):
  for i in range(13,35):forb[i][y[i]]|=1<<k
 U=[v[0]for v in X];V=[v[1]for v in X]
 W=[v[2]for v in X];Y=[v[3]for v in X]
 Z=[(h[j]+2*(U[j]*V[j]+W[j]*Y[j]))%3 for j in range(73)]
 nwords=0;seen=set();counts=Counter();orders=Counter()
 for a,u in lo:
  keep=(1<<len(hi))-1
  for i in range(13,35):keep&=~forb[i][(2-u[i])%3]
  while keep:
   k=(keep&-keep).bit_length()-1
   keep^=1<<k
   b,v=hi[k]
   digits=dict(zip(f,a+b))
   digits.update((j,(u[i]+v[i])%3)for i,j in enumerate(p))
   nwords+=1
   for chunks in product(*(combinations(grouped[c],digits[j])for j,c in enumerate(col))):
    ids=tuple(sorted(i for part in chunks for i in part))
    assert ids not in seen;seen.add(ids)
    if not ids:continue
    assert all(sum(X[i][j] for i in ids)%3==0 for j in range(35))
    active=[j for j in ids if any(X[j][:4])]
    counts[len(active)]+=1
    base=sum(Z[j]for j in ids)
    for perm in permutations(active):
     x=y=0;z=base
     for i in perm:
      z+=x*V[i]+y*Y[i]
      x+=U[i];y+=W[i]
     orders[z%3]+=1
     if z%3==0:raise ValueError('Produkt eins',perm,ids)
 assert ()in seen
 print('Rang 31, 73 Stellen, Raumrang 35, Kerndimension 38')
 print('Nichtleere Wörter',nwords-1,'Originalmasken',len(seen)-1,'Verteilung',dict(counts))
 print('Anordnungen',sum(orders.values()),'Höhen',dict(orders),'Einsprodukte',orders[0])
 return seen


def main():
    parser=argparse.ArgumentParser(description="Zwei Zeugen von Rang 31 und ihre Fortsetzungen")
    parser.add_argument("--rang",type=int,default=31)
    parser.add_argument("--zeuge",choices=["A","B"])
    parser.add_argument("--json",action="store_true")
    args=parser.parse_args()
    if args.json:
        print(json.dumps(liste(args.rang,args.zeuge or "A"),separators=(',',':')))
        return
    for label in ([args.zeuge] if args.zeuge else ["A","B"]):
        print("Zeuge",label)
        obj=liste(31,label)
        found=check(obj)
        other=check_matrix(obj)
        assert min(s.bit_count() for s in found)=={"A":9,"B":12}[label]
        assert len(found)==298 and {sum(1<<j for j in t) for t in other}==found|{0}
        print("Beide Verfahren bestätigen dieselben 298 nichtleeren neutralen Masken.")
        ext=liste(args.rang,label)
        assert len(ext["coordinates"])==len(ext["height"])==2*args.rang+11
        assert [v[:35] for v in ext["coordinates"][:73]]==obj["coordinates"]
        assert not any(any(v[35:]) for v in ext["coordinates"][:73])
        assert ext["height"]==obj["height"]+[0]*(2*(args.rang-31))
        for k,row in enumerate(ext["coordinates"][73:]):
            assert row==[int(i==35+k//2) for i in range(args.rang+4)]
    print("Damit gilt d(E_2 × C_3^r) = 2r+11 für alle r >= 31.")

if __name__=="__main__":main()
