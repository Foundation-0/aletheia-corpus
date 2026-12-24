"""Build the one-page roadmap. Needs ReportLab, Poppler and the fonts listed below.

Run python3 scripts/roadmap.py. Set MURPH_FONTS to a directory of static TTFs
if the Source Sans 3, Source Serif 4 and Roboto Mono families are elsewhere.
"""
import math
import os
from pathlib import Path
import subprocess

from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / 'output/pdf/murph-roadmap.pdf'
OUTPUT.parent.mkdir(parents=True, exist_ok=True)
FONTS = Path(os.environ.get('MURPH_FONTS', '/Library/Fonts'))
for name, file in {
    'body': 'SourceSans3-Regular', 'bold': 'SourceSans3-SemiBold',
    'heavy': 'SourceSans3-Bold', 'title': 'SourceSerif4-SemiBold',
    'roman': 'SourceSerif4-Regular', 'math': 'SourceSerif4-Italic',
    'mono': 'RobotoMono-Medium',
}.items():
    pdfmetrics.registerFont(TTFont(name, str(FONTS / (file + '.ttf'))))

W, H = 792, 1224
ink, paper, gold, soft = '#0B1C2A', '#FFF8E9', '#FFBD67', '#D1DEE5'
navy, blue, ochre = '#102B3D', '#126479', '#A84515'
rule, faint = '#CFC8B9', '#B1C8D2'
c = Canvas(str(OUTPUT), pagesize=(W, H), pageCompression=1)
c.setTitle('The Murph Conjecture | A proof in three hands')
c.setSubject('The thought experiment behind the conjecture, a worked example and the open proof-length question')
c.setAuthor('The Murph Conjecture')
c.setCreator('scripts/roadmap.py')
c.setLineCap(1)

def rect(x, y, w, h, color):
    c.setFillColor(HexColor(color))
    c.rect(x, H-y-h, w, h, fill=1, stroke=0)

def line(x, y, x2, y2, color, width=1):
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(color))
    c.line(x, H-y, x2, H-y2)

def circle(x, y, r, color, width=1, fill=None):
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(color))
    if fill:
        c.setFillColor(HexColor(fill))
    c.circle(x, H-y, r, stroke=1, fill=int(bool(fill)))

def label(x, y, value, font='body', size=18, color=ink, align='left', space=0, limit=None):
    # Surround a variable with * for a math italic inside ordinary type.
    runs = [(s, 'math' if i % 2 else font) for i, s in enumerate(value.split('*')) if s]
    width = sum(pdfmetrics.stringWidth(s, f, size) for s, f in runs)
    width += space * (sum(len(s) for s, _ in runs)-1)
    x -= {'left': 0, 'center': width/2, 'right':width}[align]
    if x < 0 or x + width > W or (limit and width > limit):
        print(f'Check width {width:.1f} at {x:.1f}, {y} (limit {limit}) for {value}')
    t = c.beginText(x, H-y)
    t.setFillColor(HexColor(color))
    t.setCharSpace(space)
    for s, f in runs:
        assert all(pdfmetrics.getFont(f).face.charToGlyph.get(ord(ch)) for ch in s), s
        t.setFont(f, size)
        t.textOut(s)
    c.drawText(t)

def dial(x,y,r,face,ticks,hand):
    def polar(t,d):
        return x+r*d*math.sin(math.pi*t/30), y-r*d*math.cos(math.pi*t/30)
    circle(x,y,r, ticks, 1.1,face)
    circle(x,y,.955*r, ticks, .4)
    for i in range(60):
        line(*polar(i,.74 if i%5==0 else .85), *polar(i,.89),ticks,1.65 if i%5==0 else .55)
    for t,d,b in ((51,.49,3.1),(10,.63,2),(35,.8,1.15)):
        line(*polar(t,0 if t!=35 else -.2),*polar(t,d),ticks if t!=35 else hand,b)
    circle(x,y,2.2,hand,1,hand)

def heading(num,y,text):
    label(38,y-2,num,'mono',14,ochre,space=.8)
    label(76,y,text,'title',25,ink,limit=670)

def smalltext(y,text):
    label(76,y,text,'body',17.6,navy,limit=678)

rect(0,0,W,H,ink)
label(40,32,'THE THOUGHT EXPERIMENT BEHIND','mono',12.5,gold,space=1.7)
label(38,83,'The Murph Conjecture','title',49,paper,limit=609)
dial(706,72,46,ink,'#FFD69D','#F08145')
label(40,111,'Inspired by *Interstellar*, we ask what can reach Murph by deduction alone.', 'body',17.5,soft,limit=610)
label(40,143,'Murph wants to prove that *n* is even. She has three ticks left.', 'bold',20.5,paper,limit=712)
label(40,167,'One equation fits per tick. Each system can replace three equations with the one shown.', 'body',17,soft,limit=712)
c.drawImage(str(ROOT / 'assets/watch-triptych.png'),0,H-180-264,width=792,height=264)
for i, (name, eq) in enumerate([
    ('MURPH','*w* + *x* = *n*'), ('TARS','*x* + *y* = *n* + 2'), ('COOPER','*y* + *w* = *n* + 4')]):
    cx = 132+264*i
    label(cx,468,('S₁','S₂','S₃')[i] + '  ·  ' + name,'bold',17,gold,'center',1)
    label(cx,506,eq,'roman',27,paper,'center')
    if i:
        line(264*i,453,264*i,512,'#42505A',.75)
rect(0,528,W,430,paper)
heading('01',565,'The same proof takes fewer ticks together.')
smalltext(592,'Everyone can cite nine basic equations in three groups. Each shortcut covers one group.')
for y, who, total, arithmetic, color in [
    (642, 'Murph alone', 7, '1 + 3 + 3', ochre),
    (695, 'All three', 3, '1 + 1 + 1', blue),
]:
    label(76, y, who, 'bold', 20)
    label(214, y, arithmetic, 'mono', 17, navy)
    for slot in range(total):
        rect(350 + 40 * slot, y-18, 33, 20, color)
    label(747, y, f'{total} ticks', 'heavy', 21, color, 'right')
c.setDash(3,3)
line(466.5,618,466.5,703,ink,1.3)
c.setDash()
label(477,691,'Deadline','body',15.5,navy)
line(38,719,754,719,rule,.9)
heading('02',753,'Why does Murph need seven ticks alone?')
smalltext(779,'Murph can cite her own shortcut in one tick. For each of the other two groups, she must')
smalltext(801,'send all three equations. Omit even one and the equations she sends still allow *n* = 7.')
label(76,829,'TARS and Cooper each save her two ticks by supplying their own shortcut.','heavy',18.8,blue)
line(38,850,754,850,rule,.9)
heading('03',884,'Three equations settle it.')
smalltext(910,'Add them to get 2(*w* + *x* + *y*) = 3*n* + 6. The left side is even, so *n* must be even.')
smalltext(932,'The clock measures how long the proof takes to send. Everyone has unlimited time to think.')

label(40,986,'04    THE FULL CONJECTURE    /    6.2    /    OPEN','mono',12,gold,space=1.4)
label(38,1023,'Could all three be needed for a short proof?','title',32,paper,limit=720)
label(40,1051,'The watch is an example. The full conjecture counts bits. Every pair can prove the result.','body',17.8,soft,limit=712)
label(40,1074,'Everyone can read the entire certificate. Each pair may find a different proof.','body',17.8,soft,limit=712)
label(40,1105,'The conjecture says yes. Fix any sound polynomial-time checker. For each integer *k* ≥ 1,','body',17.8,paper,limit=712)
label(40,1128,'some Boolean tautology has a joint certificate of length *m*, yet the best pair needs more than','body',17.8,paper,limit=712)
label(40,1151,'(*m* + 2)','body',17.8,paper)
label(91,1143,'*k*','body',12.7,paper)
label(103,1151,'bits to prove that same tautology. Both lengths include the statement.','body',17.8,paper,limit=645)
line(40,1170,752,1170,'#445766',.8)
label(40,1196,'For each checker, the joint theory must also prove the gap for all exponents at once.','bold',17.5,gold,limit=712)
c.showPage()
c.save()
subprocess.run(['pdftoppm', '-singlefile', '-scale-to-x', '2172', '-scale-to-y', '-1', '-png',
                str(OUTPUT), str(ROOT / 'assets/murph-roadmap')],check=True)
