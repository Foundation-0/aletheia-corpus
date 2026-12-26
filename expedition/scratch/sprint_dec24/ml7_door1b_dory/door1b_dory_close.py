"""Offline Dory 2 four-loop BF16, fake quantization and per-loop KV experiments."""

import os, math, json, time, gc, hashlib, itertools, argparse, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["TRITON_DEFAULT_FP_FUSION"] = "1"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
HUB = Path(os.path.expanduser("~/.cache/huggingface/hub"))
D = (
    HUB
    / "models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be"
)
import torch as t
from torch.nn import functional as F
from safetensors import safe_open
from tokenizers import Tokenizer

t.set_num_threads(4)
BF = t.bfloat16
SEEDS = [319, 577, 1231, 2459, 4903]


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


import ast, subprocess, sys
import re
from jinja2.sandbox import ImmutableSandboxedEnvironment

TASKS = [
    ("Six ducks each eat three pellets. The bowl started with fifty pellets. How many remain?", 32),
    (
        "Lia has 24 stickers. She gives half to a friend and uses five on a card. How many does she keep?",
        7,
    ),
    (
        "A taxi charges 4 dollars plus 3 dollars per mile. How much change in dollars from 30 for six miles?",
        8,
    ),
    (
        "Eight tables each seat four guests. Five seats are empty. Two guests then leave. How many guests remain?",
        25,
    ),
    ("If f(x) = 2*x + 1, calculate f(f(3)).", 15),
    ("Solve for the integer x in 3*x + 7 = 34.", 9),
    ("If a = 5 and b = a + 2, what is b*b - a?", 44),
    (
        "Kai has two more keys than Mo. Mo has three times as many as Eve. Eve has four keys. How many does Kai have?",
        14,
    ),
    (
        "There are exactly three runners. Pat finishes before Sam and Sam finishes before Kim. How many runners finish before Kim?",
        2,
    ),
    ("What integer does Python print?\nx = 1\nfor i in [2, 3, 4]:\n    x += i\nprint(2*x)", 20),
    ("What integer does Python print?\na = [9, 2, 6, 1]\na.reverse()\nprint(a[1] + a[-1])", 15),
    (
        "What integer does Python print?\ndef double(n):\n    return n + n\nprint(double(7) - double(2))",
        10,
    ),
]
SUFFIX = "\nBe concise. Give only the integer as your final answer."
LIMIT = 1024
EOS = set(json.loads((D / "generation_config.json").read_text())["eos_token_id"])


def prompts():
    tok = Tokenizer.from_file(str(D / "tokenizer.json"))
    template = ImmutableSandboxedEnvironment(trim_blocks=True, lstrip_blocks=True).from_string(
        (D / "chat_template.jinja").read_text()
    )
    batch = []
    for query, _ in TASKS:
        text = template.render(
            messages=[dict(role="user", content=query + SUFFIX)],
            add_generation_prompt=True,
            enable_thinking=True,
            medium_effort=True,
        )
        require(text.endswith("<|im_start|>assistant\n<think>\n"), "thinking disabled")
        batch.append(tok.encode(text, add_special_tokens=False).ids)
    return tok, batch


def grade(text, end, gold):
    before, marker, final = text.partition("</think>")
    answer = final.strip()
    boxed = re.fullmatch(r"\\boxed\{(-?\d+)\}", answer)
    value = boxed[1] if boxed else answer
    return dict(
        final=answer,
        eos=end,
        closed=bool(marker),
        correct=bool(end in EOS and marker and value == str(gold)),
    )


# Original texts. Each calibration document contributes exactly 128 content tokens.
CAL = [
    """A public garden is often identified with its collection of plants, yet the paths can be equally revealing. An avenue of clipped trees suggests a visitor who arrives on foot and has time to look ahead. A narrow turn beside a hedge encourages a pause before the next view. When the southern gate of the garden was moved to make room for a road, the main walk lost much of its purpose. Gardeners left the old gravel in place and allowed the grass to advance from either side. Today a faint hollow marks the line along which several generations of Sunday visitors made their way to the fountain. From the steps of the conservatory the hollow is almost invisible, especially on a bright morning in spring.""",
    """The earliest accounts of the annual fair devote long passages to the wool trade. Buyers would inspect the fleeces under canvas and agree on a price before the bundles were taken to the weighing house. Later accounts give more space to the singers who performed in the square. This change has sometimes been taken as evidence that the fair was turning into a holiday. Another explanation is that the men who wrote the accounts had changed. Clerks employed by the town had once prepared a record for the council. Their successors supplied a weekly paper whose readers already knew what a fleece was worth. The songs appealed to an audience well beyond the district and could easily be printed on the back page of the paper.""",
    """By the time the first frost came the swallows were long gone. In the empty barn I could see the rims of their nests tucked into the angle between a beam and the roof. My aunt used to tell me that each nest was the work of a single afternoon. After watching the birds all June I knew how many journeys to the muddy edge of the pond went into the making of even the smallest cup. I climbed the ladder and held my hand under one of them. A pale feather drifted down from the rafters and settled on my sleeve. I left it there until I had crossed the yard and reached the door of the house, where the wind caught it again.""",
    """The shape of a loaf depends in part on the vessel in which the dough is left to rise. In many districts a shallow basket lined with cloth served this purpose. Flour dusted over the lining kept the surface from sticking and left a pattern that was still visible after baking. Some families marked the cloth with a row of raised stitches so that their bread could be picked out of a crowded oven. The practice survived the closing of the communal bakehouse. A baker on the north side of town still uses a linen square with a little star sewn into the middle. She says that customers ask for the loaf with the star whenever they are buying bread for a special occasion or a family gathering.""",
    """A dictionary of regional speech can preserve several names for an ordinary object and still leave the reader unsure which one to use. A word heard in a kitchen may sound strange on the floor of a workshop. A name used affectionately by a grandparent can seem rude in the mouth of a stranger. To capture some of these differences the editors began to collect whole conversations. They invited speakers to describe a familiar job while another person interrupted with questions. The resulting pages contain false starts and jokes as well as definitions. They also record the moment when a speaker sets aside a local expression and reaches for a term that someone from another district might know. Such choices seldom appear in a list of words alone.""",
    """At the far end of the apartment there was a room with no furniture except a piano. Nobody in the family played it. On wet evenings the children would lie on the carpet and listen to the sound of the upstairs neighbors moving chairs. Occasionally a loose string in the piano would answer a particularly heavy step with a thin metallic hum. One afternoon a tuner came to examine the instrument. He opened the lid and found a folded invitation to a dance wedged between two of the hammers. The date was still legible and so was the name of the hall. My mother recognized the address immediately and went to look for a photograph she had saved from her first winter in the city.""",
    """The long dry season gives the river plain a deceptive appearance of permanence. Cart tracks cut into the hard clay may remain sharp for months, and temporary shelters acquire fences and little yards. With the first sustained rain the channels begin to fill. Water follows the old tracks into the lower fields and spreads out in shallow sheets. Families who work the plain move their tools to higher ground and wait for the current to settle into a recognizable course. Only then can they tell which crossings will be usable and where a new landing might be built. A map drawn at the height of summer offers little guidance on either question until the season has turned again and the lowest ground is dry.""",
    """Many portrait painters kept a stock of unfinished backgrounds in the studio. A client could choose a velvet curtain, a glimpse of distant hills or a plain wall washed with warm light. The choice affected the way the sitter was placed in the frame. A figure beside an open window might turn slightly toward the landscape while a figure in front of a curtain usually faced the viewer directly. In a few surviving examples the outline of an earlier pose can be seen through a thin coat of paint. Such traces are particularly clear around the shoulders and hands. They offer a rare glimpse of the decisions made during a sitting and of the painter taking account of a change in the wishes of a client.""",
    """Consider a tank filled at a constant rate of three liters per minute. A drain removes one liter every two minutes. If the initial volume is twelve liters, a linear model gives V(t) = 12 + (3 - 0.5)t, with time in minutes. To find when the tank holds sixty liters, subtract the initial amount and divide by the net rate. The result is 48 / 2.5 = 19.2 minutes. This calculation assumes that both streams are continuous. If the drain opens only at discrete times, the volume is a sequence of rising segments with small jumps at the boundaries. Draw both graphs and mark the first time that each reaches the target volume.""",
    """Python provides the enumerate function for traversing a sequence together with its positions. The second argument sets the first label without changing the elements.
def numbered(lines):
    for n, line in enumerate(lines, 1):
        text = line.strip()
        if text:
            yield n, text

A blank line consumes a number even though the generator yields nothing for it. If the goal is to number only nonempty records, move the filter into a generator expression and pass the result to enumerate. For example, the input ["red", "", "blue"] would give the labels 1 and 3 in the first version and 1 and 2 in the second. Both versions can read from a file without storing its full contents in memory.""",
    """A triangular prism with base area A and height h has volume Ah. Take a right triangle with perpendicular sides of length six and eight centimeters. Its area is half the product of the sides, or twenty four square centimeters. Extruding this face through a distance of five centimeters gives a volume of one hundred and twenty cubic centimeters. To compute the surface area we also need the length of the hypotenuse. By the Pythagorean theorem this length is the square root of 36 + 64, which is ten. The three rectangular faces have combined area (6 + 8 + 10) times 5. Add the two triangular ends to obtain the total area in square centimeters.""",
    """A temperature sensor has a stable offset of two degrees and an independent random error on each reading. Subtracting two degrees corrects the offset. Taking an average reduces the random component provided the errors have finite variance and zero mean. If a single measurement has variance nine, then the average of nine independent measurements has variance one. The standard deviation of the average is therefore one degree. Repeating a measurement cannot remove an unknown constant offset. To estimate that quantity, compare the instrument with a reference at several known temperatures. Plot the differences against the reference readings and check for a trend before using a constant correction. An increasing difference would suggest a problem with the gain of the sensor as well.""",
    """Here is a short implementation of a stack with a bounded capacity in Python.
class Stack:
    def __init__(self, capacity):
        self.capacity = capacity
        self.items = []

    def push(self, item):
        if len(self.items) >= self.capacity:
            raise OverflowError("full")
        self.items.append(item)

    def pop(self):
        return self.items.pop()

The empty case is handled by the underlying list, which raises IndexError. Creating the list inside the constructor gives each instance its own storage. A class attribute would be shared across instances and could make a push on one stack visible to another. Test this by constructing two stacks, adding a string to the first, and checking the length of the second before calling pop.""",
    """An electric circuit contains a twelve volt source and two resistors connected in series. With resistances of four and eight ohms, the total resistance is twelve ohms. Ohm's law gives a current of one ampere in both elements. The voltage drops add to the supply voltage, as required by conservation of energy. When the same resistors are connected in parallel, each sees the entire supply voltage. The branch currents become three amperes and one and a half amperes. Adding the branch currents gives the total current supplied by the source. To check the result independently, calculate the equivalent resistance using the reciprocal sum and apply Ohm's law again to the entire network.""",
    """For a periodic signal with a period of five seconds the fundamental frequency is one fifth of a hertz. Sampling every half second yields ten samples per cycle. A discrete sequence can also be consistent with a higher frequency that advances by an additional complete turn between successive observations. This ambiguity is called aliasing. For example, a cosine at 2.2 hertz and one at 0.2 hertz have identical values at all times t = n / 2 for integer n. Substitute these times into cos(2 pi f t) and simplify the difference between the two phases. The difference is an integer multiple of a full revolution, so it disappears when the cosine is evaluated.""",
    """A list of pairs can be converted into a mapping from category names to lists of observations. In Python the setdefault method is convenient for a small example.
def collect(records):
    groups = {}
    for category, value in records:
        bucket = groups.setdefault(category, [])
        bucket.append(value)
    return groups

The expression for the empty list is evaluated on every iteration, even when an existing list is returned. For a large input a defaultdict can avoid constructing an unused value in that case. The running time is linear in the number of records under ordinary assumptions about dictionary operations. The output also grows linearly because every value appears in exactly one bucket. Within a bucket the order of arrival is preserved.""",
]
BLOCKS = [
    """On the morning of the auction, Rosa found an envelope taped to the underside of the kitchen table. She was on her knees looking for the brass foot that had come off one of the legs. Instead of the foot she saw her own name in a firm blue hand, the letters running uphill as if the writer had been in a hurry. She sat down on the floor to open it. Inside was a receipt for the table, dated the week before her parents were married, and a drawing of the room in which it had first stood. Someone had drawn six circles around the narrow rectangle and written a name in each. Two of the names were unfamiliar. Rosa took the paper out to the yard where her brother was carrying lamps down the steps of the porch. He put the lamps on the grass and studied the drawing for a moment. Then he turned it over. On the back was a list of things to buy for supper, beginning with a pound of onions and ending with a bottle of wine. He read the names again and laughed. They were the couple who had lived across the landing, he said. They had brought their own chairs.""",
    """In the town records the office of night watchman appears for the first time in a dispute over candles. The wardens of the eastern quarter claimed that their contribution to the common fund entitled them to a light at each end of the bridge. The treasurer replied that the fund paid for the wages of a man to walk the streets and that the provision of lights was a separate matter. For several years the argument surfaced whenever the council met to set the winter rate. A compromise was eventually reached under which the owners of houses facing the bridge agreed to hang lanterns outside their doors. In return they were excused from the duty of clearing mud from the approaches after a flood. The arrangement lasted until a new stone arch replaced the timber crossing. Recesses for lamps were built into the parapet and a small room at the western end was set aside for the storage of oil. An inventory drawn up shortly after the opening lists a stool, a pair of shears and a length of chain among the contents of this room. There is no further mention of candles in the surviving minutes of the council for that decade.""",
    """To replace the paper roll, release the catch on the right side of the cover and lift the cover until it rests against the stop. The supply spindle should now be visible just behind the print carriage. Pull the two retaining clips toward you and lift the spindle out by its ends. Slide off the empty tube and keep the loose collar in a safe place while you unwrap the new roll. The paper should feed from the bottom of the roll toward the front of the machine. Fit the collar against the edge of the roll without squeezing the paper. Lower the spindle into its bearings and press both clips back into position. Guide the free end of the paper under the black bar until it appears in the slot above the carriage. Turn the small wheel on the left by hand to draw a few inches through the slot. If the paper moves to one side, lift the bar and straighten the leading edge before continuing. Close the cover and hold the feed button down for a moment. A straight line of perforations should come to rest just above the cutting edge. Tear off the first sheet and check the alignment of the next one.""",
    """We had planned to spend the afternoon swimming, but the pool was closed and the sign on the gate gave no date for its reopening. My cousin suggested we take the bus to the last stop and see what was there. We had been riding that route for years without going farther than the cinema. Beyond it the street widened into a boulevard lined with young trees supported by wooden stakes. The houses grew smaller and farther apart. At the end of the line the driver parked beside a low brick building and went inside with his lunch. We followed a path through a patch of rough grass to a set of concrete steps. Below us lay an enormous field of sunflowers, all facing away from the road. From where we stood the backs of their heads looked like green plates. My cousin wanted a picture of the yellow side to send to our grandmother. By the time we had walked around the field and found a gap in the fence the bus had gone. We ate the peaches we had packed for the pool and waited in the shade of the building for the driver to come back.""",
    """For much of its working life the printing shop occupied a single floor above a dealer in musical instruments. The presses stood close to the outside wall where the joists were strongest. A row of tall windows gave the compositors enough light to read the small letters on the ends of the type. In the winter months an apprentice carried trays of finished pages downstairs to dry beside the stove in the shop below. The account books show that the printer paid part of his rent in the form of illustrated catalogues. A new edition was issued each autumn in time for the opening of the concert season. The illustrations were cut into blocks of pear wood and used again until a change in fashion made the instruments look old. Several blocks were later sold to a publisher of school books. A familiar engraving of a violin with a broken string can be traced from a catalogue of expensive Italian instruments to a lesson on the properties of sound. The small flaw in the block that produced the break appears in exactly the same place in both impressions. It is easiest to see under a magnifying glass held at a slight angle to the page.""",
    """Visitors arriving at the reserve in late autumn sometimes ask why so much fallen timber has been left beside the trail. A freshly fallen trunk looks like a waste of good wood, especially when the bark is still tight and there are leaves on the upper branches. Over the next few winters the bark will loosen and pockets of damp dust will collect in the cracks. Beetles will bore into the softened surface and birds will follow them, leaving little piles of chips at the base of the log. In places where the soil is thin a decaying trunk may offer the best available bed for a row of young trees. Their roots grow down around the sides of the log and spread into the earth beneath it. Long after the original trunk has disappeared the line of trees will remain, each standing on a small arch of exposed roots. Look for such a row on the left as you approach the bend in the stream. A short boardwalk leads to a viewing platform from which the arches are visible even when the ground between them is covered in ferns. The oldest tree in the row stands nearest the water.""",
    """A moving average of width k can be updated without summing the entire window each time a new sample arrives. Store the most recent samples in a queue and maintain their sum separately.
from collections import deque

def averages(samples, k):
    if k < 1:
        raise ValueError("positive width required")
    window = deque()
    total = 0
    for sample in samples:
        window.append(sample)
        total += sample
        if len(window) > k:
            total -= window.popleft()
        if len(window) == k:
            yield total / k

After the removal step the queue contains at most k entries. The running sum includes exactly those entries because each insertion and removal makes a corresponding change to total. The first output is produced when the queue fills. A sequence shorter than the requested width produces no output at all. For integer samples the additions and subtractions are exact in Python. Floating point inputs can accumulate rounding error over a long stream, particularly when the samples vary greatly in magnitude. One remedy is to recompute the sum from the stored window at regular intervals and compare the new value with the running estimate.""",
    """To determine the distance from a point to a line in the plane, choose a unit vector perpendicular to the line. The projection of any displacement along the line onto this vector is zero. Consequently the perpendicular component of the displacement from the point to a point on the line does not depend on which point on the line we choose. For a line given by ax + by + c = 0, a normal vector is (a, b). Its length is the square root of a squared plus b squared. Dividing by this length gives the required unit vector, provided at least one coefficient is nonzero. The distance from (u, v) is therefore the absolute value of au + bv + c divided by sqrt(a*a + b*b). For instance the point (2, 1) and the line 3x + 4y - 20 = 0 give a numerator of ten and a denominator of five. The distance is two units. Multiplying every coefficient of the equation by a nonzero constant changes both parts of the ratio by the same positive factor and leaves the distance unchanged.""",
    """A binary search for the first entry greater than or equal to a target can return a position even if the target itself is missing. The following version assumes that the input is in ascending order.
def lower_bound(values, target):
    low = 0
    high = len(values)
    while low < high:
        mid = (low + high) // 2
        if values[mid] < target:
            low = mid + 1
        else:
            high = mid
    return low

At the start of every iteration all entries before low are strictly smaller than the target. Every entry at or beyond high is at least as large as the target. Comparing the middle entry with the target lets us move one boundary while preserving both statements. The number of positions still under consideration decreases on every pass. When the boundaries meet, the two statements characterize the insertion position uniquely. If all entries are smaller than the target, the returned index equals the length of the sequence. If the target occurs several times, the index points to the first occurrence. For an empty sequence the loop body is skipped and the result is zero.""",
    """A ball dropped from rest falls a distance proportional to the square of the elapsed time when air resistance can be neglected and the acceleration is constant. Let g denote the magnitude of the acceleration and take downward motion as positive. The speed at time t is gt. The average speed between release and time t is half of this value because the speed increases linearly from zero. Multiplying by the duration gives a distance of g t^2 / 2. If the release height is H, the time to reach the ground is the positive square root of 2H / g. Doubling the height therefore increases the fall time by a factor of the square root of two. The impact speed can be found by substituting this time into the expression for speed. Squaring the result gives v^2 = 2gH. The same relation follows from conservation of mechanical energy by equating the loss of gravitational potential energy to the gain in kinetic energy. The mass cancels from the equation, consistent with the assumption that the acceleration is independent of the mass of the falling object.""",
    """Run length encoding replaces a sequence of identical symbols with a single symbol and a count. Decoding can proceed one pair at a time, which is useful when the expanded sequence is much larger than the input.
def decode_runs(pairs, limit):
    remaining = limit
    for symbol, count in pairs:
        if type(count) is not int or count < 1:
            raise ValueError("invalid run length")
        if count > remaining:
            raise ValueError("output too long")
        remaining -= count
        for _ in range(count):
            yield symbol

The limit applies to the total number of symbols produced across all runs. Checking each count against the original limit would allow several small runs to exceed the intended bound. Subtracting the count before entering the inner loop makes the remaining allowance explicit. A consumer that stops early will never trigger checks on later pairs because the generator advances only when another symbol is requested. If the entire input must be validated before any output is accepted, perform a separate pass over a reusable collection of pairs or write the output to temporary storage until the generator finishes successfully.""",
    """A square matrix represents a change of coordinates only when its columns are linearly independent. In two dimensions this condition has a simple geometric interpretation. Place the two column vectors at the origin and use them as adjacent sides of a parallelogram. The absolute value of the determinant is the area of that parallelogram. If the vectors lie on the same line, the area vanishes and the transformation maps the whole plane into a space of dimension at most one. For a concrete example take the columns (2, 1) and (1, 3). The determinant is 2 times 3 minus 1 times 1, or five. A region of area seven in the original plane is carried to a region of area thirty five. Exchanging the columns changes the sign of the determinant and reverses orientation while leaving the area factor unchanged. Applying the inverse transformation multiplies areas by one fifth. This reciprocal relation also follows from the product rule for determinants, since the product of a matrix and its inverse is the identity matrix and the determinant of the identity is one.""",
]


def split(tok):
    def encode(s):
        return tok.encode(s, add_special_tokens=False).ids

    cal = [encode(s)[:128] for s in CAL]
    blocks = [[1] + encode(s) for s in BLOCKS]
    require(len(cal) == 16 and all(len(x) == 128 for x in cal), "unbalanced CAL")
    require(len(blocks) == 12 and sum(len(x) - 1 for x in blocks) >= 2400, "short EVAL")
    return cal, blocks


BUDGET = 35328
BITS = 217055232
REF, RTN, CLIP = "BF16_REF", "W4_RTN", "D1B_CLIP_ONLY"
O, CROSS, KV = "D1B_O_DAMP", "D1B_CROSS_DAMP", "D1B_CROSS_DAMP_KV8"
ISO, UNIF, WIN = "NULL_ISO_CLIP", "NULL_UNIF_O", "NULL_WIN_FIXED"
RAND = [f"NULL_RAND_O_{s}" for s in SEEDS]
NULLS = [ISO, UNIF, WIN] + RAND
OUT = "results_door1b_dory.json"


def quantize(w, bits, h=None, floor=84, group=128):
    v = w.float().reshape(*w.shape[:-1], -1, group)
    cap = 2 ** (bits - 1) - 1
    s = v.abs().amax(-1, True) / cap
    s = t.where(s == 0, 1.0, s)

    def project(scale):
        return (v / scale).round().clamp_(-cap, cap)

    if h is not None:
        weights = h.view(1, -1, group)

        def loss(scale):
            return ((v - project(scale) * scale).square() * weights).sum(-1, True)

        best = loss(s)
        opt = s
        for f in range(98, floor - 1, -2):
            scale = s * (f / 100)
            err = loss(scale)
            opt = t.where(err < best, scale, opt)
            best = t.minimum(err, best)
        s = opt
    return project(s).to(t.int8).reshape_as(w), s


def unpack(pair, group=128):
    q, s = pair
    return (q.unflatten(-1, (-1, group)).float() * s).reshape_as(q).bfloat16()


def decoder_factory():
    import triton

    @triton.jit
    def restore(Q, S, W):
        i = tl.program_id(0) * 1024 + tl.arange(0, 1024)
        v = tl.load(Q + i).to(tl.float32) * tl.load(S + i // 128)
        tl.store(W + i, v)

    return restore


def restore_weight(pair):
    q, s = pair
    w = t.empty_like(q, dtype=BF)
    decoder[(q.numel() // 1024,)](q, s, w)
    return w


def pullback(a, inv, coeff):
    return 4 * (a.float() * inv).sum(0) * coeff


def row_score(w, q4, q6, h, g):
    delta = (w.float() - unpack(q4).float()).square() - (w.float() - unpack(q6).float()).square()
    return g * (h * delta).sum(1) / (2 * w.size(1))


def visits(i):
    return 4 if 14 <= i < 38 else 1


def label(k):
    return f"L{k[0]:02}.{k[1]}"


def select(scores, arm, strict=True):
    keys = [k for k in sorted(scores) if arm == CROSS or GROUPS[k[1]] == ("W_in" if arm == WIN else "O")]
    vals = [scores[k] for k in keys]
    lengths = list(map(len, vals))
    flat = t.cat(vals)
    take = t.zeros_like(flat, dtype=t.bool)
    if arm == UNIF:
        base, extra = divmod(BUDGET, len(vals))
        for j, (mask, v) in enumerate(zip(take.split(lengths), vals)):
            mask[v.argsort(stable=True, descending=True)[: base + int(j < extra)]] = True
    elif arm in RAND:
        gen = t.Generator().manual_seed(SEEDS[RAND.index(arm)])
        take[t.randperm(len(flat), generator=gen)[:BUDGET]] = True
    else:
        costs = t.cat(
            [t.full_like(x, 4 if k[1] == "down" else 1, dtype=t.int64) for k, x in zip(keys, vals)]
        )
        order = flat.argsort(descending=True, stable=True)
        if strict:
            # With both equalities, 4d+n = d+n = BUDGET forces d=0.
            take[order[costs[order] == 1][:BUDGET]] = True
        else:
            remaining = BUDGET
            price = costs.tolist()
            for j in order.tolist():
                if price[j] <= remaining:
                    take[j] = True
                    remaining -= price[j]
                    if not remaining:
                        break
    return dict(zip(keys, take.split(lengths)))


def histogram(masks):
    rows = {label(k): int(v.sum()) for k, v in masks.items()}
    family = {g: 0 for g in ("O", "QKV", "W_in", "W_down")}
    region = dict(pre=0, loop=0, post=0)
    bits = 0
    for k in masks:
        n = rows[label(k)]
        i, typ = k
        family[GROUPS[typ]] += n
        region["pre" if i < 14 else "loop" if i < 38 else "post"] += n
        bits += n * 2 * (12288 if typ == "down" else 3072)
    return dict(
        per_layer=rows,
        by_family=family,
        region=region,
        rows=sum(rows.values()),
        bits=bits,
        mask_sha256=digest(
            b"".join(label(k).encode() + masks[k].numpy().tobytes() for k in sorted(masks))
        ),
    )


def summarize(stats, lengths):
    a = stats.double().cpu()
    require(t.isfinite(a).all().item(), "nonfinite score")

    def means(z):
        return dict(tokens=len(z), **dict(zip(("nll", "kl", "top1"), z.mean(0).tolist())))

    cut = sum(lengths[:6])
    return dict(
        pooled=means(a),
        prose=means(a[:cut]),
        stem=means(a[cut:]),
        blocks=[means(x) for x in a.split(lengths)],
    )


def permutation(delta):
    # One-sided paired randomization. Include the observed assignment and exact ties.
    num = [x.as_integer_ratio() for x in delta]
    scale = max(q for _, q in num)
    vals = [p * (scale // q) for p, q in num]
    totals = [0]
    for x in vals:
        totals += [a + x for a in totals]
    return sum(a <= 0 for a in totals) / len(totals)


def comparisons(arms, chosen):
    out = {}
    for name in NULLS:
        out[name] = {}
        for m in ("kl", "nll"):
            dif = [
                (y[m] - x[m]) * x["tokens"] for x, y in zip(arms[chosen]["blocks"], arms[name]["blocks"])
            ]
            out[name][m] = dict(
                delta_null_minus_candidate=arms[name]["pooled"][m] - arms[chosen]["pooled"][m],
                block_wins=sum(v > 0 for v in dif),
                sign=signp(dif),
                permutation=permutation(dif),
            )
    for m in ("kl", "nll"):
        for group, tag in ((NULLS, "all8"), (RAND, "seeds5")):
            for test in ("sign", "permutation"):
                ps = holm([out[k][m][test] for k in group])
                for k, p in zip(group, ps):
                    out[k][m][test + "_holm_" + tag] = p
    return out


def summary_data(r):
    cal, ev = split(r.tok)

    def sha(x):
        return digest(json.dumps(x, separators=(",", ":")).encode())

    return dict(
        cal_sha256=sha(cal),
        cal_lengths=list(map(len, cal)),
        eval_sha256=sha(ev),
        eval_lengths=[len(x) - 1 for x in ev],
        gen_sha256=sha(r.prompts),
        tasks=TASKS,
        chat_sha256=digest((D / "chat_template.jinja").read_bytes()),
        max_new_tokens=LIMIT,
        eos=sorted(EOS),
        snapshot=D.name,
        thinking=True,
        medium_effort=True,
        decoding="greedy",
    )


def holm(ps):
    out = [0.0] * len(ps)
    high = 0.0
    for j, i in enumerate(sorted(range(len(ps)), key=ps.__getitem__)):
        high = max(high, min(1.0, (len(ps) - j) * ps[i]))
        out[i] = high
    return out


def signp(m):
    n = sum(x != 0 for x in m)
    return sum(math.comb(n, i) for i in range(sum(x > 0 for x in m), n + 1)) / 2**n


def kernel_factory():
    global tl
    import triton
    import triton.language as tl

    @triton.jit
    def recurrence(Q, K, V, Decay, Beta, State, Y, Lengths, T):
        b = tl.program_id(0)
        h = tl.program_id(1)
        j = tl.arange(0, 16) + 16 * tl.program_id(2)
        i = tl.arange(0, 64)
        ptr = State + ((b * 96 + h) * 64 + i[:, None]) * 32 + j[None, :]
        s = tl.load(ptr)
        L = tl.load(Lengths + b)
        for u in range(L):
            a = b * T + u
            s = s * tl.load(Decay + a * 96 + h)
            for m in tl.static_range(3):
                k = tl.load(K + ((a * 3 + m) * 8 + h // 12) * 64 + i)
                v = tl.load(V + ((a * 3 + m) * 96 + h) * 32 + j).to(tl.float32)
                e = (v - tl.sum(s * k[:, None], 0)) * tl.load(Beta + (a * 3 + m) * 96 + h).to(tl.float32)
                s = s + k[:, None] * e[None, :]
            q = tl.load(Q + (a * 8 + h // 12) * 64 + i)
            tl.store(Y + (a * 96 + h) * 32 + j, tl.sum(s * q[:, None], 0))
        tl.store(ptr, s)

    return recurrence


def recur(q, k, v, a, b, state, lengths):
    B, T = q.shape[:2]
    y = t.zeros((B, T, 3072), device="cuda", dtype=BF)
    kernel[(B, 96, 2)](
        q.contiguous(),
        k.contiguous(),
        v.contiguous(),
        a.contiguous(),
        b.contiguous(),
        state,
        y,
        lengths,
        T,
        num_warps=2,
    )
    return y


def norm(x, eps=1e-5):
    return x * t.rsqrt(x.square().mean(-1, keepdim=True) + eps)


def unit(x):
    return x * t.rsqrt(x.square().sum(-1, keepdim=True) + 1e-6)


def check_kernel():
    def rand(*shape):
        return t.randn(*shape, device="cuda")

    q = unit(rand(2, 7, 8, 64)) / 8
    k = unit(rand(2, 7, 3, 8, 64))
    v = rand(2, 7, 3, 96, 32).bfloat16()
    a = rand(2, 7, 96).sigmoid()
    b = rand(2, 7, 3, 96).bfloat16().sigmoid()
    s = rand(2, 96, 64, 32)
    ref = s.clone()
    y = recur(q, k, v, a, b, s, t.tensor([7, 7], device="cuda", dtype=t.int32))
    z = []
    for u in range(7):
        ref *= a[:, u, :, None, None]
        for m in range(3):
            key = k[:, u, m].repeat_interleave(12, 1).unsqueeze(-1)
            e = (v[:, u, m].float() - (ref * key).sum(2)) * b[:, u, m, :, None]
            ref += key * e.unsqueeze(2)
        z.append((ref * q[:, u].repeat_interleave(12, 1).unsqueeze(-1)).sum(2))
    err = (s - ref).abs().max().item()
    dy = (y.float() - t.stack(z, 1).flatten(2)).abs().max().item()
    require(err < 2e-6 and dy < 0.001, "GDP mismatch")
    return dict(state_max=err, readout_vs_fp32_max=dy)


def pad(batch):
    return t.nn.utils.rnn.pad_sequence([t.tensor(row) for row in batch], batch_first=True)


def metric(x, labels, ref):
    logp = x.float().log_softmax(-1)
    nll = -logp.gather(1, labels[:, None]).squeeze(1)
    if ref is None:
        return t.stack((nll, t.zeros_like(nll), t.ones_like(nll)), 1)
    p = ref.float().log_softmax(-1)
    kl = (p.exp() * (p - logp)).sum(-1)
    match = (ref.argmax(-1) == x.argmax(-1)).float()
    return t.stack((nll, kl, match), 1)


GROUPS = {
    "up": "W_in",
    "down": "W_down",
    "q": "QKV",
    "k": "QKV",
    "v": "QKV",
    "o": "O",
    "out": "O",
    "z": "GDP_gate",
    "a": "GDP_gate",
    "b": "GDP_gate",
}


def linear(x, w, key):
    return F.linear(x, w[key + ".weight"], w.get(key + ".bias"))


class Runner:
    def __init__(self):
        self.tok, self.prompts = prompts()
        self.w = {}
        for path in sorted(D.glob("*.safetensors")):
            with safe_open(path, framework="pt", device="cpu") as f:
                for name in f.keys():
                    self.w[name.removeprefix("model.")] = f.get_tensor(name)
        self.layers = []
        for i in range(52):
            pre = f"layers.{i}."
            self.layers.append({k[len(pre) :]: v for k, v in self.w.items() if k.startswith(pre)})
        self.static = {
            k: v.cuda() for k, v in self.w.items() if k.startswith(("loop_", "state_", "norm_f"))
        }

        def sinus(u):
            th = u[:, None] * t.exp(-math.log(100) * t.arange(128, device="cuda") / 128) * 100
            return t.cat([th.cos(), th.sin()], 1)

        p = t.arange(1, 5, device="cuda") / 4
        h = t.cat([sinus(p), sinus(t.ones_like(p))], 1).bfloat16()
        self.c = linear(
            F.silu(linear(h, self.static, "loop_conditioner.mlp.0")),
            self.static,
            "loop_conditioner.mlp.2",
        )
        self.traces = {}
        self.h = {}
        self.ref = []

        self.trace_mode = False
        self.kvbits = False
        self.ready = [
            {k: v.cuda() if 14 <= i < 38 or not k.startswith("mixer.") else v for k, v in layer.items()}
            for i, layer in enumerate(self.layers)
        ]

    def calibrate(self):
        self.trace_mode = True
        self.gates = {}
        self.cal, self.ev = split(self.tok)
        for start in (0, 8):
            self.forward(pad(self.cal[start : start + 8]), [128] * 8)
        self.trace_mode = False
        self.ready = []
        t.cuda.empty_cache()
        require(len(self.h) == 231 and len(self.traces) == 23 and len(self.gates) == 29, "trace coverage")

    def build(self, mode, lam=1.0, floor=84):
        # Keep the candidate codebooks on the host between arms.
        self.ready = []
        self.codes = {}
        self.scores = {}
        t.cuda.empty_cache()
        total = sum(map(len, self.cal))
        for (i, typ), d in sorted(self.h.items()):
            key = (i, typ)
            raw = self.layers[i][f"mixer.{typ}_proj.weight"]
            n = visits(i)
            iso = t.ones_like(d)
            h = d / total
            h = h + lam * h.mean()
            if typ == "down":
                h = iso * n
            if mode == ISO:
                h = iso
            if mode == RTN or (mode != ISO and GROUPS[typ] == "GDP_gate"):
                h = None
            mixed = mode == CLIP and h is not None
            g = 1.0
            if typ == "up":
                g = self.traces[i] / total
            elif GROUPS[typ] == "O":
                g = self.gates[i] / n
            pairs = {b: [] for b in ([4, 6] if mixed else [4])}
            scores = []
            for j, chunk in enumerate(raw.split(512)):
                w = chunk.cuda()
                q4 = quantize(w, 4, h, floor)
                pairs[4].append(tuple(a.cpu() for a in q4))
                if mixed:
                    q6 = quantize(w, 6, h, floor)
                    pairs[6].append(tuple(a.cpu() for a in q6))
                    gg = g[j * 512 : j * 512 + len(w)] if isinstance(g, t.Tensor) else g
                    scores.append(row_score(w, q4, q6, h, gg).cpu())
            self.codes[key] = {b: tuple(t.cat(a) for a in zip(*v)) for b, v in pairs.items()}
            if scores:
                self.scores[key] = t.cat(scores)
                require(t.isfinite(self.scores[key]).all().item(), "invalid scores")

    def prepare(self, masks):
        self.ready = []
        t.cuda.empty_cache()
        scales = hashlib.sha256()
        for i, layer in enumerate(self.layers):
            ready = {}
            for name, raw in sorted(layer.items()):
                if name.startswith("mixer.") and name.endswith("_proj.weight"):
                    k = (i, name[6:-12])
                    code = self.codes[k]
                    q, s = code[4]
                    if k in masks and masks[k].any():
                        idx = masks[k]
                        q, s = q.clone(), s.clone()
                        q[idx], s[idx] = code[6][0][idx], code[6][1][idx]
                    scales.update(s.numpy().tobytes())
                    ready[name] = (q.cuda(), s.cuda())
                else:
                    ready[name] = raw.cuda()
            self.ready.append(ready)
        return scales.hexdigest()

    def evaluate(self, ref=False):
        self.generating = False
        stats = []
        lengths = [len(x) - 1 for x in self.ev]
        offset = 0
        for j in (0, 6):
            lens = lengths[j : j + 6]
            ids = pad(self.ev[j : j + 6])
            x = self.forward(ids[:, :-1], lens)
            valid = self.valid
            target = ids[:, 1:][valid.cpu()].cuda()
            hidden = x[valid]
            head = self.w["lm_head.weight"].cuda()
            for k, y in enumerate(hidden.split(64)):
                logits = F.linear(y, head)
                stats.append(
                    metric(
                        logits, target[k * 64 : k * 64 + len(y)], None if ref else self.ref[offset].cuda()
                    )
                )
                if ref:
                    self.ref.append(logits.cpu())
                offset += 1
            del head, x, hidden
        return summarize(t.cat(stats), lengths)

    def layer(self, x, i, c, slot):
        w = {k: restore_weight(v) if isinstance(v, tuple) else v.cuda() for k, v in self.ready[i].items()}
        u = norm(x.float()).bfloat16() * w["norm.weight"]
        if c is not None:

            def cond(name):
                return linear(c, w, "loop_conditioning." + name)

            u = (1 + cond("gamma_head")) * u + cond("beta_head")
            u = u + linear(
                cond("adapter_gate") * linear(u, w, "loop_conditioning.down_proj"),
                w,
                "loop_conditioning.up_proj",
            )
            gate = 1 + cond("gate_head")

        def proj(typ, z):
            if self.trace_mode:
                if typ in ("o", "out"):
                    g = 1.0 if c is None else gate.float().square()
                    self.gates[i] = self.gates.get(i, 0) + g * (B * T / sum(map(len, self.cal)))
                d = z[self.valid].float().square().sum(0)
                self.h[i, typ] = self.h.get((i, typ), 0) + d
            return F.linear(z, w["mixer." + typ + "_proj.weight"])

        B, T = x.shape[:2]
        if "mixer.up_proj.weight" in w:
            z = proj("up", u)
            a = z.relu().square()
            out = proj("down", a)
            if self.trace_mode:
                # RMS-normalized residual metric with local ReLU² pullback, including post-gate.
                down = w["mixer.down_proj.weight"].float()
                if c is not None:
                    down *= gate.float()[:, None]
                coeff = down.square().sum(0)
                inv = (x[self.valid].float().square().mean(-1, True) + 1e-5).reciprocal()
                score = pullback(a[self.valid], inv, coeff)
                self.traces[i] = self.traces.get(i, 0) + score
        elif "mixer.o_proj.weight" in w:
            q, k, v = [proj(name, u).view(B, T, -1, 128).transpose(1, 2) for name in ("q", "k", "v")]
            mask = None
            if self.kvbits:
                pairs = []
                for y in (k, v):
                    codes, scale = quantize(y, 8, group=32)
                    pair = (codes, scale.half())
                    self.kv_count += y.numel()
                    self.kv_error.append((y.float() - unpack(pair, 32).float()).square().sum())
                    pairs.append(pair)
                if self.decode:
                    pairs = [
                        tuple(t.cat((a, b), 2) for a, b in zip(old, new))
                        for old, new in zip(self.cache[slot], pairs)
                    ]
                    mask = self.mask[:, None, None, :]
                if self.generating:
                    self.cache[slot] = pairs
                k, v = [unpack(pair, 32) for pair in pairs]
            elif self.decode:
                oldk, oldv = self.cache[slot]
                k = t.cat([oldk, k], 2)
                v = t.cat([oldv, v], 2)
                mask = self.mask[:, None, None, :]
            if self.generating and not self.kvbits:
                self.cache[slot] = (k.contiguous(), v.contiguous())
            y = F.scaled_dot_product_attention(
                q, k, v, attn_mask=mask, is_causal=not self.decode, enable_gqa=True
            )
            out = proj("o", y.transpose(1, 2).reshape(B, T, -1))
        else:
            z = proj("z", u)
            mix = t.cat([proj(name, u) for name in ("v", "k", "q")], -1)
            if self.decode:
                prev, state = self.cache[slot]
            else:
                prev = mix.new_zeros(B, 3, 11264)
                state = t.zeros(B, 96, 64, 32, device="cuda")
            window = t.cat([prev, mix], 1)
            if self.generating:
                idx = self.lengths[:, None] + t.arange(3, device="cuda")
                self.cache[slot] = (window[t.arange(B, device="cuda")[:, None], idx], state)
            taps = w["mixer.conv1d.weight"][:, 0].float()
            y = mix.float() * taps[:, 3]
            for lag in (1, 2, 3):
                y += window[:, 3 - lag : 3 - lag + T].float() * taps[:, 3 - lag]
            v, k, q = F.silu(y).bfloat16().split([9216, 1536, 512], -1)
            q = unit(q.float().view(B, T, 8, 64)) / 8
            k = unit(k.float().view(B, T, 3, 8, 64))
            decay = (
                -w["mixer.A_log"].float().exp()
                * F.softplus(proj("a", u).float() + w["mixer.dt_bias"].float())
            ).exp()
            b = proj("b", u).sigmoid()
            y = recur(q, k, v, decay, b, state, self.lengths)
            y = norm((y.float() * F.silu(z.float())).view(B, T, 8, 384)).reshape_as(z)
            out = proj("out", (y * w["mixer.norm.weight"].float()).bfloat16())
        return x + (out if c is None else gate * out)

    def forward(self, ids, lens, decode=False):
        self.decode = decode
        self.lengths = t.tensor(lens, device="cuda", dtype=t.int32)
        self.valid = t.arange(ids.shape[1], device="cuda")[None, :] < self.lengths[:, None]
        if not decode:
            self.cache = {}
            self.mask = self.valid
        else:
            self.mask = t.cat([self.mask, self.valid], 1)
        x = self.w["embed_tokens.weight"][ids].cuda()
        for i in range(14):
            x = self.layer(x, i, None, i)
        original = state = x
        for j, c in enumerate(self.c):

            def seam(name):
                return linear(c, self.static, "loop_seam." + name)

            inp = state + original
            x = inp
            if j:
                x = norm(inp.float()).bfloat16() * self.static["loop_seam.entry_norm.weight"]
                x = (1 + seam("entry_gamma")) * x + seam("entry_beta") + seam("input_mix") * original
            for i in range(14, 38):
                x = self.layer(x, i, c, (i, j))
            step = linear(inp, self.static, "state_update.proj").sigmoid() * F.softplus(
                self.static["state_update.base_alpha_raw"]
            )
            new = state + step * (x - state)
            state = state + (int(j == 0) + seam("exit_gate")) * (new - state)
        x = state
        for i in range(38, 52):
            x = self.layer(x, i, self.c[-1], i)
        return norm(x.float()).bfloat16() * self.static["norm_f.weight"]

    def generate(self):
        self.generating = True
        batch = self.prompts
        lens = list(map(len, batch))
        start = time.monotonic()
        x = self.forward(pad(batch), lens)
        last = x[t.arange(len(batch)), [n - 1 for n in lens]]
        head = self.w["lm_head.weight"].cuda()
        answers = [[] for _ in batch]
        ends = [None] * len(batch)
        for step in range(1, LIMIT + 1):
            token = F.linear(last, head).argmax(-1).cpu()
            for i, v in enumerate(token.tolist()):
                if ends[i] is None:
                    if v in EOS:
                        ends[i] = v
                    else:
                        answers[i].append(v)
            if step % 64 == 0:
                print(
                    step,
                    ends.count(None),
                    round(time.monotonic() - start, 2),
                    t.cuda.max_memory_reserved(),
                    flush=True,
                )
            if all(ends) or step == LIMIT:
                break
            last = self.forward(token[:, None], [1] * len(batch), True)[:, 0]
        results = []
        for ids, end, (_, gold) in zip(answers, ends, TASKS):
            text = self.tok.decode(ids, skip_special_tokens=False)
            results.append(
                dict(
                    **grade(text, end, gold),
                    tokens=len(ids) + int(end is not None),
                    raw=text,
                    token_ids=ids,
                )
            )
        self.cache = {}
        self.generating = False
        return dict(
            correct=sum(q["correct"] for q in results), tasks=results, seconds=time.monotonic() - start
        )


def save(path, obj):
    tmp = ROOT / (path + ".tmp")
    tmp.write_text(json.dumps(obj, indent=2, allow_nan=False) + "\n")
    tmp.replace(ROOT / path)


def run(data):
    start = time.monotonic()
    data["gdp"] = check_kernel()
    r = Runner()
    data["dataset"] = summary_data(r)
    data["arms"] = arms = {}
    data["diagnostic"] = diagnostic = {}
    data["guard"] = True

    def checkpoint(label, z):
        data["seconds"] = time.monotonic() - start
        data["peak_allocated"] = t.cuda.max_memory_allocated()
        data["peak_reserved"] = t.cuda.max_memory_reserved()
        print(
            label,
            z.get("pooled"),
            z.get("gen", {}).get("correct"),
            round(data["seconds"], 1),
            data["peak_reserved"],
            flush=True,
        )
        save(OUT, data)

    r.ev = split(r.tok)[1]
    arms[REF] = dict(gen=r.generate(), allocation=histogram({}))
    checkpoint(REF, arms[REF])
    data["floor_pass"] = arms[REF]["gen"]["correct"] >= 10
    if not data["floor_pass"]:
        return
    arms[REF].update(r.evaluate(True))
    checkpoint(REF, arms[REF])
    r.calibrate()

    def measure(name, allocation=None, dest=None, do_gen=True):
        masks = {} if allocation is None else select(r.scores, allocation)
        hist = histogram(masks)
        require((hist["bits"], hist["rows"]) == ((BITS, BUDGET) if allocation else (0, 0)), "budget")
        r.kvbits = name == KV
        r.kv_count = 0
        r.kv_error = []
        hist["scale_sha256"] = r.prepare(masks)
        z = r.evaluate()
        z["allocation"] = hist
        if do_gen:
            z["gen"] = r.generate()
        if r.kvbits:
            z["kv8"] = dict(
                elements=r.kv_count, group=32, mse=t.stack(r.kv_error).double().sum().item() / r.kv_count
            )
        (arms if dest is None else dest)[name] = z
        checkpoint(name, z)

    r.build(RTN)
    measure(RTN)
    r.build(CLIP)
    data["unconstrained_bit_greedy"] = histogram(select(r.scores, CROSS, False))
    for name in (O, CROSS):
        measure(name, name)
    data["chosen"] = chosen = min(
        (O, CROSS), key=lambda n: (arms[n]["pooled"]["kl"], arms[n]["pooled"]["nll"])
    )
    best, base = arms[chosen], arms[RTN]
    cut = 1 - best["pooled"]["kl"] / base["pooled"]["kl"]
    prose = best["prose"]["nll"] < base["prose"]["nll"]
    data["relative_kl_cut"] = cut
    data["sweep_decision_seconds"] = time.monotonic() - start
    sweep = cut >= 0.25 and (cut < 0.30 or not prose) and data["sweep_decision_seconds"] < 750
    if sweep:
        # Freeze the selected allocator family. No generation or model selection on the sweep.
        for lam, floor in itertools.product((0.75, 1.0, 2.0), (84, 88)):
            if (lam, floor) == (1.0, 84):
                continue
            r.build(CLIP, lam, floor)
            measure(f"lambda_{lam}_floor_{floor}", chosen, diagnostic, False)
        r.build(CLIP)
    measure(KV, chosen)
    require(arms[KV]["allocation"] == best["allocation"], "KV changed weights")
    measure(CLIP)
    for name in [UNIF, WIN] + RAND:
        measure(name, name)
    r.build(ISO)
    measure(ISO)
    data["comparisons"] = comparisons(arms, chosen)
    data["candidate_comparisons"] = {k: comparisons(arms, k) for k in (O, CROSS)}
    data["complete"] = True


def selftest():
    tok, batch = prompts()
    cal, blocks = split(tok)
    seen = set()
    for s in CAL + BLOCKS + [q for q, _ in TASKS]:
        ids = tok.encode(s, add_special_tokens=False).ids
        grams = {tuple(ids[i : i + 8]) for i in range(len(ids) - 7)}
        require(not seen.intersection(grams), "overlap")
        seen.update(grams)
    require(len(batch) == len(set(map(tuple, batch))) == 12, "GEN_12")
    require(
        grade("x</think>15", 11, 15)["correct"]
        and not grade("15", 11, 15)["correct"]
        and not grade("x</think>15", None, 15)["correct"],
        "scoring",
    )
    for b, g in ((4, 128), (6, 128), (8, 32)):
        cap = 2 ** (b - 1) - 1
        w = t.zeros(3, 2 * g)
        w[0, :6] = t.tensor([-cap, cap, 0.5, 1.5, 2.5, -1.5])
        w[0, g] = 2 * cap
        q, s = quantize(w, b, group=g)
        require(q[0, :6].tolist() == [-cap, cap, 0, 2, 2, -2] and s[0, 1].item() == 2, "round")
        require(unpack((q, s), g)[1:].count_nonzero() == 0, "zero")
    w = t.tensor([[0.5] * 112 + [7.0] * 16])
    h = t.tensor([1.0] * 112 + [0.0] * 16)
    for prior in (h, h + h.mean(), t.ones_like(h)):
        q, s = quantize(w, 4, prior)
        require(
            0.83999 <= s.item() <= 1
            and ((w - unpack((q, s))).square() * prior).sum()
            <= ((w - unpack(quantize(w, 4))).square() * prior).sum(),
            "clip",
        )
    a = t.zeros(100, 2)
    a[0, 0] = 16
    a[:64, 1] = 1
    coef = pullback(a, t.ones(100, 1), t.ones(2))
    x = t.zeros(2, 128)
    err = x.clone()
    err[:, 0] = t.tensor([0.125, 1.0])
    unit = t.ones(2, 1, 1)
    saved = row_score(x, (err, unit), (x, unit), t.ones(128), coef)
    require(saved[1] == 256 * saved[0], "M1 witness")
    fake = {(i, "o"): t.arange(3072).float() for i in range(29)}
    fake[1, "down"] = t.full((3072,), 9999.0)
    fake[2, "up"] = t.arange(40000).float()
    hashes = set()
    for arm in (O, CROSS, UNIF, WIN, *RAND):
        m = histogram(select(fake, arm))
        require(m["bits"] == BITS and m["rows"] == BUDGET, "budget")
        if arm in RAND:
            hashes.add(m["mask_sha256"])
    wide = histogram(select(fake, CROSS, False))
    require(len(hashes) == 5 and wide["bits"] == BITS and wide["by_family"]["W_down"] > 0, "nulls")
    require(
        signp([1] * 5) == 1 / 32
        and permutation([1] * 12) == 1 / 4096
        and permutation([1, -1]) == 0.75
        and holm([0.03, 0.01, 0.011]) == [0.03, 0.03, 0.03],
        "exact tests",
    )
    require(
        not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(Path(__file__).read_text()))),
        "assert",
    )
    print(
        json.dumps(
            dict(
                status="PASS",
                cal=sum(map(len, cal)),
                eval=sum(len(x) - 1 for x in blocks),
                masks=len(hashes),
                witness=256,
                bare_asserts=0,
            )
        )
    )


def finalize():
    """Record R4 and post-process idle receipts after the guarded experiment exits."""
    data = json.loads((ROOT / OUT).read_text())
    require(data["source"] == digest(Path(__file__).read_bytes()), "source changed")
    require("allocated_exit" in data, "incomplete teardown")
    modes = {}
    for flags in ("-I -B", "-I -O -B", "-I -B -W error"):
        check = subprocess.run(
            [sys.executable, *flags.split(), __file__, "--self-test"], capture_output=True, check=True
        )
        require(not check.stderr, "R4 stderr")
        modes[flags] = json.loads(check.stdout)
        require(modes[flags]["status"] == "PASS", "R4 failed")
    data["r4"] = dict(modes=modes, stderr_bytes=0)
    idle = int(
        subprocess.check_output(
            ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"]
        )
    )
    data["idle_MiB"] = idle
    gates = {"KG-D1B-1": data["floor_pass"]}
    if data.get("complete"):
        a = data["arms"]
        best = a[data["chosen"]]
        gates["KG-D1B-2"] = data["relative_kl_cut"] >= 0.3 and all(
            best[s]["nll"] < a[RTN][s]["nll"] for s in ("pooled", "prose")
        )
        gates["KG-D1B-3"] = all(
            v["delta_null_minus_candidate"] > 0
            and v["permutation_holm_all8"] < 0.05
            and v["sign_holm_all8"] < 0.05
            for comp in data["comparisons"].values()
            for v in comp.values()
        )
        gates["KG-D1B-4"] = (
            best["gen"]["correct"] >= a[RTN]["gen"]["correct"]
            and abs(best["gen"]["correct"] - a[REF]["gen"]["correct"]) <= 1
            and data["allocated_exit"] == 0
            and data["peak_reserved"] <= 6 * 2**30
            and data["device_peak_MiB"] <= 6144
            and idle < 50
        )
    data["gates"] = gates
    data["verdict"] = (
        "SHIP_READY"
        if len(gates) == 4 and all(gates.values())
        else ("PARTIAL" if data.get("relative_kl_cut", 0) > 0 else "FALSIFIED")
    )
    print(gates, data["verdict"], idle)
    save(OUT, data)


def main():
    global kernel, decoder
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--finalize", action="store_true")
    args = parser.parse_args()
    if args.finalize:
        finalize()
        return
    if args.self_test:
        selftest()
        return
    require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "K-06 required")
    t.cuda.set_device(0)
    t.cuda.init()
    require("3080" in t.cuda.get_device_name(0), "wrong device")
    t.cuda.set_per_process_memory_fraction(5.45 * 2**30 / t.cuda.get_device_properties(0).total_memory)
    t.cuda.reset_peak_memory_stats()
    t.manual_seed(33819)
    data = dict(
        device=t.cuda.get_device_name(),
        torch=str(t.__version__),
        source=digest(Path(__file__).read_bytes()),
    )
    with tempfile.TemporaryDirectory(dir=ROOT) as td:
        os.environ["TRITON_CACHE_DIR"] = td
        os.environ["TRITON_HOME"] = td
        os.environ["TMPDIR"] = td
        logs = tempfile.TemporaryFile()
        monitor = subprocess.Popen(
            ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits", "-lms", "200"],
            stdout=logs,
        )
        # Load the Python feature definitions before the compiler reads CUDA system headers.
        cc = Path(td) / "cc-python"
        cc.write_text('#!/bin/sh\nexec /usr/bin/cc -include pyconfig.h "$@"\n')
        cc.chmod(0o700)
        os.environ["CC"] = str(cc)
        try:
            with t.inference_mode():
                kernel = kernel_factory()
                decoder = decoder_factory()
                run(data)
        except Exception as exc:
            import traceback

            traceback.clear_frames(exc.__traceback__)
            raise
        finally:
            monitor.terminate()
            monitor.wait()
            logs.seek(0)
            readings = [int(x) for x in logs.read().splitlines() if x.isdigit()]
            logs.close()
            gc.collect()
            t.cuda.synchronize()
            t.cuda.empty_cache()
            data.update(
                allocated_exit=t.cuda.memory_allocated(),
                peak_allocated=t.cuda.max_memory_allocated(),
                peak_reserved=t.cuda.max_memory_reserved(),
            )
            print("cleanup", data["allocated_exit"], data["peak_reserved"], flush=True)
            require(data["allocated_exit"] == 0 and data["peak_reserved"] <= 6.0 * 2**30, "VRAM")
    data["device_peak_MiB"] = max(readings)
    data["samples"] = len(readings)
    save(OUT, data)


if __name__ == "__main__":
    main()
