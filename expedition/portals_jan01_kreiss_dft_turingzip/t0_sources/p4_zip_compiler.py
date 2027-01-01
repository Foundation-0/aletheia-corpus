from dataclasses import dataclass, replace
from functools import lru_cache, partial
from zlib import crc32

from .. import fitting
from ..crc import solve
from ..deflate import (
    END,
    FIXED,
    FIXED_LAST,
    WINDOW,
    code_bits,
    inflate,
    le32,
    pack,
    require,
    self_printing,
    stored,
)
from ..fitting import IDLE, NoFit
from ..machine import ACT, PHASES, SHIFT
from ..rule_table import share
from .archive import Entry, end_record
from .automaton import TAPE_FULL, BoundedAutomaton
from .codes import CodeSearch, cuts, token
from .neutral import hide, hide_pieces, neutral

NOP = pack(IDLE * 4)  # 5 bytes that print nothing, inside an open block
STOP = pack(IDLE + END + FIXED_LAST + END)  # ends the stream

CODE_SIZE = 25
CODE_CRC = crc32(b"zip".ljust(CODE_SIZE, b"."))
ARCHIVE_CRC = 0x12345678

NAMES = "tick.zip", "tock.zip"
COMMENTS = "Unzip me again.", "The machine has halted."

# Every code also prints some no-ops (extra), which it can copy from many
# places (slack). This makes enough different codes for the checksums. The
# pairs (extra, slack) are tried in this order.
FREEDOM = (100, 1000), (150, 1000), (100, 2500), (250, 1000)


class Grow(Exception):
    """A part needs more space, so the layout starts again."""


@dataclass
class Sizes:
    A1: int = 10
    A3: int = 20
    literals: int = 25
    open0: int = 14
    open1: int = 104
    header_B: int = 15
    spare: int = 0
    run: int = 100
    opener: int = 10


class DataLayout:
    """Assigns offsets in the data and fills the gaps with neutral code.

    The offsets of parts that contain code are 4 modulo 5, as they are in the
    rest of a cell and in the output. So all distances are multiples of 5.
    """

    def __init__(self):
        self.size = 0
        self.place = {}
        self.pieces = []

    def align(self, residue):
        gap = (residue - self.size) % 5
        if gap:
            self.append(neutral(gap if gap == 4 else gap + 5))

    def append(self, piece):
        self.pieces.append((self.size, piece))
        self.size += len(piece)

    def reserve(self, name, size, residue=4):
        self.align(residue)
        self.place[name] = self.size
        self.size += size

    def close_block(self):
        self.align(3)
        self.append(block_header(0))


def block_header(size):
    """The end of the open block, then the header of a stored block."""
    return b"\0" + stored(size)


def literal(byte):
    if byte < 144:
        return code_bits(0b00110000 + byte, 8)
    return code_bits(0b110010000 + byte - 144, 9)


@lru_cache(None)
def ways(count, distance_bits):
    """The sizes in bits of a copy in up to 3 pieces, with their lengths."""
    if count == 0:
        return {0: ()}
    return {
        size + n * distance_bits: pieces[0]
        for (n, size), pieces in cuts(count).items()
    }


def fit(copies, bits):
    """Instructions for the copies that take exactly `bits` bits."""
    tokens, idle = fitting.fit(copies, bits, ways, longest=516)
    return tokens + IDLE * idle


def opened(copies, size):
    """`size` bytes that open a block and carry out the copies."""
    return pack(FIXED + fit(copies, 8 * size - 3))


class ZipCompiler:
    """Turns a machine into .zip archives for tapes of one length (Section 9).

    An archive holds one file, which is the next archive. Its contents are a
    single DEFLATE stream:

        beginning  left end  cell(x1) ... cell(xn)  tail

    Every cell consists of these parts:

        data     a stored block that prints itself: the rule table and all
                 constants
        opening  opens a block
        code(x)  copies the new state out of the row on its left, then prints
                 A1, row x of the rule table, and no-ops
        A1       prints more no-ops
        row      was printed in the last round, for the right neighbour. It
                 prints only no-ops, which follow it.
        A3       prints itself and the header of the next cell

    In a SHIFT round, the left end drops a cell and the tail prints a new one.
    All codes have the same CRC-32, so the checksum of an archive does not
    depend on the tape. Free bytes in the directory make it ARCHIVE_CRC.
    """

    def __init__(self, machine, length):
        if length < 1:
            raise ValueError("the tape is empty")
        if machine.start in machine.halts:
            raise ValueError("the machine must not start in a halting state")
        if TAPE_FULL in machine.halts:
            raise ValueError(f"the name {TAPE_FULL} is reserved")
        self.machine = machine
        self.length = length
        self.automaton = BoundedAutomaton(machine)
        self.blank = machine.blank, None
        self.answers = {
            answer: Entry(
                name=f"{answer}.txt".encode(),
                crc=crc32(f"{answer}\n".encode()),
                packed=len(answer) + 1,
                size=len(answer) + 1,
                deflated=False,
            )
            for answer in self.automaton.answers
        }
        self._number_states()
        for extra, slack in FREEDOM:
            self.extra, self.slack = extra, slack
            try:
                self._build_layout()
                self._build_codes()
                self._build_tail_codes()
            except NoFit as error:
                problem = error
                continue
            self._build_data()
            self._build_beginning()
            self._build_left_end()
            self._choose_free_bytes()
            return
        raise ValueError(f"the program is too big: {problem}")

    def _number_states(self):
        """Number the columns and rows of the rule table. Equal ones share.

        One column holds the codes that the last cell prints for the tail.
        """
        automaton = self.automaton
        self.row, self.column, self.rows = {}, {}, []
        self.tail_column = 1
        for phase in PHASES:
            states, columns = automaton.states[phase], []
            for own in states:
                column = [automaton.next(phase, x, own) for x in states]
                column = [state and (1 - phase, state) for state in column]
                self.column[phase, own] = share(columns, column)
                if phase == ACT and own == self.blank:
                    messages = [automaton.message(x) for x in states]
                    columns.append([("tail", message) for message in messages])
            first = len(self.rows)
            for i, left in enumerate(states):
                row = [column[i] for column in columns]
                self.row[phase, left] = share(self.rows, row, first)
        for row in self.rows:
            while row[-1] is None:
                row.pop()
        self.columns = max(map(len, self.rows))
        self.width = CODE_SIZE * self.columns

    def _build_layout(self):
        # The last archive has one more entry, and the others have a comment of
        # the same size.
        room = max(
            (
                30 + 46 + 2 * len(entry.name) + entry.size
                for entry in self.answers.values()
            ),
            default=0,
        )
        room += len(COMMENTS[1])
        directory = 46 + len(NAMES[0]) + 8 + 22
        self.comment_size = room + -(len(STOP) + directory + room) % 5
        self.end_size = len(STOP) + directory + self.comment_size

        # The sizes depend on each other, so they grow until everything fits.
        self.sizes = Sizes()
        for _ in range(3000):
            try:
                self._place_data()
                self._place_cell()
                self._build_constants()
                self._build_tail_constants()
                self._fill_constants()
                return
            except Grow:
                continue
        raise NoFit("no layout")

    def _grow(self, name, step):
        size = getattr(self.sizes, name)
        self.sizes = replace(self.sizes, **{name: size + step})
        raise Grow

    def _attempt(self, name, build, step=5):
        try:
            return build()
        except NoFit:
            self._grow(name, step)

    def _place_data(self):
        sizes, layout = self.sizes, DataLayout()
        self.layout, self.place = layout, layout.place

        layout.reserve("A3", sizes.A3)
        layout.reserve("literals", sizes.literals)
        layout.close_block()
        layout.reserve("open0", sizes.open0)
        layout.close_block()
        layout.reserve("open1", sizes.open1)
        layout.reserve("header_B", sizes.header_B, layout.size % 5)

        # Codes copy only from here on. A row is always copied in full width.
        layout.reserve("rows", 0)
        self.row_at = []
        for row in self.rows:
            self.row_at.append(layout.size)
            layout.size += CODE_SIZE * len(row)
        layout.size = max(
            layout.size, *(at + self.width for at in self.row_at)
        )
        layout.reserve("W1", CODE_SIZE)
        layout.reserve("edge", self.width)
        for _ in range(sizes.spare):
            layout.append(NOP)
        if sizes.A1 > 100:
            layout.reserve("A1", sizes.A1)
        layout.close_block()
        layout.reserve("opening", 5)
        if sizes.A1 <= 100:
            layout.reserve("A1", sizes.A1)
        gap = max(0, self.place["opening"] + 60 - layout.size)
        for _ in range(gap // 5 + 1):
            layout.append(NOP)
        layout.close_block()

    def _place_cell(self):
        """Offsets in a cell, from the beginning of its data."""
        sizes = self.sizes
        self.data_size = self.layout.size
        self.code_at = self.data_size + 5
        self.A1_at = self.code_at + CODE_SIZE
        self.leftover_at = self.A1_at + sizes.A1

        # what an entry of a leftover row prints, and a code of the tail
        self.printed = CODE_SIZE + sizes.A1 + self.width + self.extra
        self.lead = self.printed - self.end_size
        if self.lead < 60:
            raise NoFit("the names of the halting states are too long")

        # the tail's own data: openers, codes, ends and a run of no-ops
        self.B_size = (
            2 * sizes.opener
            + CODE_SIZE
            + self.end_size * (2 + len(self.answers))
            + 5 * sizes.run
        )

        # so many no-ops that leftover rows read nothing else
        self.padding = max(
            self.data_size + 5 - self.extra - self.place["rows"],
            self.B_size + self.printed + CODE_SIZE + sizes.opener,
        )
        self.padding += -self.padding % 5
        self.no_ops_size = (
            self.extra
            + self.padding
            + self.columns * self.printed
            + self.slack
        )
        self.A3_at = self.leftover_at + self.width + self.no_ops_size
        self.header = block_header(self.data_size)
        self.cell_size = self.A3_at + sizes.A3 + 10 + len(self.header)
        if self.cell_size > WINDOW:
            raise NoFit(
                f"a cell would need {self.cell_size} bytes, "
                f"but the window is {WINDOW}"
            )

    def _build_constants(self):
        sizes, place, end = self.sizes, self.place, self.data_size
        self.opening = opened([(5, end - place["opening"])], 5)
        self.A1 = self._attempt(
            "A1", lambda: pack(fit([(self.padding, 5)], 8 * sizes.A1))
        )

        # A3 prints the rest of the no-ops, itself, and the next header as
        # literals. The bytes of the literals are not neutral.
        bits = sum(map(literal, self.header), []) + IDLE * 3
        if len(bits) != 80:
            self._grow("spare", 1)
        literals = pack(bits)
        self.literals, places = self._attempt(
            "spare",
            lambda: hide_pieces(literals, place["literals"], 4),
            step=1,
        )
        if not self._has_room(self.literals, sizes.literals):
            self._grow("literals", 5)

        copies = [(self.slack, 5), (sizes.A3, self.A3_at - place["A3"])]
        at = self.A3_at + sizes.A3
        for source, count in places:
            copies.append((count, at - source))
            at += count
        first = self._attempt("A3", lambda: pack(fit(copies, 8 * sizes.A3)))
        self.A3 = first + literals

    @staticmethod
    def _has_room(code, size):
        """Whether neutral code can fill the rest. One byte is too short."""
        return len(code) == size or len(code) <= size - 2

    def _build_tail_constants(self):
        """The instructions that print the next tail."""
        sizes, place, end = self.sizes, self.place, self.data_size
        header_B = self.header_B = block_header(self.B_size)
        self.hidden_header_B, at = self._attempt(
            "run", lambda: hide(header_B, place["header_B"], 3), step=1
        )
        if not self._has_room(self.hidden_header_B, sizes.header_B):
            self._grow("header_B", 1)
        header_at = place["header_B"] + at

        copies = [
            (sizes.open1, end - place["open1"]),
            (6, end + sizes.open1 - header_at),
        ]
        try:
            open0 = opened(copies, sizes.open0)
        except NoFit:
            if sizes.open0 < 24:
                self._grow("open0", 5)
            self.sizes = replace(sizes, open0=14, open1=sizes.open1 + 5)
            raise Grow from None

        # In a SHIFT round, the tail prints one more cell first.
        copies = [
            (5, end - place["opening"]),
            (CODE_SIZE, self.cell_size - CODE_SIZE - sizes.A1),
            (self.cell_size - self.A1_at + end, self.cell_size),
            (sizes.open0, end - place["open0"]),
            (6, end + sizes.open0 - header_at),
        ]
        open1 = self._attempt("open1", lambda: opened(copies, sizes.open1))
        self.tail_opening = open0, open1

        size, printed = sizes.opener, self.B_size + sizes.opener
        distance = end + sizes.open1 + 6 + printed + self.cell_size
        distance -= self.leftover_at + CODE_SIZE * self.tail_column
        act = [(size, self.B_size - size), (CODE_SIZE, distance)]
        shift = [(size, self.B_size), (CODE_SIZE, printed - 2 * size)]
        self.opener = self._attempt(
            "opener", lambda: (opened(act, size), opened(shift, size))
        )

    def _fill_constants(self):
        sizes = self.sizes
        for name, code, size in (
            ("A3", self.A3[: sizes.A3], sizes.A3),
            ("literals", self.literals, sizes.literals),
            ("open0", self.tail_opening[ACT], sizes.open0),
            ("open1", self.tail_opening[SHIFT], sizes.open1),
            ("header_B", self.hidden_header_B, sizes.header_B),
            ("opening", self.opening, 5),
            ("A1", self.A1, sizes.A1),
        ):
            rest = size - len(code)
            if rest:
                code += neutral(rest)
            self.layout.pieces.append((self.place[name], code))

    def _build_codes(self):
        """The codes of all states, with the same checksum."""
        search = self.search = CodeSearch(CODE_SIZE, CODE_CRC)
        no_ops = {
            count: [
                token(count, self.cell_size - offset)
                for offset in range(0, self.slack + 1, 5)
            ]
            for count in range(5, self.extra, 5)
        }

        def first_part(column, row, count):
            """What a code must copy, and `count` bytes of no-ops."""
            distance = self.cell_size - CODE_SIZE - self.sizes.A1
            copies = [
                (CODE_SIZE, distance - CODE_SIZE * column),
                (self.sizes.A1, self.A1_at - self.place["A1"]),
                (self.width, self.leftover_at - self.row_at[row]),
            ]
            if count:
                copies.append(no_ops[count])
            return lru_cache(None)(partial(search.sampler, copies))

        def second_part(count):
            """The other no-ops, in two or three copies."""
            lengths = [(a, count - a) for a in no_ops if a < count]
            lengths += [
                (a, b, count - a - b)
                for a in no_ops
                for b in no_ops
                if a <= b and a + b < count
            ]
            return lru_cache(None)(
                lambda bits: search.mix(
                    [
                        search.sampler([no_ops[a] for a in some], bits)
                        for some in lengths
                    ]
                )
            )

        pairs = sorted({(self.column[key], self.row[key]) for key in self.row})
        options = [
            (
                [first_part(*pair, count) for pair in pairs],
                second_part(self.extra - count),
            )
            for count in (0, 25)
        ]
        codes = dict(zip(pairs, search.find(options, range(45, 100))))
        self.code = {
            key: codes[self.column[key], self.row[key]] for key in self.row
        }

        # the left end: W0 before an ACT round and W1 before a SHIFT round
        self.W0, self.W1 = (
            pack(
                fit(
                    [
                        (CODE_SIZE, self.code_at - self.place["W1"]),
                        (self.sizes.A1, self.A1_at - self.place["A1"]),
                        (self.width, self.leftover_at - row_at),
                        (self.extra, self.cell_size),
                    ],
                    8 * CODE_SIZE,
                )
            )
            for row_at in (
                self.row_at[self.row[ACT, self.blank]],
                self.place["edge"],
            )
        )

    def _build_tail_codes(self):
        """The codes that print no-ops and then the end of the next archive."""
        sizes, search, bits = self.sizes, self.search, 8 * CODE_SIZE
        end_at, at = {}, 2 * sizes.opener + CODE_SIZE
        for key in (ACT, SHIFT, *self.answers):
            end_at[key] = at
            at += self.end_size
        run_at, run_size = at, 5 * sizes.run
        here = self.B_size + sizes.opener + CODE_SIZE

        def no_ops(count, done):
            """All copies of no-ops from B, after `done` printed bytes."""
            farthest = here + done - run_at
            nearest = farthest - run_size + count
            return [token(count, d) for d in range(nearest, farthest + 1, 5)]

        third = min(255, self.lead // 15 * 5)
        rest = self.lead - third
        first_part = lru_cache(None)(
            lambda bits: search.mix(
                [
                    search.sampler([no_ops(n, 0), no_ops(rest - n, n)], bits)
                    for n in range(max(5, rest - 255), min(256, rest - 4), 5)
                ]
            )
        )

        def tail_code(key):
            end = self.end_size, here + self.lead - end_at[key]
            second_part = lru_cache(None)(
                partial(search.sampler, [no_ops(third, rest), end])
            )
            options = [([first_part], second_part)]
            return search.find(options, range(bits - 75, bits - 40))[0]

        self.tail_code = {None: tail_code(ACT)}
        for answer in self.answers:
            self.tail_code[answer] = tail_code(answer)

        # Before an ACT round, the code of the tail is always the same.
        end = self.end_size, here + self.lead - end_at[SHIFT]
        for offset in range(0, run_size - self.lead + 1, 5):
            no_ops_copy = self.lead, here - run_at - offset
            try:
                self.T0 = pack(fit([no_ops_copy, end], bits))
                return
            except NoFit:
                continue
        raise NoFit("no code for the tail")

    def _build_data(self):
        data, place = bytearray(self.data_size), self.place
        blank_code = self.code[ACT, self.blank]
        codes = (place["W1"] - place["rows"]) // CODE_SIZE
        data[place["rows"] : place["W1"]] = blank_code * codes
        for start, row in zip(self.row_at, self.rows):
            for i, key in enumerate(row):
                if key is None:
                    continue
                kind, state = key
                code = (
                    self.tail_code[state] if kind == "tail" else self.code[key]
                )
                at = start + CODE_SIZE * i
                data[at : at + CODE_SIZE] = code

        self.edge_row = self.W0 * self.columns
        for at, piece in (
            *self.layout.pieces,
            (place["W1"], self.W1),
            (place["edge"], self.edge_row),
        ):
            data[at : at + len(piece)] = piece

        self.data = bytes(data)
        self.row_text = {}
        for key, number in self.row.items():
            at = self.row_at[number]
            self.row_text[key] = self.data[at : at + self.width]

    def cell(self, code, row):
        """A cell as a list, from its data to the header of the next one.

        The code and the row can contain unknown bytes.
        """
        return [
            *self.data,
            *self.opening,
            *code,
            *self.A1,
            *row,
            *NOP * (self.no_ops_size // 5),
            *self.A3,
            *self.header,
        ]

    def tail(self, phase, code, end):
        return [
            *self.data,
            *self.tail_opening[phase],
            *self.header_B,
            *self.B,
            *self.opener[phase],
            *code,
            *NOP * (self.lead // 5),
            *end,
        ]

    def _build_beginning(self):
        """The beginning of an archive prints the beginning of the next one.

        It ends with a run of no-ops, so that everything in front of them is
        out of reach.
        """
        runs = WINDOW + -WINDOW % 5, self.cell_size + 300
        last = neutral(6)
        act_size = shift_size = 5
        while True:
            total = act_size + shift_size + 11
            act = [(shift_size + 5, total - act_size), (runs[ACT] - 5, 5)]
            shift = [
                (act_size, total),
                (5, total - shift_size),
                (runs[SHIFT] - 5, 5),
                (6, total + runs[SHIFT] - shift_size - 5),
            ]
            try:
                act_copies = opened(act, act_size)
            except NoFit:
                act_size += 1
                continue
            try:
                shift_copies = opened(shift, shift_size)
                break
            except NoFit:
                shift_size += 1

        copies = act_copies, shift_copies
        both = act_copies + shift_copies + NOP + last
        size = self.local_header_size = 30 + len(NAMES[0])
        start = [(size, 2 * size + 15), (10, size + 10)]
        start = pack(FIXED + fit(start, 110) + END)
        header = stored(total)
        prefix = self_printing(start, header) + header + both

        no_ops = [*NOP] * (runs[ACT] // 5)
        printed, _ = inflate(last, 0, no_ops, inside=True, finish="open")
        gaps = (
            NOP * (runs[SHIFT] // 5) + last,
            NOP * (runs[ACT] // 5) + bytes(printed),
        )
        self.rest_of_beginning = [
            prefix + copies[phase] + gaps[phase] for phase in PHASES
        ]
        self.no_ops_before_cells = no_ops

    def _build_left_end(self):
        """In a SHIFT round, the first cell drops out.

        Its text without the header, `junk`, is then executed among no-ops, so
        that it prints only no-ops and a header.
        """
        self.junk = bytes(self.cell(self.W1, self.edge_row))
        printed, _ = inflate(
            self.junk[: -len(self.header)],
            0,
            self.no_ops_before_cells,
            inside=True,
            finish="open",
        )
        self.junk_output = bytes(printed)

    def beginning(self, phase):
        """Everything before the left end of the tape."""
        size = self.local_header_size
        own, other = self.local[phase], self.local[1 - phase]
        return (
            own
            + stored(size)
            + other
            + stored(size + 15)
            + stored(size)
            + own
            + stored(size + 15)
            + stored(size)
            + self.rest_of_beginning[phase]
        )

    def _first_cell(self, phase, code):
        """A cell with the leftover row of a blank."""
        return bytes(self.cell(code, self.row_text[phase, self.blank]))

    def _front(self, phase):
        if phase == ACT:
            left_end = self.junk + self._first_cell(ACT, self.W0)
        else:
            left_end = self.junk_output + self._first_cell(SHIFT, self.W1)
        return self.beginning(phase) + left_end

    def _back(self, phase, end=None):
        code = self.T0 if phase == ACT else self.tail_code[None]
        return bytes(self.tail(phase, code, end or self.ends[phase]))

    def archive(self, states, phase=ACT, end=None):
        """The archive for the given states of the cells."""
        if len(states) != self.length:
            raise ValueError("the tape has the wrong length")
        cells = {
            state: self._first_cell(phase, self.code[phase, state])
            for state in set(states)
        }
        body = b"".join(cells[state] for state in states)
        return self._front(phase) + body + self._back(phase, end)

    def file(self, tape):
        """The first archive, with the head on the first symbol of the tape."""
        self.machine.check_tape(tape)
        return self.archive(self.machine.cells(tape))

    def _build_headers(self, free):
        """Everything that depends on the sizes and on the free bytes.

        There are 4 free bytes for every kind of end. They are in the
        directory, in the extra field of the entry for the next archive.
        """
        comments = [
            text.encode().ljust(self.comment_size)[: self.comment_size]
            for text in COMMENTS
        ]
        self.local, self.ends = [], []
        entries, offsets = [], []
        for phase in PHASES:
            offset = self.sizes_of_archives[phase] - self.end_size + len(STOP)
            entry = Entry(
                name=NAMES[phase].encode(),
                crc=ARCHIVE_CRC,
                packed=offset - self.local_header_size,
                size=self.sizes_of_archives[1 - phase],
                deflated=True,
            )
            directory = entry.directory_entry(0, b"TM\4\0" + le32(free[phase]))
            end = end_record(1, len(directory), offset, self.comment_size)
            self.local.append(entry.local_header())
            self.ends.append(STOP + directory + end + comments[0])
            entries.append(entry)
            offsets.append(offset)

        self.final_ends = {}
        for (answer, entry), bits in zip(self.answers.items(), free[2:]):
            local = entry.local_header() + f"{answer}\n".encode()
            directory = entries[ACT].directory_entry(0, b"TM\4\0" + le32(bits))
            directory += entry.directory_entry(offsets[ACT])
            used = len(STOP) + len(local) + len(directory) + 22
            room = self.end_size - used
            offset = offsets[ACT] + len(local)
            end = end_record(2, len(directory), offset, room)
            self.final_ends[answer] = (
                STOP + local + directory + end + comments[1][:room]
            )
        self.B = (
            b"".join(self.opener)
            + self.T0
            + b"".join(self.ends)
            + b"".join(self.final_ends.values())
            + NOP * self.sizes.run
        )

    def _choose_free_bytes(self):
        """Give every archive the checksum ARCHIVE_CRC.

        The free bytes occur only in the tail, so the matrix of the equations
        does not depend on the length of the tape.
        """
        count = 2 + len(self.answers)
        self.sizes_of_archives = [10**6] * 2
        self._build_headers([0] * count)
        cells = self.length * self.cell_size
        self.sizes_of_archives = [
            len(self._front(phase)) + cells + len(self._back(phase))
            for phase in PHASES
        ]
        if max(self.sizes_of_archives) >= (1 << 32) - 1:
            raise ValueError("the tape is too long for the .zip format")

        self._build_headers([0] * count)
        before_tail = []
        for phase in PHASES:
            crc = crc32(self._front(phase))
            cell = self._first_cell(phase, self.code[phase, self.blank])
            for _ in range(self.length):
                crc = crc32(cell, crc)
            before_tail.append(crc)

        def residue(bits):
            """How the checksums of the archives differ from the goal."""
            words = [bits >> 32 * i & 0xFFFFFFFF for i in range(count)]
            self._build_headers(words)
            tails = [(phase, None) for phase in PHASES]
            tails += [(ACT, end) for end in self.final_ends.values()]
            result = 0
            for i, (phase, end) in enumerate(tails):
                crc = crc32(self._back(phase, end), before_tail[phase])
                result |= (crc ^ ARCHIVE_CRC) << 32 * i
            return result

        zero = residue(0)
        matrix = [residue(1 << i) ^ zero for i in range(32 * count)]
        for i in range(32 * count):
            solve(matrix, 1 << i)  # The matrix must be invertible.
        require(residue(solve(matrix, zero)) == 0, "wrong checksums")
