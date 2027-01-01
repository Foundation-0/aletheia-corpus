from dataclasses import dataclass
from zlib import crc32

from ..crc import crc_effect, own_crc, solve
from ..deflate import (
    END,
    FIXED,
    FIXED_LAST,
    copy_tokens,
    le32,
    pack,
    stored,
)
from ..machine import ACT, PHASES, SHIFT
from ..rule_table import merge, share
from .automaton import EDGE, Automaton
from .format import (
    EMPTY,
    FEXTRA,
    extra_field,
    gzip_header,
    name_member,
    trailer,
)

NAMES = "tick.gz", "tock.gz"  # stored for the output of the next round

PLAIN = gzip_header()
START = gzip_header(FEXTRA)

SELECT_SIZE = 9
STATE_SIZE = 10
CODE_SIZE = SELECT_SIZE + STATE_SIZE
HEADER_SIZE = len(START) + STATE_SIZE
SKIP_SIZE = len(START) + 6

NEXT_BLOCK = [0, 0, 0]  # begins a stored block, whose length follows


@dataclass
class Row:
    phase: int
    kind: object  # the edge, or whether the tape grows on the right
    targets: list
    members: list
    offset: int = 0
    head_size: int = 0
    filler: bytes = b""


class GzCompiler:
    """Turns a machine and its tape into a .gz file (paper, Section 4).

        name  H(edge)  C(x1) H(x1)  C(x2) H(x2)  ...  C(xn) H(xn)  Z

    A header H(l) skips the junk of the next cell by means of its extra field.
    The length of the jump depends on l, so the left neighbour chooses where
    decompression starts. A cell C(x) consists of these parts:

        junk          skipped by every jump
        entries       one entry point for every row of the rule table
        store         a spare copy of the entries and the instructions
        select(x)     copies the entry of x out of the row just printed
        instructions  print the rest of the next cell and header around it

    Z is a blank cell that adds a cell if the tape grows, and prints itself.
    """

    def __init__(self, machine):
        self.machine = machine
        self.automaton = Automaton(machine)
        self._number_states()
        self._place_rows()
        self._choose_sizes()
        self._build_codes()
        self._build_entries()
        self._build_instructions()
        self._build_last_cell()

    def header(self, phase, state):
        return START + self.code[phase, state][SELECT_SIZE:]

    def cell(self, phase, state):
        return (
            bytes(self.junk_size)
            + self.entries
            + self.store
            + self.code[phase, state][:SELECT_SIZE]
            + self.instructions[: -len(START)]
        )

    def file(self, tape):
        """The first file, with the head on the first symbol of the tape."""
        self.machine.check_tape(tape)
        cells = (
            self.cell(ACT, state) + self.header(ACT, state)
            for state in self.machine.cells(tape)
        )
        return self.beginning() + b"".join(cells) + self.last_cell

    def beginning(self):
        """Everything before the first cell of the first file."""
        return name_member(NAMES[SHIFT]) + self.header(ACT, (EDGE, None))

    def _prefix(self, phase, edge, end):
        """What the first cell prints before its successor."""
        _, answer = edge
        if phase == SHIFT and answer:
            return answer.encode() + b"\n"
        return name_member(answer or NAMES[phase]) + end

    def _number_states(self):
        """Number the columns and rows of the rule table. Equal ones share."""
        automaton, self.column, self.row = self.automaton, {}, {}
        rows = []
        for phase in PHASES:
            lefts, columns = automaton.states[phase], []
            for state in automaton.cells[phase]:
                column = [automaton.next(phase, left, state) for left in lefts]
                self.column[phase, state] = share(columns, column)
            for edge in automaton.edges:
                self.column[phase, edge] = (
                    0  # any: its select is never executed
                )

            for i, left in enumerate(lefts):
                is_edge = left[0] == EDGE
                kind = left if is_edge else automaton.grows(phase, left)
                targets = [column[i] for column in columns]
                for row in rows:
                    if (row.phase, row.kind) == (phase, kind):
                        merged = merge(row.targets, targets)
                        if merged:
                            row.targets = merged
                            row.members.append(left)
                            break
                else:
                    rows.append(Row(phase, kind, targets, [left]))

        # An entry point prints all those behind it. In Z, the rows that add no
        # cell are different, so they must come first.
        rows.sort(key=lambda row: row.kind is not False)
        self.rows = rows
        for number, row in enumerate(rows):
            for state in row.members:
                self.row[row.phase, state] = number

    def _place_rows(self):
        at = 0
        for row in self.rows:
            row.offset = at
            if row.kind not in (True, False):
                end = bytes(HEADER_SIZE if row.phase == ACT else SKIP_SIZE)
                prefix = self._prefix(row.phase, row.kind, end)
                row.head_size = 5 + len(prefix) + 8 + len(PLAIN)
            at += row.head_size

            # The filler prints zeros, so that all rows print entries_size + 4
            # bytes. The zeros stand for everything up to the next entry point
            # (at + 5 + codes + 5 + size + 4), plus 4, minus the 5 + codes
            # bytes that the row has printed itself.
            size = 0
            while True:
                zeros = copy_tokens(at + size + 13, 1)
                row.filler = pack(FIXED + zeros + END + NEXT_BLOCK, size)
                if len(row.filler) == size:
                    break
                size = max(size + 1, len(row.filler))
            at += 5 + CODE_SIZE * len(row.targets) + 5 + size + 4
        self.entries_size = at

    def _choose_sizes(self):
        """The sizes of the instructions and of Z depend on each other."""
        instructions, reprint = 60, 40
        while True:
            self.store_size = self.entries_size + instructions
            self.printed_size = self.entries_size + 4 + self.store_size
            self.block_size = (
                reprint
                + self.entries_size
                + self.store_size
                + SELECT_SIZE
                + instructions
                + 5
            )
            self.junk_size = self.block_size + reprint
            needed = len(self._instructions(instructions))
            needed_reprint = len(self._reprint(reprint))
            if (needed, needed_reprint) == (instructions, reprint):
                break
            if needed != instructions:
                instructions = max(needed, instructions + 1)
            if needed_reprint != reprint:
                reprint = max(needed_reprint, reprint + 1)

        self.instructions_size, self.reprint_size = instructions, reprint
        self.select_at = self.junk_size + self.entries_size + self.store_size
        self.cell_size = (
            self.select_at + SELECT_SIZE + instructions - len(START)
        )
        self.output_size = self.cell_size + HEADER_SIZE
        self.skip = START + extra_field(4 + self.cell_size - len(EMPTY))

    def _build_codes(self):
        """The bytes of every state: select(x), then the end of H(x).

        Four of them are free. They are chosen such that all states have the
        same effect on the checksum of the printed cell.
        """
        size = self.output_size - self.printed_size
        select_at = self.select_at - self.printed_size
        state_at = size - STATE_SIZE
        effect = crc_effect(size, [CODE_SIZE - 4, size - 4])
        self.code, target = {}, None
        for phase in PHASES:
            for state in self.automaton.states[phase]:
                key = phase, state
                distance = self.printed_size - CODE_SIZE * self.column[key]
                select = pack(
                    FIXED + copy_tokens(CODE_SIZE, distance) + END + NEXT_BLOCK
                )
                select += b"\0\0\xff\xff"
                entry = self.junk_size + self.rows[self.row[key]].offset
                jump = extra_field(8 + entry)

                message = bytearray(size)
                code = select + jump + bytes(4)
                message[: len(code)] = code
                message[select_at : select_at + SELECT_SIZE] = select
                message[state_at : state_at + len(jump)] = jump
                crc = crc32(message)
                if target is None:
                    target = crc
                self.code[key] = (
                    select + jump + le32(solve(effect, crc ^ target))
                )

    def _build_entries(self):
        """The entry points, from the last one to the first.

        Each prints its row, a filler, and then all entry points behind it and
        the store, which is the beginning of the next cell. Four free bytes
        behind the row make the checksum the same for all rows.
        """
        blank_code = self.code[ACT, self.automaton.blank]
        size, target = self.entries_size + 4, None
        self.entries = b""
        for row in reversed(self.rows):
            head = b""
            if row.head_size:
                if row.phase == ACT:
                    end = self.header(SHIFT, row.kind)
                else:
                    end = self.skip
                prefix = self._prefix(row.phase, row.kind, end)
                head = stored(len(prefix), last=True) + prefix
                head += trailer(prefix) + PLAIN

            codes = b"".join(
                self.code[1 - row.phase, state] if state else blank_code
                for state in row.targets
            )
            behind = self.entries
            crc = crc32(
                codes + bytes(size - len(codes) - len(behind)) + behind
            )
            if target is None:
                target = crc
            free = solve(crc_effect(size, [len(codes)]), crc ^ target)
            self.entries = (
                head
                + stored(len(codes) + 5)
                + codes
                + le32(free)
                + b"\0"
                + row.filler
                + stored(len(behind) + self.store_size)[1:]
                + behind
            )

    def _instructions(self, size, crc=0):
        at = self.printed_size + CODE_SIZE
        entry, store = self.printed_size, self.entries_size + 4
        tokens = []
        for source, count in (
            (store, self.junk_size - at),
            (store, self.entries_size),
            (store, self.store_size),
            (entry, SELECT_SIZE),
            (store + self.entries_size, size),
            (entry + SELECT_SIZE, STATE_SIZE),
        ):
            tokens += copy_tokens(count, at - source)
            at += count
        end = le32(crc) + le32(at) + PLAIN + EMPTY + START
        return pack(FIXED_LAST + tokens + END, size - len(end)) + end

    def _build_instructions(self):
        # The checksum is the same for all rows and states, so any will do.
        row, code = self.rows[-1], self.code[ACT, self.automaton.blank]
        codes = self.entries[row.offset + row.head_size + 5 :]
        codes = codes[: CODE_SIZE * len(row.targets) + 5]
        zeros = bytes(self.entries_size + 4 - len(codes))

        def output(crc):
            instructions = self._instructions(self.instructions_size, crc)
            store = self.entries + instructions
            junk = codes + zeros + store + code
            junk += store[: self.junk_size - len(junk)]
            return (
                junk
                + self.entries
                + store
                + code[:SELECT_SIZE]
                + instructions
                + code[SELECT_SIZE:]
            )

        crc = own_crc(output)
        self.instructions = self._instructions(self.instructions_size, crc)
        self.store = self.entries + self.instructions

    def _reprint(self, size, crc=0, total=0):
        """The last member of Z, which prints Z.

        Its stream begins with a stored block that holds itself and the body
        of Z. The junk of Z is this block and one more copy of the member.
        """
        at, body = self.block_size, self.block_size - size
        junk = self.junk_size
        tokens = []
        for source, count in (
            (0, size),
            (size, body),
            (junk - size, size),
            (junk, body),
            (junk + body, size),
        ):
            tokens += copy_tokens(count, at - source)
            at += count
        end = le32(crc) + le32(total)
        return pack(FIXED_LAST + tokens + END, size - len(end)) + end

    def _build_last_cell(self):
        entries = b""
        offsets = [row.offset for row in self.rows] + [self.entries_size]
        for row, start, end in zip(self.rows, offsets, offsets[1:]):
            entry = self.entries[start:end]
            if row.kind is False:
                # Print nothing, and jump over the rest of the blank cell.
                jump = EMPTY + START
                here = self.junk_size + start + len(jump) + 2
                jump += extra_field(self.cell_size - len(EMPTY) - here)
                entry = jump + bytes(len(entry) - len(jump))
            entries += entry

        blank_code = self.code[ACT, self.automaton.blank]
        body = (
            entries
            + self.store
            + blank_code[:SELECT_SIZE]
            + self.instructions[: -len(START)]
            + PLAIN
            + stored(self.block_size)
        )
        total = (
            self.junk_size + len(body) + self.block_size + self.reprint_size
        )

        def last_cell(crc):
            reprint = self._reprint(self.reprint_size, crc, total)
            block = reprint + body
            return block + reprint + body + block + reprint

        self.last_cell = last_cell(own_crc(last_cell))
