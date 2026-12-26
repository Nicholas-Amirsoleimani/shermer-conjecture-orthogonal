"""The coloring of corridors (Lemma 5.1) and of regions without a cycle (Sections 6 and 8).

Side i of the quad q has the number 4q + i. It runs from corner i to corner i + 1, counterclockwise around q;
the opposite side is s ^ 2. Even sides start at a black corner. `link` maps each of the two sides of a link to
the other one, and links join even sides to odd ones. A region is given by its quads, by the links inside it,
and by its blocks, which are lists of sides, the exits.

The colors 0, 1, 2, 3 are the elements of the plane over the field with two elements; they are added by ^. A
coloring maps every side to the pair of its colors, at its first and its second end. The axis of the pair (x,
y) is x ^ y: 1, 2, or 3."""
from collections import Counter
from typing import Collection, Iterable, Iterator

from lists import CASES, System, forbidden, parities

AXES = {1, 2, 3}
Links = dict[int, int]
Pair = tuple[int, int]
Coloring = dict[int, Pair]
Assignment = dict[int, int]             # track -> axis


def sides(q: int) -> range:
    return range(4 * q, 4 * q + 4)


def after(s: int) -> int:
    """The next side of the same quad, counterclockwise."""
    return s + 1 if s % 4 < 3 else s - 3


def before(s: int) -> int:
    return s - 1 if s % 4 else s + 3


def reach(start: int, link: Links, blocked: Collection[int] = ()) -> list[int]:
    """The quads that can be reached from the quad `start` over links, without entering the blocked quads."""
    found, seen = [start], {start}
    for q in found:                                         # the list grows during the loop
        for p in (link[s] // 4 for s in sides(q) if s in link):
            if p not in seen and p not in blocked:
                seen.add(p)
                found.append(p)
    return found


def paint_quad(color: Coloring, s: int, pair: Pair, axis: int) -> None:
    """Color a quad without breaks: with `pair` on the side s, and with the given axis on the sides next to
    it."""
    x, y = pair
    color[s], color[after(s)] = (x, y), (y, y ^ axis)
    color[s ^ 2], color[before(s)] = (y ^ axis, x ^ axis), (x ^ axis, x)


def color_corridor(color: Coloring, p: int, row: list[int], q: int) -> None:
    """Lemma 5.1: color a row of straight quads between the colored sides p and q, with as few breaks as
    possible. `row` has the sides by which one enters the quads on the way from p to q."""
    pair = color[p][::-1]
    for s in row[:-1]:
        paint_quad(color, s, pair, 2 if pair[0] ^ pair[1] == 1 else 1)
        pair = color[s ^ 2][::-1]
    s = row[-1]
    color[s], color[s ^ 2] = (x1, x2), (x3, x4) = pair, color[q][::-1]
    missing = sorted({0, 1, 2, 3} - {x1, x2, x3, x4})       # these need a break in the last quad
    color[after(s)], color[before(s)] = (x2, x3), (x4, x1)
    if len(missing) == 2:
        color[after(s)], color[before(s)] = (missing[0], x3), (x4, missing[1])
    elif missing and x4 != x1:
        color[after(s)] = missing[0], x3
    elif missing:
        color[before(s)] = x4, missing[0]


class Tracks:
    """The tracks of a region without a cycle, and the conditions on their axes (Section 6)."""

    def __init__(self, quads: list[int], link: Links, blocks: list[list[int]]):
        self.link, self.exits = link, {s for block in blocks for s in block}
        self.of: dict[int, int] = {}                        # side -> its track
        self.end: list[int] = []                            # track -> the side at one of its two ends
        for s in (s for q in quads for s in sides(q)):
            if s not in link and s not in self.of:
                for u in self.walk(s):
                    self.of[u] = self.of[u ^ 2] = len(self.end)
                self.end.append(s)
        self.all = range(len(self.end))
        self.cross: list[set[int]] = [set() for _ in self.all]
        for q in quads:
            self.add_crossing(self.of[4 * q], self.of[4 * q + 1])
        self.support: list[list[int]] = []                  # block B -> supp(B)
        self.full: list[list[int]] = []                     # block B -> full(B)
        self.home: list[int | None] = [None for _ in self.all]  # track t -> the block B with t in full(B)
        self.even: list[list[int]] = [[] for _ in self.all]     # track t -> all B of even size, t in supp(B)
        for i, block in enumerate(blocks):
            ends = Counter(self.of[s] for s in block)
            self.support.append([t for t in ends if ends[t] == 1])
            self.full.append([t for t in ends if ends[t] == 2])
            for t in self.full[i]:
                self.home[t] = i
            for t in self.support[i] if len(block) % 2 == 0 else ():
                self.even[t].append(i)

    def walk(self, end: int) -> Iterator[int]:
        """The sides by which a track enters its quads, beginning with the side at one of its ends."""
        s: int | None = end
        while s is not None:
            yield s
            s = self.link.get(s ^ 2)

    def add_crossing(self, t: int, u: int) -> None:
        self.cross[t].add(u)
        self.cross[u].add(t)

    def peel(self, tracks: Iterable[int], keep: Collection[int] = (),
             spare: bool = False) -> tuple[set[int], list[int], dict[int, int]]:
        """Take away tracks t outside `keep` with k_U(t) <= 2, one after another, where U is the set of the
        tracks that are left. Returns the last U, the tracks that were taken away in their order, and the
        numbers k_U. With `spare`, one more condition is counted for the tracks of full(B) if supp(B) is not
        empty, as in the proof of Lemma 8.1."""
        rest = set(tracks)
        whole = {i for i, support in enumerate(self.support) if rest.issuperset(support)}
        k = {t: len(self.cross[t] & rest) + sum(i in whole for i in self.even[t])
             + (self.home[t] is not None and (spare or not self.support[self.home[t]])) for t in rest}
        order = [t for t in rest if k[t] <= 2 and t not in keep]
        for t in order:                                     # the list grows during the loop
            rest.remove(t)
            relieved = list(self.cross[t] & rest)
            for i in whole.intersection(self.even[t]):
                whole.remove(i)
                relieved += [u for u in self.support[i] if u != t]
            for u in relieved:
                k[u] -= 1
                if k[u] == 2 and u not in keep:
                    order.append(u)
        return rest, order, k

    def put_back(self, axis: Assignment, order: list[int], single: Assignment | None = None) -> None:
        """Lemma 6.1: extend a fair assignment to the tracks that were taken away, the last one first.
        `single` maps a block B with only one axis on supp(B) and with full(B) not empty to this axis. Then
        another axis will occur on exactly one track of full(B), so that B is good (Lemma 6.2(iii))."""
        avoid, begun = dict(single or {}), set()
        missing = [sum(t not in axis for t in support) for support in self.support]
        used = [Counter(axis[t] for t in full if t in axis) for full in self.full]
        for t in reversed(order):
            taken = {axis[u] for u in self.cross[t] if u in axis}                           # (F1)
            for i in self.even[t]:                                                          # (F2)
                missing[i] -= 1
                if missing[i] == 0:
                    others = parities(axis[u] for u in self.support[i] if u != t)
                    taken.add(forbidden(others, len(self.support[i])))
            home = self.home[t]
            if home in avoid:
                taken.add(avoid[home])
            elif home is not None and not self.support[home]:                               # (F3)
                once = [a for a in AXES if used[home][a] == 1]
                taken |= set(once) if len(once) == 1 else set()
            axis[t] = min(AXES - taken)
            if home is not None:
                used[home][axis[t]] += 1
            if home in avoid and home not in begun:
                begun.add(home)
                avoid[home] = axis[t]

    def system(self, tracks: set[int], listed: tuple[int, ...] = ()) -> System:
        """The crossings as edges and the supports of the blocks of even size as lists. The crossing `listed`
        becomes a list."""
        edges = [(t, u) for t in tracks for u in self.cross[t] & tracks if t < u and {t, u} != set(listed)]
        met = sorted({i for t in tracks for i in self.even[t]})
        blocks = [i for i in met if tracks.issuperset(self.support[i])]
        return System(tracks, edges, [self.support[i] for i in blocks] + ([listed] if listed else []))

    def paint(self, axis: Assignment, start: int, pair: Pair, color: Coloring) -> None:
        """Color without breaks, beginning with the given pair on the side `start`; don't go over a link
        there."""
        stack = [(start, pair)]
        while stack:
            s, pair = stack.pop()
            paint_quad(color, s, pair, axis[self.of[after(s)]])
            for u in (after(s), s ^ 2, before(s)):
                if u in self.link:
                    stack.append((self.link[u], color[u][::-1]))


def color_without_cycle(quads: list[int], link: Links, blocks: list[list[int]]) -> Coloring:
    """Proposition 5.3: no breaks, and all blocks are good. The core is the largest set U of tracks with k_U
    >= 3. The proof in Section 8 takes a smallest set U without a fair assignment instead; Section 11 shows that
    the core does as well. If there is no four-way, the core is empty."""
    tracks = Tracks(quads, link, blocks)
    core, order, _ = tracks.peel(tracks.all)
    axis = tracks.system(core).solve() if core else {}
    if axis is None:
        axis = assign_around_core(tracks, quads, core)
    else:
        CASES["Section 8: fair assignment"] += 1
        tracks.put_back(axis, order)
    color: Coloring = {}
    tracks.paint(axis, tracks.end[0], (0, axis[0]), color)
    return color


def assign_around_core(tracks: Tracks, quads: list[int], core: set[int]) -> Assignment:
    """The proof of Proposition 5.3 from "Axes for U" on. The core consists of the tracks s, s' of the
    four-way, of t1, which crosses s, and of t2; Y1 is the block with the support {s', t1}."""
    z, a, b = 1, 2, 3
    four_way = next(q for q in quads if all(s in tracks.link or s in tracks.exits for s in sides(q)))
    s, s_ = tracks.of[4 * four_way], tracks.of[4 * four_way + 1]
    t1 = next(t for t in core - {s, s_} if tracks.cross[t] & {s, s_})
    if t1 not in tracks.cross[s]:
        s, s_ = s_, s
    t2, = core - {s, s_, t1}
    y1 = next(i for i in tracks.even[t1] if set(tracks.support[i]) == {s_, t1})
    axis = {s: z, s_: a, t1: a, t2: b}
    if tracks.full[y1]:
        CASES["Section 8: Case 1"] += 1
        tracks.put_back(axis, tracks.peel(tracks.all, core, spare=True)[1], {y1: a})
    else:
        crossing = [tracks.of[after(u)] for u in tracks.walk(tracks.end[s])]
        i, j = sorted((crossing.index(t1), crossing.index(s_)))
        extend_evenly(tracks, axis, crossing[i + 1:j], a, b)
    return axis


def extend_evenly(tracks: Tracks, axis: Assignment, between: list[int], a: int, b: int) -> None:
    """Case 2 of the proof of Proposition 5.3, with Lemma 8.1. `between`, called R in the paper, are the
    tracks that cross s between its crossings with t1 and s', in their order. Extend the assignment from the
    core to all tracks, so that all blocks except Y1 are good and the axis a occurs an even number of times on
    R. Then Y1 is good by Lemma 8.2."""
    core = set(axis)
    rest, order, k = tracks.peel(tracks.all, core.union(between), spare=True)
    # k is the number k+ of the proof of Lemma 8.1. For r in R the conditions k+ <= 1 and k <= 1 are the same,
    # because k+ = k + 1 only if k <= w - 2 <= 0, by (6.5).
    free = next((r for r in between if k[r] <= 1), None)
    if free is not None:
        CASES["Case 2: (A), a and b are allowed for a track"] += 1
        tracks.put_back(axis, tracks.peel(rest - {free}, core, spare=True)[1])
        axis[free] = a if sum(axis[r] == a for r in between if r != free) % 2 else b
        return tracks.put_back(axis, order)
    if len(rest) > len(core) + len(between):
        CASES["Case 2: (A), Lemma 7.3"] += 1
        axis |= tracks.system(rest - core).solve_evenly(between, a, b)
        return tracks.put_back(axis, order)
    blocks = sorted({i for r in between for i in tracks.even[r]})   # their supports are a partition of R
    for i in blocks:
        axis |= dict.fromkeys(tracks.support[i], b) | {tracks.support[i][0]: a}
    if len(blocks) % 2 == 0:                                # also if R is empty
        CASES["Case 2: (A), v is even"] += 1
        return tracks.put_back(axis, order)
    crowded = next((i for i in blocks if tracks.full[i]), None)
    if crowded is not None:
        CASES["Case 2: (B)(i)"] += 1
        axis |= dict.fromkeys(tracks.support[crowded], a)
        return tracks.put_back(axis, order, {crowded: a})
    CASES["Case 2: (B)(ii)"] += 1
    block_of = {r: i for i in blocks for r in tracks.support[i]}
    latest: dict[int, int] = {}
    distance, n = len(between), 0                           # the nearest r, r' in a common support
    for m, r in enumerate(between):
        if m - latest.get(block_of[r], -len(between)) < distance:
            distance, n = m - latest[block_of[r]], m
        latest[block_of[r]] = m
    axis |= dict.fromkeys(tracks.support[block_of[between[n]]], b) | {between[n - distance]: a, between[n]: a}
    inner = between[n - distance + 1:n]
    if sum(axis[r] == a for r in inner) % 2:
        CASES["Case 2: (B)(ii), with an exchange"] += 1
        axis |= {r: a + b - axis[r] for r in tracks.support[block_of[inner[0]]]}
    tracks.put_back(axis, order)
