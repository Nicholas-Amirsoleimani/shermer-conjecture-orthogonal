"""Random regions for the tests, made to reach the rare cases of Sections 8 and 9, which random polygons don't
reach.

A region is (quads, links, blocks), as the function coloring.color_region takes it. Sides are written as in
regions.py."""
from bisect import bisect
from random import Random

from regions import after, before, reach, sides

Region = tuple[list[int], dict[int, int], list[list[int]]]


class Builder:
    """A region that grows. An open question is a side for which it is not yet decided what is there."""

    def __init__(self, rng: Random):
        self.rng, self.size, self.link = rng, 0, {}
        self.exits: list[int] = []

    def quad(self) -> int:
        """The first side of a new quad."""
        self.size += 1
        return 4 * self.size - 4

    def glue(self, s: int, t: int) -> None:
        self.link[s], self.link[t] = t, s

    def attach(self, s: int) -> int:
        """Glue a new quad to the side s; returns its side there."""
        t = self.quad() + self.rng.choice((1, 3) if s % 2 == 0 else (0, 2))
        self.glue(s, t)
        return t

    def grow(self, s: int, depth: int) -> None:
        """An exit or a random tree at the side s."""
        if depth == 0 or self.rng.random() < .5:
            self.exits.append(s)
            return
        t = self.attach(s)
        shapes = [(after(t), before(t))] * 4 + [(after(t), t ^ 2), (before(t), t ^ 2), (after(t),), ()]
        for u in self.rng.choice(shapes):
            self.grow(u, depth - 1)

    def go_on(self, s: int, steps: int, depth: int, stubs: list[int] | None = None) -> int:
        """Lengthen the track that leaves by the side s by some quads, each with something on one side: a
        tree, or an open question that is added to `stubs`."""
        for _ in range(steps):
            t = self.attach(s)
            u = self.rng.choice((after(t), before(t)))
            if stubs is None:
                self.grow(u, depth)
            else:
                stubs.append(u)
            s = t ^ 2
        return s

    def plant(self, ends: list[tuple[int, int]], crossings: int, steps: tuple[int, ...],
              stubs: list[int] | None = None) -> list[tuple[int, int]]:
        """`ends` are open sides with the names of their tracks. Let some of these tracks end at a new quad,
        where a new track crosses, with two new open ends. Then all ends become exits. Every track gets k_U
        <= 3 in this way, if the blocks are even, and k_U = 3 if every end is served."""
        ends = list(ends)
        for new in range(1000 + self.size, 1000 + self.size + crossings):
            s, _ = ends.pop(self.rng.randrange(len(ends)))
            t = self.attach(self.go_on(s, self.rng.choice(steps), self.rng.choice((0, 0, 1, 2)), stubs))
            ends += [(after(t), new), (before(t), new)]
        ends = [(self.go_on(s, self.rng.choice((0, 0, 0, 1, 2)), self.rng.choice((0, 0, 1))), t)
                for s, t in ends]
        self.exits += [s for s, _ in ends]
        return ends

    def ring(self, letters: list[str]) -> list[tuple[str, int, int, int | None]]:
        """A cycle of quads: T is a T-quad, P one at which something is planted. At a turn the track that
        arrives goes on (<), or the track that leaves comes from outside (>), or both end (+). The number of
        T-quads has to be even. Returns for every quad the letter, the sides by which the cycle enters and
        leaves, and the third side that is not closed, or None."""
        ring: list[tuple[str, int, int, int | None]] = []
        for c in letters:
            entry = self.attach(ring[-1][2]) if ring else self.quad()
            aside = self.rng.choice((after(entry), before(entry)))
            leave = entry ^ 2 if c in "TP" else aside
            ring.append((c, entry, leave, {"<": entry ^ 2, ">": leave ^ 2, "+": None}.get(c, aside)))
        self.glue(ring[-1][2], ring[0][1])
        return ring

    def add_full_track(self, block: list[int]) -> None:
        """Make a track that has both its ends in the given block, beside one of its exits."""
        s = block.pop(self.rng.randrange(len(block)))
        t = self.attach(s)
        u = self.attach(after(t))
        self.exits.remove(s)
        self.exits += [t ^ 2, after(u), before(u)]
        block += [t ^ 2, after(u), before(u)]


def random_blocks(exits: list[int], sizes: tuple[int, ...], rng: Random) -> list[list[int]]:
    exits = rng.sample(exits, len(exits))
    blocks = []
    while exits:
        size = rng.choice(sizes)
        blocks.append(exits[:size])
        exits = exits[size:]
    return blocks


def even_blocks(ends: list[tuple[int, int]], rng: Random, order: list[int] | None = None) -> list[list[int]]:
    """Blocks of even size of the given exits, not two of one track in a block; not crossing if an order is
    given."""
    track = dict(ends)
    for _ in range(200):
        blocks = random_blocks(list(track), (2, 2, 2, 4), rng)
        if all(len(b) % 2 == 0 and len({track[s] for s in b}) == len(b) for b in blocks):
            if order is None or do_not_cross(blocks, order):
                return blocks
    return []


def do_not_cross(blocks: list[list[int]], order: list[int]) -> bool:
    """Is there no p1, q1, p2, q2 in this order with p1, p2 in one block and q1, q2 in another one?"""
    block_of = {s: i for i, block in enumerate(blocks) for s in block}
    left = {i: len(block) for i, block in enumerate(blocks)}
    stack: list[int] = []
    for i in (block_of[s] for s in order if s in block_of):
        if left[i] == len(blocks[i]):
            stack.append(i)
        elif stack[-1] != i:
            return False
        left[i] -= 1
        if left[i] == 0:
            stack.pop()
    return True


def region_with_four_way(rng: Random) -> Region:
    """A tree with one four-way, and blocks that do not cross. Mostly a set U with k_U = 3 is planted, and
    sometimes also blocks for the tracks that cross U."""
    k = Builder(rng)
    x = k.quad()
    blocks: list[list[int]] = []
    if rng.random() < .1:
        for s in range(4):
            k.grow(k.go_on(x + s, rng.randint(0, 3), 2), 3)
    else:
        stubs: list[int] | None = [] if rng.random() < .5 else None
        planted = k.plant([(x + s, s % 2) for s in range(4)], rng.choice((1, 2, 2, 2, 2, 2, 2, 3, 4, 5)),
                          rng.choice(((0,), (1, 2, 3), (2, 4, 6), (6,))), stubs)
        if stubs:
            stubs_planted = k.plant([(s, s) for s in stubs], rng.choice((0, 0, 0, 1, 2)), (0,))
        blocks = even_blocks(planted, rng, exits_around(k, x))
        if stubs and blocks:
            blocks += nested_pairs(stubs_planted, blocks, exits_around(k, x), rng)
        for block in blocks:
            if rng.random() < .1:
                k.add_full_track(block)
    order = exits_around(k, x)
    planted_blocks = len(blocks)
    in_face = face_of(blocks, order)                        # the other exits get blocks within each face
    unfinished: dict[tuple[int, ...], list[list[int]]] = {}
    new = rng.choice((.05, .3, .7))
    for s in order:
        if s in in_face:
            stack = unfinished.setdefault(in_face[s], [])
            while stack and len(stack[-1]) % 2 == 0 and rng.random() < .7:
                stack.pop()
            if not stack or rng.random() < new:
                stack.append([])
                blocks.append(stack[-1])
            stack[-1].append(s)
    for _ in range(rng.choice((0, 0, 1, 3))):               # join blocks
        one, two = rng.randrange(len(blocks)), rng.randrange(min(len(blocks), planted_blocks or 1))
        if one != two:
            joined = [blocks[two] + blocks[one]] + [b for i, b in enumerate(blocks) if i not in (one, two)]
            if do_not_cross(joined, order):
                blocks = joined
    return list(range(k.size)), k.link, blocks


def face_of(blocks: list[list[int]], order: list[int]) -> dict[int, tuple[int, ...]]:
    """For the exits outside the blocks: two of them can be in one block, without crossings, if they get the
    same name."""
    place = {s: i for i, s in enumerate(order)}
    marks = [sorted(place[s] for s in block) for block in blocks]
    used = {s for block in blocks for s in block}
    return {s: tuple(bisect(m, place[s]) % len(m) for m in marks) for s in order if s not in used}


def nested_pairs(ends: list[tuple[int, int]], blocks: list[list[int]], order: list[int],
                 rng: Random) -> list[list[int]]:
    """Pairs of the given exits that do not cross each other or the blocks; not both ends of one track."""
    track, in_face = dict(ends), face_of(blocks, order)
    for _ in range(50):
        pairs, waiting = [], {}
        for s in (s for s in order if s in track):
            stack = waiting.setdefault(in_face[s], [])
            if stack and track[stack[-1]] != track[s] and rng.random() < .6:
                pairs.append([stack.pop(), s])
            else:
                stack.append(s)
        if not any(waiting.values()):
            return pairs
    return []


def exits_around(k: Builder, quad: int) -> list[int]:
    """The exits of a tree, counterclockwise."""
    exits, order, stack = set(k.exits), [], [quad + i for i in (3, 2, 1, 0)]
    while stack:
        s = stack.pop()
        if s in exits:
            order.append(s)
        elif s in k.link:
            t = k.link[s]
            stack += [before(t), t ^ 2, after(t)]
    return order


def region_with_cycle(rng: Random) -> Region:
    """A ring of T-quads and turns with trees at them; the blocks may cross. In most regions there are four
    T-quads with a planted set that has k = 3 when the ring is opened there."""
    k = Builder(rng)
    if rng.random() < .3:
        turns = rng.choice((0, 0, 1, 2, 3, 4, 6))
        letters = ["T"] * rng.choice((4, 4, 6)) + [rng.choice("<>>+") for _ in range(turns)]
        rng.shuffle(letters)
    else:
        letters = [c for _ in range(4) for c in ">P" + rng.choice(("<", "<", "TT<", ">", "><"))]
        if rng.random() < .2:
            letters[letters.index("P")] = "T"
    ring = k.ring(letters)
    blocks, used = [], set()
    for i, (c, entry, leave, free) in enumerate(ring):
        if c == "P":
            back, on = ring[i - 1], ring[(i + 1) % len(ring)]
            ends = [(free, 0), (back[3], 1)]
            if on[0] == ">":                                # c_i ends here, and the next track crosses it
                ends.append((on[3], 3))
                beyond = ring[(i + 2) % len(ring)]
                if beyond[0] == "<":
                    ends.append((beyond[3], 3))
            elif on[0] == "<":
                ends.append((on[3], 2))
            if used.isdisjoint(s for s, _ in ends) and len(ends) > 2:
                used |= {s for s, _ in ends}
                crossings = rng.choice((0, 0, 1)) if on[0] == ">" else rng.choice((1, 1, 1, 1, 1, 2, 3, 4, 5))
                blocks += even_blocks(k.plant(ends, crossings, (0, 0, 0, 1)), rng)
    for c, entry, leave, free in ring:
        if free is not None and free not in used:
            k.grow(free, rng.choice((0, 1, 2, 3)))
    rest = [s for s in k.exits if not any(s in block for block in blocks)]
    blocks += random_blocks(rest, rng.choice(((2,), (2, 2, 4), (1, 2, 3, 4, 5, 6))), rng)
    return list(range(k.size)), k.link, blocks


def renumbered(region: Region, rng: Random) -> Region:
    """The same region with other numbers of the quads, so that the tracks are taken in another order."""
    quads, link, blocks = region
    number = rng.sample(range(len(quads)), len(quads))
    new = {s: 4 * number[q] + s % 4 for q in quads for s in sides(q)}
    links = rng.sample(sorted(link.items()), len(link))
    return quads, {new[s]: new[t] for s, t in links}, [[new[s] for s in block] for block in blocks]


def random_complex(rng: Random) -> tuple[int, dict[int, int]]:
    """A complex as coloring.color_complex takes it: regions of both kinds, but without four-ways, whose exits
    are joined by rows of straight quads at random. It need not fit into the plane."""
    k = Builder(rng)
    for _ in range(rng.randint(1, 6)):
        if rng.random() < .4:
            turns = rng.choice((0, 0, 1, 2, 4))
            letters = ["T"] * rng.choice((4, 4, 6)) + [rng.choice("<>+") for _ in range(turns)]
            rng.shuffle(letters)
            for _, _, _, free in k.ring(letters):
                if free is not None:
                    k.grow(free, rng.choice((0, 0, 1, 2)))
        else:
            s = k.quad()
            for u in range(s, s + rng.choice((2, 3))):
                k.grow(u, rng.randint(1, 4))
    exits = rng.sample(k.exits, len(k.exits))
    while len(exits) > 1 and rng.random() < .97:
        s, t = exits.pop(), exits.pop()
        for _ in range((2 if (s + t) % 2 else 1) + rng.choice((0, 0, 0, 2))):
            s = k.attach(s) ^ 2
        k.glue(s, t)
    number = {q: i for i, q in enumerate(reach(0, k.link))}     # one connected part
    new = {s: 4 * i + s % 4 for q, i in number.items() for s in sides(q)}
    return len(number), {new[s]: new[t] for s, t in k.link.items() if s in new}
