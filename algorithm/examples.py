"""Polygons for the tests and for timing.py, most of them random.

A polygon is a pair (outer polygon, list of holes), as the function guards.place_guards takes it."""
from random import Random

Ring = list[tuple[int, int]]
Rings = tuple[Ring, list[Ring]]

FIGURE_1: Rings = ([(0, 0), (8, 0), (8, 7), (6, 7), (6, 5), (4, 5), (4, 8), (0, 8)],
                   [[(1, 3), (1, 6), (2, 6), (2, 3)], [(3, 1), (3, 4), (7, 4), (7, 2), (5, 2), (5, 1)]])
FIGURE_3B: Rings = ([(0, 0), (11, 0), (11, 11), (0, 11)],
                    [[(2, 1), (2, 3), (7, 3), (7, 1)], [(8, 2), (8, 7), (10, 7), (10, 2)],
                     [(4, 8), (4, 10), (9, 10), (9, 8)], [(1, 4), (1, 9), (3, 9), (3, 4)],
                     [(5, 5), (5, 6), (6, 6), (6, 5)]])
FIGURE_3C: Rings = ([(0, 0), (13, 0), (13, 13), (0, 13)],
                    [[(2, 1), (2, 3), (9, 3), (9, 1)], [(10, 2), (10, 9), (12, 9), (12, 2)],
                     [(4, 10), (4, 12), (11, 12), (11, 10)], [(1, 4), (1, 11), (3, 11), (3, 4)],
                     [(5, 6), (5, 8), (6, 8), (6, 6)], [(7, 5), (7, 7), (8, 7), (8, 5)]])


def hoffmann(k: int, square: bool) -> Rings:
    """Section 12: k copies of Hoffmann's polygon, and a square with a square hole if `square`, joined by a
    passage. All floor((n + h)/4) guards are needed."""
    outer, holes = [], []
    for i in range(k):
        x, more = 31 * i, i < k - 1 or square
        outer += [(x + 12, 2 if i else 0), (x + 12, 10), (x, 10),
                  (x, 21), (x + 24, 21), (x + 24, 2 if more else 0)]
        holes += [[(x + 2, 19), (x + 9, 19), (x + 9, 12), (x + 2, 12)],
                  [(x + 14, 16), (x + 21, 16), (x + 21, 5), (x + 14, 5)]]
    if square:
        x = 31 * k + 12
        outer += [(x, 2 if k else 0), (x, 15), (x + 15, 15), (x + 15, 0)]
        holes.append([(x + 4, 11), (x + 11, 11), (x + 11, 4), (x + 4, 4)])
    return outer, holes


def pillars(k: int, rng: Random, step: int = 40) -> Rings:
    """A rectangle with k * k rectangular holes. Many edges lie on one line if `step` is small."""
    holes = []
    for i in range(k):
        for j in range(k):
            x1, x2 = sorted(rng.sample(range(1, step), 2))
            y1, y2 = sorted(rng.sample(range(1, step), 2))
            holes.append([(i * step + x1, j * step + y1), (i * step + x2, j * step + y1),
                          (i * step + x2, j * step + y2), (i * step + x1, j * step + y2)])
    return [(0, 0), (k * step, 0), (k * step, k * step), (0, k * step)], holes


def pinwheels(a: int, b: int, rng: Random) -> Rings:
    """A rectangle with a * b groups of five holes, four around the fifth; a third of the holes are L-shaped.
    Many groups give a region with a cycle, and the L-shaped holes make turns in the ring."""
    holes = []
    r = rng.randint
    for i in range(a * b):
        low, high = r(70, 90), r(150, 170)
        group = [(r(10, 50), r(10, 50), high - r(2, 18), low - r(1, 9)),
                 (high + r(1, 9), r(10, 50), r(190, 230), high - r(10, 20)),
                 (low + r(10, 20), high + r(1, 9), r(190, 230), r(190, 230)),
                 (r(10, 50), low + r(10, 20), low - r(1, 9), r(190, 230)),
                 (low + r(20, 30), low + r(20, 30), high - r(20, 30), high - r(20, 30))]
        mirror = rng.random() < .5
        for x1, y1, x2, y2 in group:
            hole = [(x1, y1), (x2, y1), (x2, y2), (x1, y2)]
            if rng.random() < .35:                          # cut off a corner
                k, x, y = r(0, 3), r(x1 + 1, x2 - 1), r(y1 + 1, y2 - 1)
                (p, q), steep = hole[k], k % 2
                hole[k:k + 1] = [(p, y), (x, y), (x, q)] if steep == 0 else [(x, q), (x, y), (p, y)]
            holes.append([(240 * (i % a) + (240 - x if mirror else x), 240 * (i // a) + y) for x, y in hole])
    return [(-9, -7), (240 * a + 5, -7), (240 * a + 5, 240 * b + 6), (-9, 240 * b + 6)], holes


def carved(width: int, height: int, tries: int, rng: Random) -> Rings:
    """A rectangle of unit squares from which small rectangles are taken out; many edges lie on one line."""
    cells = {(x, y) for x in range(width) for y in range(height)}
    for _ in range(tries):
        w, h = rng.choice([(1, 1), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (3, 1)])
        x, y = rng.randint(0, width - w), rng.randint(0, height - h)
        taken = {(x + i, y + j) for i in range(w) for j in range(h)}
        if can_go(cells, taken, (x - 1, y - 1, x + w, y + h)):
            cells -= taken
    return outline(cells)


def can_go(cells: set, taken: set, window: tuple[int, int, int, int]) -> bool:
    """Is `cells` without `taken` still connected near the taken cells, and do no two cells touch only at a
    corner?"""
    x1, y1, x2, y2 = window
    left = {(x, y) for x in range(x1, x2 + 1) for y in range(y1, y2 + 1)} & cells - taken
    if not left or not taken <= cells:
        return False
    for x, y in ((x, y) for x in range(x1 - 1, x2 + 1) for y in range(y1 - 1, y2 + 1)):
        square = (x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)
        a, b, c, d = (cell in cells and cell not in taken for cell in square)
        if a == c and b == d and a != b:
            return False
    stack = [min(left)]
    left.remove(stack[0])
    while stack:
        x, y = stack.pop()
        for cell in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
            if cell in left:
                left.remove(cell)
                stack.append(cell)
    return not left


def outline(cells: set[tuple[int, int]]) -> Rings:
    """The boundary of a connected set of unit squares, no two of which touch only at a corner."""
    step = {}
    for x, y in cells:
        square = (x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)
        beside = (x, y - 1), (x + 1, y), (x, y + 1), (x - 1, y)
        step |= {square[i]: square[(i + 1) % 4] for i in range(4) if beside[i] not in cells}
    rings = []
    while step:
        ring = [min(step)]                                      # the first ring is the outer polygon
        while step[ring[-1]] != ring[0]:
            ring.append(step[ring[-1]])
        for p in ring:
            del step[p]
        rings.append([q for p, q, r in zip(ring[-1:] + ring, ring, ring[1:] + ring[:1])
                      if (p[0] == q[0]) != (q[0] == r[0])])
    return rings[0], rings[1:]


def comb(k: int) -> Rings:
    """A bar with k + 1 teeth."""
    return outline({(x, 0) for x in range(2 * k + 1)} | {(2 * i, 1) for i in range(k + 1)})


def spiral(turns: int) -> Rings:
    x = y = 0
    cells, length = {(0, 0)}, 2
    for t in range(turns):
        dx, dy = ((1, 0), (0, 1), (-1, 0), (0, -1))[t % 4]
        for _ in range(length):
            x, y = x + dx, y + dy
            cells.add((x, y))
        length += 1 if t % 2 else 2 if t % 4 == 0 else 1
    return outline(cells)


def staircase(k: int) -> Rings:
    """A long corridor that goes right and up in turn."""
    return outline({(2 * i + j, 2 * i) for i in range(k) for j in range(3)}
                   | {(2 * i + 2, 2 * i + 1) for i in range(k)})


def moved_apart(rings: Rings, rng: Random) -> Rings:
    """General position: edges on one line are moved apart a little, in a random order."""
    outer, holes = rings
    size = 4 * sum(map(len, [outer, *holes]))
    result = []
    for ring in [outer, *holes]:
        shift = {}
        for i, (p, q) in enumerate(zip(ring, ring[1:] + ring[:1])):
            shift[i] = 0 if p[0] == q[0] else 1, rng.randrange(size)
        moved = []
        for i, (x, y) in enumerate(ring):
            by = dict([shift[i - 1 if i else len(ring) - 1], shift[i]])
            moved.append((x * 2 * size + by[0], y * 2 * size + by[1]))
        result.append(moved)
    return result[0], result[1:]
