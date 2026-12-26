"""A separate check that the guards see the whole polygon P. It shares no code with the program that places
them.

usage: python3 check.py polygon.json result.json [--visibility]

The file result.json is written by guards.py --out. There are two tests, both with whole numbers only.

1. The quads prove it, for polygons of every size. All sides of all quads together pass every edge of P once,
with P on the left, and any other segment equally often in both directions. So for a point z on none of these
segments the winding numbers of the quads around z have the sum 1 if z is in P, and 0 if not. The quads are
convex and counterclockwise, so none of these numbers is negative. Hence the quads lie in P and cover it, and
it is enough that every quad has a guard at one of its corners. (If edges of P lie on one line, there may be
flat quads. They cover nothing and need no guard.)

2. Visibility, for small polygons or on demand. P is cut into rectangles by vertical lines. For one guard g
after the other, the pieces that are not yet seen are cut by all lines through g and a corner. Then g sees
all inner points of a piece or none of them, and one of them is tested. In the end no piece may be left.

That P is an orthogonal polygon with holes is taken for granted here; polygon.py checks it."""
import json
import sys
from collections import Counter
from fractions import Fraction
from math import gcd, lcm

LIMIT = 60                      # test 2 is run if there are at most so many corners, or on demand


class Wrong(Exception):
    """The guards are not correct, or the quads don't prove that they are."""


def check(polygon: dict, result: dict, visibility: bool | None = None) -> str:
    """Raises Wrong, or says what has been checked. The arguments are the contents of the two files."""
    rings = [polygon["outer"], *polygon.get("holes", [])]
    rings = [[(Fraction(x), Fraction(y)) for x, y in ring] for ring in rings]
    size = lcm(*(z.denominator for ring in rings for p in ring for z in p))
    whole = {p: (int(p[0] * size), int(p[1] * size)) for ring in rings for p in ring}
    rings = [[whole[p] for p in ring] for ring in rings]
    rings = [ring if (area(ring) > 0) == (k == 0) else ring[::-1] for k, ring in enumerate(rings)]
    n, h = len(whole), len(rings) - 1
    try:
        guards, *quads = [[whole[Fraction(x), Fraction(y)] for x, y in points]
                          for points in [result["guards"], *result["quads"]]]
    except KeyError:
        raise Wrong("a guard or a corner of a quad is not a corner of the polygon") from None
    if len(guards) > (n + h) // 4:
        raise Wrong(f"{len(guards)} guards are more than ({n} + {h})/4")
    check_quads(rings, set(guards), quads)
    report = f"checked: {len(guards)} guards <= ({n} + {h})/4; {len(quads)} quads cover P, each has a guard"
    if visibility or (visibility is None and n <= LIMIT):
        point = unseen_point(rings, guards)
        if point is not None:
            x, y = (Fraction(z, point[2] * size) for z in point[:2])
            raise Wrong(f"the point ({x}, {y}) is not seen")
        report += "; every point is seen"
    return report


def area(ring) -> int:
    return sum(p[0] * q[1] - q[0] * p[1] for p, q in zip(ring, ring[1:] + ring[:1]))


def check_quads(rings, guards, quads) -> None:
    balance: Counter = Counter()
    for sign, closed in [(1, quad) for quad in quads] + [(-1, ring) for ring in rings]:
        for p, q in zip(closed, closed[1:] + closed[:1]):
            balance[p, q] += sign
            balance[q, p] -= sign
    if any(balance.values()):
        raise Wrong("the quads don't fit together to the polygon")
    for quad in quads:
        if len(quad) != 4:
            raise Wrong("a quad does not have four corners")
        turns = [turn(quad[i - 2], quad[i - 1], (*quad[i], 1)) for i in range(4)]
        if min(turns) < 0:
            raise Wrong("a quad is not convex")
        if any(turns) and guards.isdisjoint(quad):
            raise Wrong("a quad has no guard at its corners")


# The points of test 2 are written as (x, y, w) with whole numbers, w > 0; this is the point (x/w, y/w).
def turn(p, q, r) -> int:
    """Positive if r is on the left of the line from p to q, negative if it is on the right."""
    return (q[0] - p[0]) * (r[1] - p[1] * r[2]) - (q[1] - p[1]) * (r[0] - p[0] * r[2])


def unseen_point(rings, guards):
    """A point of P that no guard sees, or None."""
    edges = [(p, q) for ring in rings for p, q in zip(ring, ring[1:] + ring[:1])]
    corners = [p for p, _ in edges]
    xs = sorted({p[0] for p in corners})
    pieces, begun = [], {}                  # begun: the two ends of an unfinished rectangle -> its left side
    for x1, x2 in zip(xs, xs[1:] + [xs[-1] + 1]):
        ys = sorted(p[1] for p, q in edges if min(p[0], q[0]) <= x1 and x2 <= max(p[0], q[0]))
        now = set(zip(ys[::2], ys[1::2]))
        for y1, y2 in begun.keys() - now:
            x = begun.pop((y1, y2))
            pieces.append([(x, y1, 1), (x1, y1, 1), (x1, y2, 1), (x, y2, 1)])
        begun |= {interval: x1 for interval in now - begun.keys()}
    for g in guards:
        walls = [(p, q) for p, q in edges if g not in (p, q)]
        left = []
        for piece in pieces:
            parts = [piece]
            for v in corners:
                if v != g:
                    parts = [half for part in parts for half in split(part, g, v)]
            unseen = [part for part in parts if not sees(g, inner_point(part), walls)]
            left += unseen if len(unseen) < len(parts) else [piece]
        pieces = left
    return inner_point(pieces[0]) if pieces else None


def split(piece, g, v):
    """The parts of a convex piece on the two sides of the line gv."""
    turns = [turn(g, v, p) for p in piece]
    if min(turns) >= 0 or max(turns) <= 0:
        return [piece]
    left, right = [], []
    for i, p in enumerate(piece):
        q, s, t = piece[i - 1], turns[i - 1], turns[i]
        if s * t < 0:
            cut = [abs(t) * a + abs(s) * b for a, b in zip(q, p)]
            common = gcd(*cut)
            left.append(tuple(z // common for z in cut))
            right.append(left[-1])
        if t >= 0:
            left.append(p)
        if t <= 0:
            right.append(p)
    return [left, right]


def inner_point(piece):
    return tuple(map(sum, zip(*piece)))


def sees(g, z, walls) -> bool:
    """z is an inner point of P, and no corner except g is on the line gz. So the segment is in P if it
    crosses no edge."""
    return not any(turn(g, p, z) * turn(g, q, z) < 0 and turn(p, q, z) * turn(p, q, (*g, 1)) < 0
                   for p, q in walls)


if __name__ == "__main__":
    names = [a for a in sys.argv[1:] if a != "--visibility"]
    if len(names) != 2:
        sys.exit(__doc__)
    contents = []
    for file_name in names:
        with open(file_name, encoding="utf-8") as file:
            contents.append(json.load(file, parse_float=str))
    try:
        print(check(*contents, True if "--visibility" in sys.argv else None))
    except Wrong as error:
        sys.exit(f"WRONG: {error}")
