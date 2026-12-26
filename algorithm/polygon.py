"""Orthogonal polygons with holes (Section 1.1): reading and checking the input."""
import json
from bisect import bisect_left, insort
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

Point = tuple[Fraction, Fraction]


class PolygonError(ValueError):
    """The input is not an orthogonal polygon with holes; the message says why."""


@dataclass
class Polygon:
    """The corners are numbered from 0 to n - 1, one boundary polygon after the other, so that P lies on
    the left.

    `x` and `y` are numbers of lines, not coordinates: no two vertical edges have the same x, and no two
    horizontal edges have the same y. They follow the order of the coordinates, and edges on one line are in
    the order of their numbers. By Section 10 the polygon may be treated as if such edges were moved apart in
    this order, because the algorithm uses nothing but comparisons."""
    points: list[Point]
    next: list[int]
    previous: list[int]
    holes: int
    x: list[int]
    y: list[int]

    @property
    def bound(self) -> int:
        """The number of guards that is always enough."""
        return (len(self.points) + self.holes) // 4


def load_polygon(path: str) -> Polygon:
    """Read {"outer": [[x, y], ...], "holes": [[[x, y], ...], ...]}. Decimal numbers are read exactly, and a
    fraction can be written as a string such as "1/3"."""
    with open(path, encoding="utf-8") as file:
        try:
            data = json.load(file, parse_float=Fraction)
        except ValueError as error:
            raise PolygonError(f"this is not a JSON file: {error}") from None
    if not isinstance(data, dict) or "outer" not in data or not isinstance(data.get("holes", []), list):
        raise PolygonError('the file must contain {"outer": [[x, y], ...], "holes": [[[x, y], ...], ...]}')
    if unknown := sorted(data.keys() - {"outer", "holes"}):
        raise PolygonError(f'unknown name "{unknown[0]}" in the file; only "outer" and "holes" are allowed')
    return make_polygon(data["outer"], data.get("holes", []))


def make_polygon(outer: Sequence, holes: Sequence[Sequence] = ()) -> Polygon:
    """Each boundary polygon is the list of its corners, in either direction. Coordinates are integers,
    Fractions, or anything else that Fraction accepts."""
    rings = [read_ring(ring, name(k)) for k, ring in enumerate([outer, *holes])]
    xs, ys = ({z: i for i, z in enumerate(sorted({p[c] for ring in rings for p in ring}))} for c in (0, 1))
    counterclockwise = check_position([[(xs[x], ys[y]) for x, y in ring] for ring in rings], rings)
    points: list[Point] = []
    following: list[int] = []
    previous: list[int] = []
    for k, ring in enumerate(rings):
        first, m = len(points), len(ring)
        points += ring if counterclockwise[k] == (k == 0) else ring[::-1]
        following += [first + (i + 1) % m for i in range(m)]
        previous += [first + (i - 1) % m for i in range(m)]
    lines = []
    for c in (0, 1):
        edges = [v for v, w in enumerate(following) if points[v][c] == points[w][c]]
        line = [0] * len(points)
        for i, v in enumerate(sorted(edges, key=lambda v: points[v][c])):
            line[v] = line[following[v]] = i
        lines.append(line)
    return Polygon(points, following, previous, len(rings) - 1, *lines)


def name(k: int) -> str:
    return f"hole {k}" if k else "the outer polygon"


def show(p: Point) -> str:
    return f"({p[0]}, {p[1]})"


def read_ring(ring: Sequence, where: str) -> list[Point]:
    """One boundary polygon, with horizontal and vertical edges in turn."""
    try:
        points = [(Fraction(x), Fraction(y)) for x, y in ring]
    except (TypeError, ValueError, OverflowError, ZeroDivisionError):
        raise PolygonError(f"{where} is not a list of pairs of numbers") from None
    if len(points) < 4:
        raise PolygonError(f"{where} has fewer than four corners")
    for i, q in enumerate(points):
        p, r = points[i - 1], points[(i + 1) % len(points)]
        if q == r:
            raise PolygonError(f"{where} has the corner {show(q)} twice in a row "
                               "(do not repeat the first corner at the end)")
        if q[0] != r[0] and q[1] != r[1]:
            raise PolygonError(f"the edge from {show(q)} to {show(r)} of {where} is neither horizontal nor "
                               "vertical")
        if (p[0] == q[0]) == (q[0] == r[0]):
            raise PolygonError(f"the two edges of {where} at {show(q)} lie on one line; omit this corner")
    return points


def check_position(rings: list[list[tuple[int, int]]], original: list[list[Point]]) -> list[bool]:
    """A horizontal line goes up and checks that no two edges have a common point, except for neighbors, that
    the holes are inside the outer polygon, and that none is inside another one. `rings` has integers in the
    order of the coordinates; `original` is for the messages. Tells which rings are counterclockwise."""
    horizontal: dict[int, list[tuple[int, int, int, int]]] = {}     # y -> (left x, right x, ring, index)
    starts: dict[int, list[tuple[int, int, int]]] = {}              # y -> (x, ring, index) of vertical edges
    stops: dict[int, list[tuple[int, int, int]]] = {}
    for k, ring in enumerate(rings):
        for i, (x, y) in enumerate(ring):
            x2, y2 = ring[(i + 1) % len(ring)]
            if y == y2:
                horizontal.setdefault(y, []).append((min(x, x2), max(x, x2), k, i))
            else:
                starts.setdefault(min(y, y2), []).append((x, k, i))
                stops.setdefault(max(y, y2), []).append((x, k, i))

    def fail(k: int, i: int, l: int, j: int):
        one, two = (f"the edge from {show(original[m][e])} to {show(original[m][(e + 1) % len(rings[m])])} "
                    f"of {name(m)}" for m, e in ((k, i), (l, j)))
        raise PolygonError(f"{one} and {two} have a common point")

    active: list[tuple[int, int, int]] = []                 # the vertical edges that meet the line
    counterclockwise: list[bool | None] = [None] * len(rings)
    around: list[int | None] = [None] * len(rings)          # the smallest ring around each ring
    for y in sorted(horizontal):
        for edge in starts.get(y, []):
            insort(active, edge)
            i = bisect_left(active, edge)
            for other in active[max(i - 1, 0):i] + active[i + 1:i + 2]:
                if other[0] == edge[0]:
                    fail(*other[1:], *edge[1:])
        line = sorted(horizontal[y])
        for one, two in zip(line, line[1:]):
            if two[0] <= one[1]:
                fail(*one[2:], *two[2:])
        for left, right, k, i in line:
            for _, l, j in active[bisect_left(active, (left,)):bisect_left(active, (right + 1,))]:
                if l != k or (j - i) % len(rings[k]) not in (1, len(rings[k]) - 1):
                    fail(k, i, l, j)
        for edge in stops.get(y, []):
            del active[bisect_left(active, edge)]
        for left, _, k, i in line:
            if counterclockwise[k] is None:                 # this is the lowest edge of the ring, at the left
                counterclockwise[k] = rings[k][i][0] == left
                place = bisect_left(active, (left,))
                if place:                                   # look at the nearest edge on the left
                    _, l, j = active[place - 1]
                    downward = rings[l][j][1] > rings[l][(j + 1) % len(rings[l])][1]
                    around[k] = l if downward == counterclockwise[l] else around[l]
    for k in range(1, len(rings)):
        if around[k] is None:
            raise PolygonError(f"{name(k)} is not inside the outer polygon")
        if around[k] != 0:
            raise PolygonError(f"{name(k)} is inside {name(around[k])}")
    return counterclockwise
