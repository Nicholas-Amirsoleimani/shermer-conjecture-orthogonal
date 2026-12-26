"""Coloring a complex of quads with at most one break for every independent cycle (Theorem 4.1).

This is the induction of Section 5: take out a region, color the rest, and fit the two together again with a
permutation of the four colors. The order of the steps is that of Section 11, "The order of the regions".
Sides, links, and colors are written as in regions.py.

The regions K_1, ..., K_N are numbered so that every region except K_1 is joined by a corridor to an earlier
one, and they are taken out from the last one to the first one. Then only one connected part is left when K_j
is taken out. It consists of K_1, ..., K_{j-1} and of rows of straight quads between them. An exit that has
lost its row becomes a closed side. A quad that has become straight in this way stays in its region. This
makes no difference in Section 8, and none in Section 9 either if the quad is not on the ring; see
open_at_straight_quad in rings.py for the other case."""
from collections import Counter
from itertools import permutations
from typing import NamedTuple

from lists import CASES
from regions import Coloring, Links, color_corridor, color_without_cycle, paint_quad, reach, sides
from rings import color_with_cycle


class Corridor(NamedTuple):
    """A row of straight quads between the exits p and q; `row` has the sides by which one enters them on the
    way to q."""
    p: int
    row: list[int]
    q: int


def color_complex(size: int, link: Links) -> Coloring:
    """Theorem 4.1, for the connected complex with the quads 0, ..., size - 1."""
    regions, corridors = find_regions(size, link)
    if not regions:
        return color_straight_ring(link)
    color: Coloring = {}
    partner = {c.p: c.q for c in corridors}                 # exit -> the exit at the other end of its row
    rows = [take_out_region(region, link, partner, color) for region in reversed(regions)]
    for region, rows_to_rest in zip(regions[1:], rows[-2::-1]):
        fit(region, rows_to_rest, color)
    for c in corridors:
        if c.p < c.q:                                       # every corridor was found from both ends
            color_corridor(color, *c)
    return color


def find_regions(size: int, link: Links) -> tuple[list[list[int]], list[Corridor]]:
    """The regions (Section 3), in an order in which each one is joined to an earlier one, and the
    corridors."""
    pattern = [[s in link for s in sides(q)] for q in range(size)]
    straight = {q for q in range(size) if pattern[q] in ([True, False] * 2, [False, True] * 2)}
    start = next((q for q in range(size) if q not in straight), None)
    if start is None:
        return [], []
    regions = [reach(start, link, straight)]
    corridors, seen = [], set(regions[0])
    for region in regions:                                  # the list grows during the loop
        for p in (s for q in region for s in sides(q) if link.get(s, -4) // 4 in straight):
            row = [link[p]]
            while link[row[-1] ^ 2] // 4 in straight:
                row.append(link[row[-1] ^ 2])
            corridors.append(Corridor(p, row, link[row[-1] ^ 2]))
            if corridors[-1].q // 4 not in seen:
                regions.append(reach(corridors[-1].q // 4, link, straight))
                seen.update(regions[-1])
    return regions, corridors


def color_straight_ring(link: Links) -> Coloring:
    """Statement (5.3): two colors in turn along one boundary curve, and the other two along the other one."""
    CASES["Section 5: rings of straight quads"] += 1
    color: Coloring = {}
    s, pair = min(link), (0, 1)
    while s not in color:
        paint_quad(color, s, pair, 2)
        s, pair = link[s ^ 2], color[s ^ 2][::-1]
    return color


def take_out_region(region: list[int], link: Links, partner: Links, color: Coloring) -> list[tuple[int, int]]:
    """Lemma 5.2: color K_j, the last region that is left, so that all its blocks are good, and remove its
    rows. If the block B of the rows to the rest is good only by (beta), then some axis occurs at exactly two
    exits in B, with opposite signed pairs, and the other ends of the two rows are joined by a new row.
    Returns the rows from K_j to the rest, with their exits in K_j first."""
    member = set(region)
    rows = [(p, partner[p]) for q in region for p in sides(q) if p in partner]
    loops = [[p, q] for p, q in rows if q // 4 in member and p < q]
    outward = [(p, q) for p, q in rows if q // 4 not in member]
    inside = {s: link[s] for q in region for s in sides(q) if s in link and link[s] // 4 in member}
    color |= color_region(region, inside, loops + ([[p for p, _ in outward]] if outward else []))
    CASES["Section 5: rows from K to K"] += len(loops)
    for p, _ in rows:
        del partner[p]
    by_axis: dict[int, list[tuple[int, int]]] = {1: [], 2: [], 3: []}
    for p, q in outward:
        del partner[q]
        by_axis[color[p][0] ^ color[p][1]].append((p, q))
    if any(len(ends) % 2 for ends in by_axis.values()):
        CASES["Section 5: B is good by (alpha)"] += 1
    elif outward:
        CASES["Section 5: B is good by (beta)"] += 1
        for ends in by_axis.values():
            if len(ends) == 2 and product(*(signed_pair(color, p) for p, _ in ends)) == -1:
                (_, s), (_, t) = ends
                partner[s], partner[t] = t, s
                break
        else:
            raise RuntimeError("a block is not good, so there is an error in the program")
    return outward


def color_region(quads: list[int], link: Links, blocks: list[list[int]]) -> Coloring:
    """Color a region so that all blocks are good, without breaks if its links form a tree (Proposition 5.3),
    and with at most one break if they form one cycle (Proposition 5.4)."""
    if len(link) // 2 < len(quads):
        CASES["Section 5: regions without a cycle"] += 1
        return color_without_cycle(quads, link, blocks)
    CASES["Section 5: regions with a cycle"] += 1
    return color_with_cycle(quads, link, blocks)


# ------------------------------------------------------------------ signed pairs and permutations
def vector(x: int, y: int) -> int:
    """The six pairs of colors as numbers; opposite vectors, the complementary pairs, differ in the last
    bit."""
    return 2 * (x ^ y) + (x != 0 and y != 0)


def signed_pair(color: Coloring, s: int) -> int:
    return vector(*color[s]) ^ s % 2


def product(g: int, h: int) -> int:
    """The scalar product of two signed pairs."""
    return 1 if g == h else -1 if g == h ^ 1 else 0


# Every permutation of the colors, and what it does to the pairs.
PAIRS = list(permutations(range(4), 2))
PERMUTATIONS = [(sigma, {vector(x, y): vector(sigma[x], sigma[y]) for x, y in PAIRS})
                for sigma in permutations(range(4))]


def fit(region: list[int], rows: list[tuple[int, int]], color: Coloring) -> None:
    """Lemma 5.2: permute the colors of K_j so that its rows to the rest, which has its final colors, cost as
    little as possible. They cost |B| + w breaks, where w is the sum of the scalar products at the rows (Lemma
    5.1)."""
    ends = Counter((signed_pair(color, p), signed_pair(color, q)) for p, q in rows)
    sigma, _ = min(PERMUTATIONS, key=lambda s: sum(m * product(s[1][g], h) for (g, h), m in ends.items()))
    for s in (s for q in region for s in sides(q)):
        x, y = color[s]
        color[s] = sigma[x], sigma[y]
