"""Cutting an orthogonal polygon into convex quads (Section 2; the data structure is that of Section 11)."""
from bisect import bisect_left, bisect_right

from polygon import Polygon

Quad = tuple[int, int, int, int]

# The chain F_0 ... F_k over an interval is kept as a binary tree. By (M) every part of a chain has a top
# edge. So a chain is written as (a, b, before, behind): its top edge, from the black corner a to the white
# corner b, and the chains before and behind this edge. A chain that consists of a single post is None.
Chain = tuple | None


def cut(polygon: Polygon) -> tuple[list[Quad], dict[int, int]]:
    """Theorem 2.1. Returns the quads and the links. A quad is given by its corners, counterclockwise and
    with a black one at the beginning. Side i of the quad q, from corner i to corner i + 1, has the number
    4q + i, and the dictionary of the links maps the two sides of each link to each other."""
    x, y, following, previous = polygon.x, polygon.y, polygon.next, polygon.previous
    quads: list[Quad] = []
    # The intervals in which the sweep line meets P, from left to right: first posts, last posts, chains.
    first: list[int] = []
    last: list[int] = []
    chains: list[Chain] = []
    black = [v for v in range(len(x)) if y[v] == y[following[v]]]
    for c in sorted(black, key=lambda v: y[v]):
        d = following[c]                                    # the edge from c = bl(E) to d = wh(G)
        if x[c] < x[d]:                                     # a floor joins two chains
            i, left, right, one, two = bisect_left(first, x[c]), x[c], x[d], None, None
            if y[previous[c]] < y[c]:                       # E goes down; its interval has the last post E
                i -= 1
                left, _, one = first.pop(i), last.pop(i), chains.pop(i)
            if y[following[d]] < y[d]:                      # G goes down; its interval has the first post G
                _, right, two = first.pop(i), last.pop(i), chains.pop(i)
            above = [(left, right, (c, d, one, two))]
        else:                                               # a ceiling over the chain of one interval
            i = bisect_right(first, x[d]) - 1
            left, right = first.pop(i), last.pop(i)
            before, behind = put_ceiling(chains.pop(i), c, d, x, y, quads)
            above = [(left, x[d], before)] if left < x[d] else []
            above += [(x[c], right, behind)] if x[c] < right else []
        first[i:i], last[i:i], chains[i:i] = zip(*above) if above else ((), (), ())
    side = {(quad[i], quad[(i + 1) % 4]): 4 * q + i for q, quad in enumerate(quads) for i in range(4)}
    return quads, {s: side[w, v] for (v, w), s in side.items() if (w, v) in side}


def put_ceiling(chain: Chain, c: int, d: int, x: list[int], y: list[int],
                quads: list[Quad]) -> tuple[Chain, Chain]:
    """Lemma 2.2. The segment from c = bl(E) to d = wh(G) lies over the chain F_0 ... F_k. Exchanges replace
    it and the edges of the chain by posts and by the chains F_0 ... F_i G and E F_j ... F_k, which are
    returned."""
    left = right = None
    todo = [(chain, c, d)]
    while todo:
        chain, c, d = todo.pop()
        if x[c] > x[d]:
            a, b, before, behind = chain
            quads.append((a, b, c, d))                      # an exchange: ab and cd are replaced by ad and cb
            todo += [(before, a, d), (behind, c, b)]
        elif x[c] < x[d] and y[c] < y[d]:                   # the segment is the top edge of a longer chain
            left = c, d, chain, None
        elif x[c] < x[d]:
            right = c, d, None, chain
    return left, right                                      # if x[c] = x[d], the segment is a post
