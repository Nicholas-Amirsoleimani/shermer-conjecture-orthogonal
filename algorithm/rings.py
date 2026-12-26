"""The coloring of regions whose links form one cycle, the ring (Section 9). See regions.py for the
notation."""
from lists import CASES
from regions import (Assignment, Coloring, Links, Tracks, after, before, color_corridor, color_without_cycle,
                     reach, sides)


def color_with_cycle(quads: list[int], link: Links, blocks: list[list[int]]) -> Coloring:
    """Proposition 5.4: at most one break, and all blocks are good."""
    ring = find_ring(quads, link)
    t_quads = [s for s in ring if link.get(s ^ 2) in ring]  # the ring passes these quads straight
    exits = {s for block in blocks for s in block}
    for s in t_quads:
        if not any(u in link or u in exits for u in (after(s), before(s))):
            return open_at_straight_quad(quads, link, blocks, s)
    if len(t_quads) == len(ring):
        CASES["Section 9: no turn"] += 1
        cut = Cut(quads, link, blocks, t_quads[0])
        axis: Assignment = {}
        cut.tracks.put_back(axis, cut.tracks.peel(cut.tracks.all)[1])
        return cut.close_with_equal_pairs(cut.paint(axis))
    cuts = []
    for s in t_quads[:3]:
        cuts.append(Cut(quads, link, blocks, s))
        if (fair := cuts[-1].fair_assignment()) is not None:
            return cuts[-1].close_with_three_axes(fair)
    for cut in cuts:
        if (fair := cut.solve_core()) is not None:
            CASES["Section 9: Step 6, more than four tracks"] += 1
            return cut.close_with_three_axes(fair)
    return close_obstructed_ring(quads, link, blocks, cuts)


def find_ring(quads: list[int], link: Links) -> dict[int, None]:
    """The sides by which the cycle leaves its quads, in their order."""
    degree = {q: sum(s in link for s in sides(q)) for q in quads}
    ends = [q for q in quads if degree[q] == 1]
    for q in ends:                                          # the list grows during the loop
        degree[q] = 0
        for p in (link[s] // 4 for s in sides(q) if s in link):
            degree[p] -= 1
            if degree[p] == 1:
                ends.append(p)
    s = next(s for s in link if degree[s // 4] > 1 and degree[link[s] // 4] > 1)
    ring: dict[int, None] = {}
    while s not in ring:
        ring[s] = None
        t = link[s]
        s = next(u for u in (after(t), t ^ 2, before(t)) if u in link and degree[link[u] // 4] > 1)
    return ring


def open_at_straight_quad(quads: list[int], link: Links, blocks: list[list[int]], s: int) -> Coloring:
    """The quad with the side s has lost its third exit in the induction (see coloring.py) and is straight
    now. It is a row between two exits p and q of a region without a cycle. This region gets the block {p, q},
    and then the row costs at most one break (Lemma 5.1)."""
    CASES["Section 9: a quad of the ring has become straight"] += 1
    p, q = link[s ^ 2], link[s]
    links = {u: v for u, v in link.items() if u not in (p, q, s, s ^ 2)}
    color = color_without_cycle([quad for quad in quads if quad != s // 4], links, blocks + [[p, q]])
    color_corridor(color, p, [s ^ 2], q)
    return color


class Cut:
    """The region K_i, in which the ring is opened at the link by which it leaves the T-quad Q_i. `minus` and
    `plus` are the two sides of this link, `third` and `closed` are the other sides of Q_i; c1, c2, r are the
    tracks c_i', c_i'', r_i. `fair_assignment` also stores the core and the order in which the other tracks
    were taken out."""

    def __init__(self, quads: list[int], link: Links, blocks: list[list[int]], minus: int):
        self.minus, self.plus = minus, link[minus]
        links = {s: t for s, t in link.items() if s not in (self.minus, self.plus)}
        self.tracks = Tracks(quads, links, blocks)
        self.third = next(s for s in (after(minus), before(minus)) if s in link or s in self.tracks.exits)
        self.closed = self.third ^ 2
        self.c1, self.c2, self.r = (self.tracks.of[s] for s in (self.minus, self.plus, self.third))

    def fair_assignment(self) -> Assignment | None:
        """Steps 1 to 4, with the two additional crossings. The core, the largest set of tracks with k >= 3,
        takes the place of Z_i; Section 11 shows that Steps 1 to 7 hold for it, too. Returns None if there is a
        block B_i."""
        tracks = self.tracks
        tracks.add_crossing(self.c2, self.c1)
        tracks.add_crossing(self.c2, self.r)
        self.core, self.order, _ = tracks.peel(tracks.all)
        if not self.core:
            CASES["Section 9: no obstruction at a cut"] += 1
            return self.complete({})
        inside = self.core & self.arm()
        outside = self.core - inside
        for support, full in zip(tracks.support, tracks.full):
            both = support + full
            if len(support) % 2 == 0 and inside.intersection(both) and outside.intersection(both):
                return None
        CASES["Section 9: Step 4, no block B_i"] += 1
        axis: Assignment = {}
        in_arm: Assignment = {}
        tracks.put_back(axis, tracks.peel(outside)[1])      # by Step 1 nothing is left of the two parts
        tracks.put_back(in_arm, tracks.peel(inside)[1])
        old, new = in_arm[self.r], 6 - axis[self.c1] - axis[self.c2]
        return self.complete(axis | {t: {old: new, new: old}.get(d, d) for t, d in in_arm.items()})

    def solve_core(self) -> Assignment | None:
        """Step 6. Returns None if the core consists of four tracks."""
        axis = self.tracks.system(self.core, (self.c2, self.r)).solve()
        return None if axis is None else self.complete(axis)

    def complete(self, axis: Assignment) -> Assignment:
        self.tracks.put_back(axis, self.order)
        return axis

    def arm(self) -> set[int]:
        """The tracks that contain the third side of Q_i or pass a quad behind it."""
        behind = self.tracks.link.get(self.third)
        quads = [] if behind is None else reach(behind // 4, self.tracks.link, [self.third // 4])
        return {self.r} | {self.tracks.of[4 * q + i] for q in quads for i in (0, 1)}

    def paint(self, axis: Assignment) -> Coloring:
        color: Coloring = {}
        self.tracks.paint(axis, self.minus, (0, axis[self.c1]), color)
        return color

    def close_with_three_axes(self, axis: Assignment) -> Coloring:
        """Lemma 9.1(i): c_i', c_i'', and r_i have different axes. This makes one break."""
        color = self.paint(axis)
        color[self.minus] = color[self.plus][::-1]
        one, two = color[before(self.third)], color[after(self.third)]      # the sides of Q_i on the ring
        m, = set(one) & set(two)
        u, = {0, 1, 2, 3} - set(one) - set(two)
        color[self.closed] = two[1], one[0]
        if one[1] == m:
            color[self.third] = m, u
        elif two[0] == m:
            color[self.third] = u, m
        else:
            color[self.third], color[self.closed] = (one[1], two[0]), (m, u)
        if self.third in self.tracks.link:
            self.tracks.paint(axis, self.tracks.link[self.third], color[self.third][::-1], color)
        return color

    def close_with_equal_pairs(self, color: Coloring) -> Coloring:
        """Lemma 9.1(ii): the two sides of the link have the same colors. One break if they are exchanged."""
        new = color[self.plus][::-1]
        if color[self.minus] != new:
            first, second = color[self.closed]
            color[self.closed] = (new[1], second) if self.closed == after(self.minus) else (first, new[0])
            color[self.minus] = new
        return color


def close_obstructed_ring(quads: list[int], link: Links, blocks: list[list[int]],
                          cuts: list[Cut]) -> Coloring:
    """Steps 8 and 9: the core at every cut consists of four tracks c_i', c_i'', r_i, v_i."""
    level = Cut(quads, link, blocks, cuts[0].minus)         # level 1 without the additional crossings
    tracks = level.tracks
    axis: Assignment = {}
    for i, cut in enumerate(cuts):                          # i = 0, 1, 2; the axis d_i of c_i is i + 1
        v, = cut.core - {cut.c1, cut.c2, cut.r}
        for s, d in ((cut.minus, i), (cut.plus, i), (cut.third, i + 1), (cut.tracks.end[v], i + 2)):
            axis[tracks.of[s]] = d % 3 + 1
    tracks.put_back(axis, tracks.peel(tracks.all, set(axis))[1])
    color = level.paint(axis)
    difference = color[level.minus][0] ^ color[level.plus][1]
    if difference in (0, 1):
        CASES["Section 9: Step 9, closed at Q_1"] += 1
        return level.close_with_equal_pairs(color)
    CASES["Section 9: Step 9, closed at another Q_j"] += 1
    cut = cuts[difference - 1]
    links = {s: t for s, t in link.items() if s not in (level.minus, level.plus, cut.minus, cut.plus)}
    for q in reach(cut.minus // 4, links):                  # now the colors fit at Q_1, but not at Q_j
        for s in sides(q):
            color[s] = color[s][0] ^ difference, color[s][1] ^ difference
    return cut.close_with_equal_pairs(color)
