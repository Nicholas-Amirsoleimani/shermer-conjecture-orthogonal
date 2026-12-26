"""Forests with lists (Section 7), solved leaf by leaf as in Section 11, "Systems".

A system is a forest together with lists, which are sets of nodes. Every node gets one of the colors 1, 2, 3.
An edge or a list is satisfied if some color occurs in it a number of times that does not have the parity of
its size."""
from collections import Counter
from typing import Collection, Iterable

COLORS = frozenset({1, 2, 3})
CASES: Counter = Counter()              # how often each case of the proof was reached, for the tests


def parities(colors: Iterable[int]) -> int:
    """The vector e(b) of the paper for a set b with these colors: bit c is 1 if the color c occurs an odd
    number of times."""
    odd = 0
    for c in colors:
        odd ^= 1 << c
    return odd


def forbidden(others: int, size: int) -> int:
    """The color that the last node of a set of the given size must not get if the set shall be satisfied, or
    0 if there is none. `others` are the parities of the colors of the other nodes. By equation (7.1) there
    is at most one."""
    return {2: 1, 4: 2, 8: 3}.get(others ^ (0b1110 if size % 2 else 0), 0)


class System:
    """A forest with lists. The total of a node is the number of its edges and lists."""

    def __init__(self, nodes: Iterable[int], edges: Iterable[tuple[int, int]],
                 lists: Iterable[Iterable[int]]):
        self.near: dict[int, set[int]] = {t: set() for t in nodes}
        for t, u in edges:
            self.near[t].add(u)
            self.near[u].add(t)
        self.lists = [set(members) for members in lists]
        self.lists_of: dict[int, set[int]] = {t: set() for t in self.near}
        for i, members in enumerate(self.lists):
            for t in members:
                self.lists_of[t].add(i)
        self.removed: list[tuple[int, int, int, int, int]] = []     # t, p, i, j, and the size of the list j

    def solve(self) -> dict[int, int] | None:
        """Lemma 7.2, for a tree with at least two nodes, all of total 3, and lists of even size. Returns
        None if there is no solution; then there are four nodes, and the edges and lists are their six
        pairs."""
        if len(self.near) == 2:
            CASES["Lemma 7.2: two nodes"] += 1
            return dict(zip(self.near, (1, 2)))
        last = self._reduce(set())
        if last is None:
            CASES["Lemma 7.2: four nodes, no solution"] += 1
            return None
        CASES["Lemma 7.2: solution"] += 1
        color: dict[int, int] = {}
        self._color_part(last, color, {})
        return self._restore(color)

    def solve_evenly(self, roots: list[int], a: int, b: int) -> dict[int, int]:
        """Lemma 7.3: every tree has exactly one root, of total 1; the other nodes, at least one, have total
        3. The roots get the colors a and b only, and an even number of them gets a."""
        color: dict[int, int] = {}
        wish = dict.fromkeys(roots, b)
        last = self._reduce(set(roots))
        if last is None:
            CASES["Lemma 7.3: one node left"] += 1
            t, = self.near.keys() - set(roots)
            free, = self.near[t]
            color |= wish | {t: 6 - a - b}
            for i in {i for r in roots for i in self.lists_of[r]} - self.lists_of[t]:
                if len(self.lists[i]) % 2 == 0:
                    color[min(self.lists[i])] = a
            if sum(color[r] == a for r in roots) % 2:
                color[free] = a
        else:
            CASES["Lemma 7.3: cancellation"] += 1
            part = set(self._part(last))
            for r in roots:
                if r not in part and r not in color:
                    wish[r] = 0                             # r lies in no other part
                    self._color_part(r, color, wish, frozenset({a, b}))
            if sum(color.get(r) == a for r in roots) % 2:
                wish[next(r for r in roots if r in part)] = a
            self._color_part(last, color, wish)
        return self._restore(color)

    def _reduce(self, roots: set[int]) -> int | None:
        """Lemma 7.1(ii) and (iii): remove a leaf t with the neighbor p, and replace its two lists b, b' by
        the list M, as long as there are two nodes that are not roots. Stops after the first cancellation and
        returns a node that has total at most 1 now. Returns None if there was no cancellation, or if M is
        empty for all leaves: then the system is a path t - p - c with the lists {t, c} and {t, p, c}, and it
        has no solution."""
        inner = len(self.near) - len(roots)
        leaves = [t for t in self.near if len(self.near[t]) == 1 and t not in roots]
        while inner > 1:
            t = leaves.pop()
            p, = self.near[t]
            i, j = sorted(self.lists_of[t], key=lambda i: len(self.lists[i]))
            if self.lists[j] == self.lists[i] ^ {p}:        # M is empty
                CASES["Lemma 7.1(iii): M is empty"] += 1    # then the nodes of the shorter list are leaves
                t = next(c for c in self.lists[i] if c != t)
                if p in self.near[t]:
                    return None
                p, = self.near[t]
            size = len(self.lists[i]) + len(self.lists[j])
            self._remove(t, p, i, j)
            inner -= 1
            if len(self.lists[j]) < size - 1:
                inner_nodes = self.near.keys() - roots
                return next(u for u in inner_nodes if len(self.near[u]) + len(self.lists_of[u]) < 2)
            if len(self.near[p]) == 1 and p not in roots:
                leaves.append(p)
        return None

    def _remove(self, t: int, p: int, i: int, j: int) -> None:
        """Turn the longer list j into M, the symmetric difference of {p} and the two lists without t."""
        self.removed.append((t, p, i, j, len(self.lists[j])))
        del self.near[t], self.lists_of[t]
        self.near[p].remove(t)
        self.lists[j].remove(t)
        for u in self.lists[i] - {t}:
            self.lists_of[u].remove(i)
        for u in [p, *(self.lists[i] - {t})]:
            self.lists[j] ^= {u}
            self.lists_of[u] ^= {j}

    def _restore(self, color: dict[int, int]) -> dict[int, int]:
        """Lemma 7.1(ii): color the removed leaves, the last one first. The parities of a longer list b'
        without t follow from those of M, of p, and of the shorter list b without t."""
        odd = [parities(color[u] for u in members if u in color) for members in self.lists]
        for t, p, i, j, size in reversed(self.removed):
            odd[i] = parities(color[u] for u in self.lists[i] if u != t)
            odd[j] ^= odd[i] ^ 1 << color[p]
            taken = {color[p], forbidden(odd[i], len(self.lists[i])), forbidden(odd[j], size)}
            color[t] = min(COLORS - taken)
            odd[i] ^= 1 << color[t]
            odd[j] ^= 1 << color[t]
        return color

    def _part(self, start: int) -> list[int]:
        """The nodes that are connected with `start` by edges and lists, ordered by their distance."""
        order, seen, used = [start], {start}, set()
        for t in order:                                         # the list grows during the loop
            for members in [self.near[t]] + [self.lists[i] for i in self.lists_of[t] - used]:
                order += members - seen
                seen |= members
            used |= self.lists_of[t]
        return order

    def _color_part(self, last: int, color: dict[int, int], wish: dict[int, int],
                    palette: Collection[int] = COLORS) -> None:
        """Lemma 7.1(i): color the part of `last`, a node of total at most 2, going toward it. When the turn
        comes to another node, one of its sets contains a node without a color. `wish` prescribes the colors
        of the roots, and `palette` contains the colors that are allowed for the last node."""
        order = self._part(last)
        missing = {i: len(self.lists[i]) for t in order for i in self.lists_of[t]}
        for t in reversed(order):
            taken = {color[u] for u in self.near[t] if u in color}
            for i in self.lists_of[t]:
                missing[i] -= 1
                if missing[i] == 0:
                    others = parities(color[u] for u in self.lists[i] if u != t)
                    taken.add(forbidden(others, len(self.lists[i])))
            color[t] = wish.get(t) or min((palette if t == last else COLORS) - taken)
