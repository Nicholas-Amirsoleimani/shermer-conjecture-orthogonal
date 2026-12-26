"""Tests. Run them with

    python3 test_all.py                 (about a minute)
    SCALE=20 python3 test_all.py        (20 times as many random examples)

At the end there is a table that tells how often each case of the proof was reached."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

import check
import examples
from abstract_regions import random_complex, region_with_cycle, region_with_four_way, renumbered
from coloring import color_complex, color_region
from cutting import cut
from guards import as_json, place_guards
from lists import CASES, System
from picture import draw
from polygon import PolygonError, load_polygon, make_polygon

HERE = os.path.dirname(os.path.abspath(__file__))
SCALE = float(os.environ.get("SCALE", 1))
SQUARE = [(0, 0), (9, 0), (9, 9), (0, 9)]

# Every case of the proof that the program tells apart.
ALL_CASES = {
    "Section 5: rings of straight quads", "Section 5: rows from K to K", "Section 5: B is good by (alpha)",
    "Section 5: B is good by (beta)", "Section 5: regions with a cycle", "Section 5: regions without a cycle",
    "Lemma 7.1(iii): M is empty", "Lemma 7.2: two nodes", "Lemma 7.2: solution",
    "Lemma 7.2: four nodes, no solution", "Lemma 7.3: cancellation", "Lemma 7.3: one node left",
    "Section 8: fair assignment", "Section 8: Case 1", "Case 2: (A), a and b are allowed for a track",
    "Case 2: (A), Lemma 7.3", "Case 2: (A), v is even", "Case 2: (B)(i)", "Case 2: (B)(ii)",
    "Case 2: (B)(ii), with an exchange", "Section 9: a quad of the ring has become straight",
    "Section 9: no turn", "Section 9: no obstruction at a cut", "Section 9: Step 4, no block B_i",
    "Section 9: Step 6, more than four tracks", "Section 9: Step 9, closed at Q_1",
    "Section 9: Step 9, closed at another Q_j"}


def tearDownModule() -> None:
    print("\nHow often each case of the proof was reached:", file=sys.stderr)
    for case in sorted(ALL_CASES | set(CASES)):
        print(f"{CASES[case]:>9}  {case}", file=sys.stderr)


def seeds(number: int) -> range:
    return range(round(number * SCALE))


def random_polygon(rng: Random) -> examples.Rings:
    kind = rng.choice(("pillars", "pinwheels", "carved", "carved", "carved", "simple"))
    if kind == "pillars":
        rings = examples.pillars(rng.randint(1, 4), rng, rng.choice((4, 6, 40)))
    elif kind == "pinwheels":
        rings = examples.pinwheels(rng.randint(1, 3), rng.randint(1, 3), rng)
    elif kind == "carved":
        rings = examples.carved(rng.randint(3, 20), rng.randint(3, 20), rng.randint(1, 100), rng)
    else:
        rings = rng.choice((examples.comb, examples.spiral, examples.staircase))(rng.randint(1, 9))
    return examples.moved_apart(rings, rng) if rng.random() < .4 else rings


def breaks_of(quads, link, blocks, color) -> int:
    """Check a coloring from the definitions: the sides have two different colors, every quad has all four
    colors, the colors fit at the links, and every block is good. Returns the number of breaks."""
    breaks = 0
    for q in quads:
        pairs = [color[4 * q + i] for i in range(4)]
        assert all(x != y for x, y in pairs), "a side has only one color"
        assert {x for pair in pairs for x in pair} == {0, 1, 2, 3}, "a color is missing in a quad"
        breaks += sum(pairs[i][0] != pairs[i - 1][1] for i in range(4))
    for s, t in link.items():
        assert color[s] == color[t][::-1], "the colors don't fit at a link"
    for block in blocks:
        signs = {axis: [] for axis in (1, 2, 3)}
        for s in block:
            x, y = color[s]
            signs[x ^ y].append((0 in (x, y)) == (s % 2 == 0))
        alpha = any(len(ends) % 2 for ends in signs.values())
        beta = any(len(ends) == 2 and ends[0] != ends[1] for ends in signs.values())
        assert alpha or beta, "a block is not good"
    return breaks


class Input(unittest.TestCase):
    def assert_error(self, message: str, outer, *holes) -> None:
        with self.assertRaisesRegex(PolygonError, message):
            make_polygon(outer, holes)

    def test_errors(self) -> None:
        def box(x1, y1, x2, y2):
            return [(x1, y1), (x2, y1), (x2, y2), (x1, y2)]

        self.assert_error("neither horizontal nor vertical", [(0, 0), (4, 0), (5, 4), (0, 4)])
        self.assert_error("lie on one line", [(0, 0), (2, 0), (4, 0), (4, 4), (0, 4)])
        self.assert_error("lie on one line", [(0, 0), (4, 0), (2, 0), (2, 4), (0, 4)])
        self.assert_error("fewer than four", [(0, 0), (4, 0), (4, 4)])
        self.assert_error("fewer than four", SQUARE, [])
        self.assert_error("twice in a row", SQUARE + SQUARE[:1])
        self.assert_error("hole 2 is not a list of pairs", SQUARE, box(1, 1, 2, 2), [(1, 2), (3, 4, 5)])
        self.assert_error("not a list of pairs", [(0, 0), ("a", 0), (4, 4), (0, 4)])
        self.assert_error("not a list of pairs", 7)
        common = "have a common point"
        self.assert_error(common, [(0, 0), (4, 0), (4, 4), (2, 4), (2, -2), (0, -2)])
        self.assert_error(common, SQUARE, box(5, 5, 12, 7))
        self.assert_error(common, SQUARE, box(1, 1, 5, 5), box(3, 3, 7, 7))
        self.assert_error(common, SQUARE, box(1, 1, 3, 3), box(3, 3, 5, 5))         # a corner
        self.assert_error(common, SQUARE, box(1, 1, 3, 3), box(3, 2, 5, 5))         # a part of an edge
        self.assert_error(common, SQUARE, box(0, 1, 3, 3))
        self.assert_error(common, SQUARE, SQUARE)
        self.assert_error(common, [(0, 0), (6, 0), (6, 6), (3, 6), (3, 3), (4, 3), (4, 2), (2, 2), (2, 3),
                                   (3, 3), (3, 6), (0, 6)])                         # a slit
        self.assert_error("hole 1 is not inside the outer polygon", SQUARE, box(10, 1, 12, 3))
        self.assert_error("hole 1 is not inside the outer polygon", SQUARE, box(-5, -5, 20, 20))
        self.assert_error("hole 2 is inside hole 1", SQUARE, box(1, 1, 8, 8), box(3, 3, 5, 5))
        self.assert_error("hole 1 is inside hole 2", SQUARE, box(3, 3, 5, 5), box(1, 1, 8, 8))

    def test_random_overlaps(self) -> None:
        """Rectangles anywhere: accepted if and only if they are apart from each other and inside."""
        outcomes = Counter()
        for seed in seeds(1500):
            rng = Random(seed)
            pairs = [sorted(rng.sample(range(-1, 11), 2)) for _ in range(4)]
            boxes = [pairs[0] + pairs[1], pairs[2] + pairs[3]]
            inside = all(0 < x1 and x2 < 9 and 0 < y1 and y2 < 9 for x1, x2, y1, y2 in boxes)
            (a1, a2, b1, b2), (c1, c2, d1, d2) = boxes
            apart = a2 < c1 or c2 < a1 or b2 < d1 or d2 < b1
            holes = [[(x1, y1), (x1, y2), (x2, y2), (x2, y1)][::rng.choice((1, -1))]
                     for x1, x2, y1, y2 in boxes]
            try:
                make_polygon(SQUARE, holes)
                accepted = True
            except PolygonError:
                accepted = False
            self.assertEqual(accepted, inside and apart, holes)
            outcomes[accepted] += 1
        self.assertTrue(outcomes[True] and outcomes[False])

    def test_direction_and_numbers(self) -> None:
        outer, holes = examples.FIGURE_1
        expected = sorted(place_guards(outer, holes).points)
        self.assertEqual(sorted(place_guards(outer[::-1], [hole[::-1] for hole in holes]).points), expected)
        for scale in (Fraction(1, 7), Fraction(10 ** 30), Fraction(-3, 2)):
            rings = [[(x * scale, y * scale) for x, y in ring] for ring in [outer, *holes]]
            result = place_guards(rings[0], rings[1:])
            check.check({"outer": rings[0], "holes": rings[1:]}, as_json(result), True)

    def test_files(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            polygon, result, picture = (os.path.join(folder, name) for name in ("p.json", "r.json", "p.svg"))
            with open(polygon, "w", encoding="utf-8") as file:
                file.write('{"outer": [[0, 0], ["10/3", 0], ["10/3", 3], [0, 3]], '
                           '"holes": [[[0.1, 0.1], [0.3, 0.1], [0.3, 2e0], [0.1, 2]]]}')
            self.assertEqual(load_polygon(polygon).points[1], (Fraction(10, 3), 0))
            self.assertIn((Fraction(3, 10), 2), load_polygon(polygon).points)
            run = [sys.executable, os.path.join(HERE, "guards.py"), polygon,
                   "--out", result, "--svg", picture, "--check"]
            done = subprocess.run(run, capture_output=True, text=True)
            self.assertEqual((done.returncode, done.stderr), (0, ""))
            self.assertIn("8 corners, 1 holes: 2 guards", done.stdout)
            self.assertIn("every point is seen", done.stdout)
            with open(picture, encoding="utf-8") as file:
                self.assertTrue(file.read().startswith("<svg"))
            run = [sys.executable, os.path.join(HERE, "check.py"), polygon, result]
            self.assertEqual(subprocess.run(run, capture_output=True).returncode, 0)
            with open(result, encoding="utf-8") as file:
                data = json.load(file)
            data["guards"].pop()
            with open(result, "w", encoding="utf-8") as file:
                json.dump(data, file)
            self.assertEqual(subprocess.run(run, capture_output=True).returncode, 1)
            for text, message in (("{", "not a JSON file"), ("[]", "must contain"),
                                  ('{"holes": []}', "must contain"),
                                  ('{"outer": [], "hole": []}', 'unknown name "hole"')):
                with open(polygon, "w", encoding="utf-8") as file:
                    file.write(text)
                with self.assertRaisesRegex(PolygonError, message):
                    load_polygon(polygon)


class Polygons(unittest.TestCase):
    def verify(self, rings: examples.Rings, visibility: bool | None = None):
        """All statements about one polygon: the coloring has at most h breaks and the lists L(v) have at most
        n + h colors together; the separate check accepts the guards."""
        result = place_guards(*rings)
        n, h = len(result.polygon.points), len(rings[1])
        breaks = breaks_of(range(len(result.quads)), result.link, [], result.color)
        self.assertEqual(breaks, len(result.breaks))
        self.assertLessEqual(breaks, h)
        self.assertLessEqual(sum(map(len, result.colors_at)), n + h)
        self.assertEqual(len(result.quads), n // 2 + h - 1)
        report = check.check({"outer": rings[0], "holes": rings[1]}, as_json(result), visibility)
        self.assertTrue(visibility is None or "every point is seen" in report)
        return result

    def test_figure_1(self) -> None:
        result = self.verify(examples.FIGURE_1, True)
        self.assertEqual((len(result.polygon.points), result.polygon.bound), (18, 5))
        self.assertTrue(draw(result).startswith("<svg"))

    def test_figure_3(self) -> None:
        """In (b) and (c) one of the regions has a cycle."""
        for rings in (examples.FIGURE_3B, examples.FIGURE_3C):
            earlier = CASES.copy()
            self.verify(rings, True)
            self.assertEqual((CASES - earlier)["Section 5: regions with a cycle"], 1)

    def test_sharp_examples(self) -> None:
        """Section 12: n + h = 16k or 16k + 9, and all floor((n + h)/4) guards are needed."""
        for k, square in ((1, False), (0, True), (1, True), (2, False), (2, True), (6, True)):
            result = self.verify(examples.hoffmann(k, square), True)
            self.assertEqual(len(result.guards), result.polygon.bound)

    def test_one_guard_is_not_enough(self) -> None:
        outer, holes = examples.hoffmann(0, True)
        for v in outer + holes[0]:
            self.assertIsNotNone(check.unseen_point([outer, holes[0]], [v]))

    def test_simple_polygons(self) -> None:
        self.verify((SQUARE, []), True)
        for make in (examples.comb, examples.spiral, examples.staircase):
            for k in range(1, 12):
                self.verify(make(k))

    def test_random_polygons(self) -> None:
        for seed in seeds(200):
            with self.subTest(seed=seed):
                self.verify(random_polygon(Random(seed)))

    def test_edges_on_one_line(self) -> None:
        """The cut is the same as after the edges have been moved apart in the order of their numbers."""
        many = 0
        for seed in seeds(150):
            rng = Random(seed)
            width, height, tries = rng.randint(3, 15), rng.randint(3, 15), rng.randint(1, 60)
            polygon = make_polygon(*examples.carved(width, height, tries, rng))
            many = max(many, len(polygon.x) // 2 - len({x for x, _ in polygon.points}))
            rings, start = [], 0
            for v, w in enumerate(polygon.next):
                if w <= v:
                    rings.append([(polygon.x[u], polygon.y[u]) for u in range(start, v + 1)])
                    start = v + 1
            apart = make_polygon(rings[0], rings[1:])
            self.assertEqual(len({x for x, _ in apart.points}), len(apart.points) // 2)
            self.assertEqual(cut(apart), cut(polygon))
        self.assertGreater(many, 10)

    def test_large_polygons(self) -> None:
        """Several thousand corners: a region with thousands of quads, a long corridor, many holes, a long
        ring."""
        self.verify(examples.comb(1500))
        self.verify(examples.staircase(1500))
        self.verify(examples.spiral(150))
        self.verify(examples.pillars(30, Random(1), 10 ** 6))
        self.verify(examples.pillars(30, Random(2), 5))
        self.verify(examples.pinwheels(12, 12, Random(3)))
        self.verify(examples.carved(70, 70, 3000, Random(4)))
        self.verify(toothed_ring(1000))


def toothed_ring(k: int) -> examples.Rings:
    """A rectangle with a rectangular hole and with k teeth at the top."""
    top = [p for i in range(k, 0, -1) for p in ((4 * i, 4), (4 * i, 5), (4 * i - 1, 5), (4 * i - 1, 4))]
    return [(0, 0), (4 * k + 1, 0), (4 * k + 1, 4), *top, (0, 4)], [[(1, 1), (4 * k, 1), (4 * k, 3), (1, 3)]]


class Regions(unittest.TestCase):
    """Propositions 5.3 and 5.4 for abstract regions."""
    # Seeds for the rare cases, found by trying many seeds.
    FOUR_WAY = (443, 1503, 4918, 4969, 6956, 8043, 9866, 10955, 11650, 15096, 20904, 21557)
    CYCLE = (167, 470, 1595, 11231, 18922, 19406, 22493, 23409)

    def test_regions_without_a_cycle(self) -> None:
        for seed in [*self.FOUR_WAY, *seeds(3000)]:
            with self.subTest(seed=seed):
                region = region_with_four_way(Random(seed))
                for region in region, renumbered(region, Random(seed)):
                    self.assertEqual(breaks_of(*region, color_region(*region)), 0)

    def test_regions_with_a_cycle(self) -> None:
        for seed in [*self.CYCLE, *seeds(1500)]:
            with self.subTest(seed=seed):
                region = region_with_cycle(Random(seed))
                for region in region, renumbered(region, Random(seed)):
                    self.assertLessEqual(breaks_of(*region, color_region(*region)), 1)

    def test_figure_7(self) -> None:
        """The region of Figure 7: there is an obstruction at all four T-quads of the ring."""
        links = [(1, 4), (3, 46), (5, 8), (11, 12), (15, 16), (18, 23), (20, 27), (21, 48), (26, 31),
                 (30, 35), (32, 55), (33, 36), (38, 43), (40, 47)]
        blocks = [[49, 19], [51, 13], [44, 7], [10, 0], [52, 28], [41, 54], [37, 25]]
        region = range(14), dict(links) | {t: s for s, t in links}, blocks
        earlier = CASES.copy()
        self.assertEqual(breaks_of(*region, color_region(*region)), 1)
        self.assertEqual((CASES - earlier)["Lemma 7.2: four nodes, no solution"], 3)

    def test_complexes(self) -> None:
        """Theorem 4.1 for abstract complexes with many corridors: at most one break for every independent
        cycle."""
        for seed in seeds(3000):
            with self.subTest(seed=seed):
                size, link = random_complex(Random(seed))
                breaks = breaks_of(range(size), link, [], color_complex(size, link))
                self.assertLessEqual(breaks, len(link) // 2 - size + 1)

    def test_signs_in_beta(self) -> None:
        """A complex in the plane with h = 6 that gets a break too many if (beta) in Lemma 5.2 is used for two
        equal signed pairs."""
        links = [(0, 69), (1, 34), (2, 9), (5, 12), (7, 10), (8, 79), (13, 80), (14, 31), (15, 44),
                 (16, 61), (17, 46), (19, 64), (20, 49), (21, 32), (23, 40), (24, 53), (26, 29), (37, 42),
                 (39, 70), (47, 58), (48, 67), (50, 77), (52, 65), (55, 82), (56, 63), (71, 72)]
        link = dict(links) | {t: s for s, t in links}
        self.assertLessEqual(breaks_of(range(21), link, [], color_complex(21, link)), 6)

    def test_crowded_block(self) -> None:
        """A region that gets a block that is not good if Case 2, (B)(i), is treated like (B)(ii)."""
        links = [(3, 8), (4, 21), (10, 13), (11, 24), (15, 20), (16, 25)]
        blocks = [[23, 0], [7, 1], [2, 5], [19, 17, 26, 12]]
        region = range(7), dict(links) | {t: s for s, t in links}, blocks
        self.assertEqual(breaks_of(*region, color_region(*region)), 0)

    def test_every_case_is_reached(self) -> None:
        earlier = CASES.copy()
        for seed in self.FOUR_WAY:
            color_region(*region_with_four_way(Random(seed)))
        for seed in self.CYCLE:
            color_region(*region_with_cycle(Random(seed)))
        for rings in (examples.hoffmann(0, True), examples.FIGURE_3B, examples.pinwheels(3, 3, Random(1))):
            place_guards(*rings)
        self.assertEqual(set(CASES - earlier), ALL_CASES)


class Lists(unittest.TestCase):
    """Lemmas 7.2 and 7.3 for random forests with lists."""

    def test_random_systems(self) -> None:
        outcomes = Counter()
        for seed in seeds(6000):
            rng = Random(seed)
            rooted = rng.random() < .5
            system = random_system(rng, rng.choice((2, 3, 4, 4, 4, 5, 5, 6, 6, 7, 8, 12, 20, 40)), rooted)
            if system is None:
                continue
            nodes, roots, edges, lists = system
            with self.subTest(seed=seed):
                solver = System(nodes, edges, lists)
                color = solver.solve_evenly(roots, 1, 2) if rooted else solver.solve()
                if color is None:                           # then these are the six pairs of four nodes
                    pairs = sorted(tuple(sorted(pair)) for pair in edges + lists)
                    self.assertEqual(pairs, list(combinations(nodes, 2)))
                else:
                    self.assertEqual(set(color), set(nodes))
                    self.assertTrue(all(satisfied(members, color) for members in edges + lists))
                    self.assertTrue({color[r] for r in roots} <= {1, 2})
                    self.assertEqual(sum(color[r] == 1 for r in roots) % 2, 0)
                outcomes[rooted, color is None] += 1
        self.assertTrue(all(outcomes[key] for key in ((False, False), (False, True), (True, False))))


def satisfied(members, color) -> bool:
    count = Counter(color[t] for t in members)
    return any((count[c] - len(members)) % 2 for c in (1, 2, 3))


def random_system(rng: Random, size: int, rooted: bool):
    """A forest and lists as in Lemma 7.3 (if `rooted`) or in Lemma 7.2, or None if the attempts fail."""
    nodes = range(size)
    for _ in range(100):
        roots = list(range(rng.randint(1, size - 1))) if rooted else []
        free = [1 if t in roots else 3 for t in nodes]      # what is missing to the total
        edges: list[tuple[int, ...]] = []
        for t in range(len(roots) or 1, size):
            before = [u for u in range(t) if free[u]]
            if not before:
                break
            edges.append((rng.choice(before), t))
            for u in edges[-1]:
                free[u] -= 1
        else:
            lists: list[tuple[int, ...]] = []
            while any(free):
                largest = max(free)                         # these nodes have to come at once
                order = sorted((t for t in nodes if free[t]), key=lambda t: (free[t] < largest, rng.random()))
                sizes = (2, 2, 2, 3, 3, 4, 5) if rooted else (2, 2, 2, 4, 4, 6)
                lists.append(tuple(order[:rng.choice(sizes)]))
                for t in lists[-1]:
                    free[t] -= 1
            if all(len(b) > 1 and (rooted or len(b) % 2 == 0) for b in lists):
                return nodes, roots, edges, lists
    return None


class Controls(unittest.TestCase):
    """Wrong results have to be found."""

    def setUp(self) -> None:
        outer, holes = examples.hoffmann(1, True)
        self.polygon = {"outer": outer, "holes": holes}
        self.result = as_json(place_guards(outer, holes))
        check.check(self.polygon, self.result, True)

    def assert_wrong(self, message: str, **changes) -> None:
        with self.assertRaisesRegex(check.Wrong, message):
            check.check(self.polygon, self.result | changes)

    def test_guards(self) -> None:
        guards = self.result["guards"]
        for g in guards:                                    # all guards are needed
            rest = [p for p in guards if p != g]
            self.assert_wrong("a quad has no guard", guards=rest)
            rings = [self.polygon["outer"], *self.polygon["holes"]]
            self.assertIsNotNone(check.unseen_point(rings, [tuple(p) for p in rest]))
        self.assert_wrong("guards are more than", guards=guards + guards[:1])
        self.assert_wrong("not a corner", guards=guards[1:] + [[1, 1]])

    def test_quads(self) -> None:
        quads = self.result["quads"]
        a, b, c, d = quads[0]
        self.assert_wrong("don't fit together", quads=quads[1:])
        self.assert_wrong("don't fit together", quads=quads + quads[:1])
        self.assert_wrong("don't fit together", quads=[[d, c, b, a]] + quads[1:])
        self.assert_wrong("not convex", quads=quads + [[a, b, c, d], [d, c, b, a]])
        self.assert_wrong("four corners", quads=quads + [[a, b, c], [c, b, a]])

    def test_colorings(self) -> None:
        region = region_with_cycle(Random(19406))
        color = color_region(*region)
        self.assertEqual(breaks_of(*region, color), 1)
        s = next(iter(region[1]))
        for wrong in (color | {s: color[s][::-1]}, color | {s: (color[s][0],) * 2}):
            with self.assertRaises(AssertionError):
                breaks_of(*region, wrong)
        exit_, = region[2][0][:1]
        with self.assertRaisesRegex(AssertionError, "not good"):
            breaks_of(region[0], region[1], region[2] + [[exit_, exit_]], color)


if __name__ == "__main__":
    unittest.main()
