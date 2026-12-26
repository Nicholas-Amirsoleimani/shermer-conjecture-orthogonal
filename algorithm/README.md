# The algorithm

This program takes a polygon with `n` corners and `h` holes whose edges are all horizontal or vertical, and returns at most `⌊(n+h)/4⌋` of its corners that see all of it. It follows the proof in the paper, with the changes listed below. There is no search: every "there is" in the proof has been replaced by a construction. (Only the best of the 24 permutations of the four colors is found by looking at all of them.)

It needs Python 3.10 or later (tested with 3.10 to 3.15) and nothing else. All decisions are made with whole numbers and fractions; only the picture uses floating point.

## Use

Run the commands in this folder.

```
$ python3 guards.py example.json --check --svg picture.svg
18 corners, 2 holes: 4 guards, the bound is floor((18 + 2)/4) = 5
  (1, 3)
  (2, 6)
  (7, 4)
  (5, 1)
checked: 4 guards <= (18 + 2)/4; 10 quads cover P, each has a guard; every point is seen
```

The input is a JSON file with the corners of the outer polygon and of each hole, in order, in either direction:

```
{"outer": [[0, 0], [8, 0], ...], "holes": [[[1, 3], [1, 6], [2, 6], [2, 3]], ...]}
```

Decimal numbers are read exactly, and a fraction can be written as `"1/3"`. Several edges may lie on one line. If the input is not an orthogonal polygon with holes, the program says why. `python3 guards.py example.json --out result.json` writes the guards and the quads, and `python3 check.py example.json result.json` checks them.

In Python:

```python
from guards import place_guards

result = place_guards([(0, 0), (9, 0), (9, 9), (0, 9)], [[(3, 3), (6, 3), (6, 6), (3, 6)]])
print(result.points)            # pairs of Fractions
```

## How it works

| Step | File | Paper |
|---|---|---|
| Check the input, number the lines; edges on one line are put in a fixed order | `polygon.py` | Sections 1.1 and 10 |
| Cut the polygon into `n/2 + h - 1` convex quads with a sweep from below | `cutting.py` | Section 2 |
| Find the regions and the corridors; take out one region after the other; permute the colors so that everything fits together again | `coloring.py` | Sections 3 to 5 |
| Color a region without a cycle: tracks, fair assignments, the case of a four-way | `regions.py` | Sections 6 and 8 |
| Color a region with a cycle, with at most one break | `rings.py` | Section 9 |
| Solve the conditions on a forest, leaf by leaf | `lists.py` | Section 7 |
| Take the corners with the rarest of the four colors | `guards.py` | Section 4 |

The numbers of sections, lemmas and steps here and in the comments are those of the paper. Section 11 of the paper describes the method and proves that it takes `O(n log n)` steps. It also says where the method differs from the proof in Sections 2 to 9:

- **Cores.** The proof takes a smallest set of tracks without a fair assignment. The program takes away tracks with at most two conditions as long as there are any. What is left, the core, is the largest set in which every track has at least three conditions. Section 11 shows that the proof works with the core as well.
- **Forests.** Lemma 7.1 is applied to one leaf after the other until two edges or lists cancel each other. Then all nodes can be colored one by one, those farthest from the cancellation at the beginning. The shorter of two lists is always merged into the longer one.
- **The order of the regions.** The regions are numbered so that each one is joined to an earlier one, and they are taken out in the opposite order. So the rest is always connected, and the regions have to be found only once. The price is that a quad of a region may lose an exit and become straight; `rings.py` has a separate function for the case that this happens on the cycle. On the way back, the colors of the region are permuted, not those of the rest.
- **The sweep.** The chain over an interval is stored as a binary tree with its highest edge at the root. Then every quad is cut off in a constant number of steps.

`picture.py` draws the result. `examples.py` and `abstract_regions.py` make examples for `test_all.py` and `timing.py`. The counter `CASES` in `lists.py` is there only for the tests: it counts how often each case of the proof occurs.

## Is the result right?

`check.py` shares no code with the rest. It checks that the quads are convex, that they cover the polygon and nothing else, and that each of them has a guard at one of its corners. For polygons with up to 60 corners (or with `--visibility`) it also ignores the quads and computes exactly whether every point is seen.

`python3 test_all.py` runs the tests: wrong input, the examples of the paper, random polygons, polygons with many edges on one line, polygons with several thousand corners, and random regions and complexes that need not come from a polygon and that reach every case of the proof. It also makes sure that wrong results are noticed. At the end it prints how often each case was reached. The colorings are checked there from the definitions.

## Running time

`python3 timing.py 128000` measures it. Processor time in seconds on a laptop (Apple M4 Pro, Python 3.15), for the largest polygon of each kind, best of three runs:

| Polygon | Corners | Holes | Input | Cutting | Coloring | Sum |
|---|---:|---:|---:|---:|---:|---:|
| Rectangular holes, general position | 128,168 | 32,041 | 1.65 | 0.22 | 0.89 | 2.77 |
| Rectangular holes, many edges on one line | 128,168 | 32,041 | 0.94 | 0.22 | 0.79 | 1.95 |
| Groups of four holes around a fifth one | 150,242 | 31,980 | 1.39 | 0.31 | 1.06 | 2.76 |
| Carved out of a grid | 87,652 | 14,023 | 0.61 | 0.15 | 0.55 | 1.30 |
| Comb | 128,004 | 0 | 1.53 | 0.65 | 0.35 | 2.53 |
| Staircase | 128,002 | 0 | 0.75 | 0.13 | 0.06 | 0.94 |

From 8,000 to 128,000 corners, the time per corner grows by a factor between 1.1 and 1.6, and by 2.4 for the comb. Making the examples takes much longer than solving them, about a quarter of an hour in all; without the number, `timing.py` stops at 16,000 corners.

In one place the program is simpler than Section 11: it keeps the intervals of the sweep in ordinary Python lists instead of a balanced search tree. Inserting into such a list moves up to `n` entries, so the cutting and the check of the input are not `O(n log n)` in theory. This shows most clearly in the comb.
