# A proof of Shermer's conjecture for orthogonal polygons with holes

I make a puzzle game called [No Dark Corners](https://nodarkcorners.app). You get a room and a few lanterns, and you have to light up every corner of it. The game is based on an old question in geometry, the art gallery problem: how many guards does a gallery need so that every spot is watched?

To make the rooms, I needed programs that find the smallest number of lanterns. At some point I thought I might as well use them to try some research on the problem itself. That led to a conjecture from the 1980s, and this repository contains a proof of it.

**In plain words.** Take a room in which all walls are horizontal or vertical. It may have pillars. Count all corners, those of the pillars included, add the number of pillars, divide by 4 and round down. That many lanterns, placed in corners, are always enough to light the whole room.

**Theorem.** Let P be a polygon with h holes and n corners altogether whose edges are all horizontal or vertical. Then some ⌊(n+h)/4⌋ corners of P see all of P.

This settles the conjecture that is usually attributed to T. Shermer. For every h there are polygons that need this many. The proof does not depend on any computation.

**Choosing the corners.** The proof also tells you which corners to take. Section 11 of the paper turns it into a method that takes O(n log n) time, which grows only a little faster than the number of corners. The program in [`algorithm/`](algorithm/README.md) follows this method: it takes the outlines of a room and of its pillars and prints at most ⌊(n+h)/4⌋ corners that together see everything. It does not try out sets of corners. A room with 128,000 corners takes a few seconds on a laptop. The program does not always pick the fewest corners a room needs, but it never picks more than the theorem allows.

> **Preprint, 26 December 2026.** The paper has not been peer reviewed, and no human expert has checked it yet. The theorem itself is verified in Lean, but not the running time of the algorithm. Claude (Anthropic) was used throughout the work; see the note at the end of the paper. If you find an error, please open an issue.

If you would rather play than read, there is a free room every day at [nodarkcorners.app](https://nodarkcorners.app).

| Folder | Content |
|---|---|
| [`paper/`](paper/main.pdf) | The paper (33 pages) with its LaTeX source |
| [`algorithm/`](algorithm/README.md) | The proof as a program: it finds the corners (Section 11 of the paper) |
| `paper/src/` | Programs that draw the figures and test the lemmas; the proof does not depend on them |
| [`lean/`](lean/README.md) | A complete formal proof of the theorem in Lean 4 with Mathlib |

## The formal proof

`lean/ArtGallery.lean` proves `orthogonal_art_gallery_with_holes` without `sorry` and with no axioms other than Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To judge whether it says the right thing, you only need to read [`lean/Challenge.lean`](lean/Challenge.lean), which has about 220 lines (the first 95 for this theorem). It gives the definitions and the statements, with nothing but Mathlib behind them. A second theorem in that file says that such corners can be found in polynomial time. The O(n log n) time bound in the paper has not been checked by Lean. `lean/Solution.lean` proves exactly these statements, and Lean's `lake comparator` checks that the two files agree. [`lean/formalization.yaml`](lean/formalization.yaml) describes the sources, how the proof was made and what has not been checked.

The formal proof follows a route that differs in places from the paper. Lean therefore verifies the theorem, not every sentence of the paper. Section 13 of the paper lists the differences.

```
cd lean
lake exe cache get
lake build
```

## The programs

The program that finds the corners needs only Python 3.10 or newer:

```
python3 algorithm/guards.py algorithm/example.json --check
```

Its [README](algorithm/README.md) explains the input, the files, and the tests.

The programs in `paper/src/` draw the figures and test the lemmas. They work with exact numbers. All but one need only Python 3; the last one needs a C++17 compiler. Run them from the main folder:

```
python3 paper/src/sharp.py                          # the examples showing that the bound is attained (Section 12)
python3 paper/src/sweep.py 0 300                    # the cutting into quadrilaterals (Section 2)
python3 paper/src/whole.py 5 200 wheels             # the whole proof, run on 200 polygons
python3 paper/src/prog/tree_regions.py 1 20000      # Section 8, on abstract regions
python3 paper/src/ring_new.py 5 20000               # Section 9, on abstract regions
python3 paper/src/figures.py                        # rewrites all figures in paper/figs/

c++ -std=c++17 -O2 -o steps paper/src/steps/many.cpp
./steps plant 1 1000000                             # Section 9, Steps 1 to 9, on regions made for them
```

The outputs of the long runs quoted in the paper are in `paper/src/runs/`:

| File | Command |
|---|---|
| `whole_wheels_5.out`, `whole_rooms_6.out` | `whole.py 5 10000 wheels`, `whole.py 6 10000 rooms` |
| `tree_regions_1-5.out` | `prog/tree_regions.py SEED 100000` for the seeds 1 to 5 |
| `ring_new_5.out` | `ring_new.py 5 1000000` |
| `steps_1-4.out` | `./steps plant SEED 8000000` for the seeds 1 to 4 |

The 1,464,032 runs of an older version of the proof, also mentioned in the paper, used a program that is not in this repository.

To build the paper: `tectonic paper/main.tex`, or `pdflatex`, `bibtex`, then `pdflatex` twice, inside `paper/`.

## License

The paper (text and figures in `paper/`) is under [CC BY 4.0](LICENSE-paper). The Lean files and the programs (`lean/`, `algorithm/`, `paper/src/`) are under the [Apache License 2.0](LICENSE).
