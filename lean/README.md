# Shermer's conjecture for orthogonal polygons with holes in Lean 4: a complete formal proof

**Theorem** (`ArtGallery.lean`, `orthogonal_art_gallery_with_holes`). Let P be a closed region of the plane bounded by h + 1 pairwise
disjoint simple polygons whose edges are horizontal or vertical, with n corners altogether. Then at most (n + h) / 4, rounded down, of
these corners see all of P. (Conjecture of T. Shermer for orthogonal polygons with holes, 1980s.)

**Theorem** (`Algorithm/Colr/Main.lean`). Such corners can be computed in polynomial time: there are one program for a random access machine and
two numbers c and d such that for every such P the program finds them in at most c · n^d steps. It gets the numbers of corners of the polygons (the corners are numbered along each
polygon, one polygon after the other) and may ask which of two corners lies further left or lower; no number above c · n^d may appear. (The paper proves O(n log n) for a faster algorithm; Lean does not check that bound.)

* **Complete:** no `sorry` outside `Challenge.lean`, no `native_decide`, no axiom of its own. Axioms used: `propext`, `Classical.choice`, `Quot.sound` (Lean's three standard ones).
* **To read the statement** only `Challenge.lean` is needed (about 220 lines; the first 95 are enough for the first theorem, the rest defines the machine). The same definitions are in `Rooms/Statement.lean` and `Algorithm/Machine.lean`, where the proofs use them.
* **Checked** on 23 December 2026: built from source; Lean's separate checker (`leanchecker`) replayed every module, exit code 0; a fresh
  reader compared the statement with the words, rebuilt all files, and derived the theorem from two sets of definitions of their own (`AUDIT.md`, folder `Audit/`).
  The folder `Algorithm/` was built and replayed in the same way on 26 December 2026, and a fresh reader compared its statement with the words
  (`AUDIT.md`, section 7); the two sets of own definitions are for the first theorem only.
  These checks were made with Claude (Anthropic); no human expert has read the formal proof yet.

| file or folder | content |
|---|---|
| `Challenge.lean` | the two statements, with a deliberate `sorry` in place of each proof |
| `Solution.lean` | the same statements, proved from `ArtGallery.lean` and `Algorithm/Colr/Main.lean` |
| `comparator.json` | tells `lake comparator` to check that statements and proofs agree and which axioms are allowed |
| `formalization.yaml` | sources, earlier work, how the proof was made, limits, state of review |
| `Rooms/` | from polygons to complexes of quads: the cutting (sweep), regions, turning numbers, general position and the limit, guards |
| `RightAngle/` | the combinatorial half: `theorem3` = every connected complex of the class C in the plane has a coloring with at most h breaks |
| `ArtGallery.lean` | the two halves joined: the first theorem |
| `Algorithm/Machine.lean` | the machine, its input and output, and the statement about polynomial time |
| `Algorithm/Code.lean`, `Compile.lean`, `Reduce.lean`, `PolyLemmas*.lean` | a small typed language with counted steps, its translation into programs of the machine, and lemmas that keep functions polynomial |
| `Algorithm/Geo/` | from the corners to the quads and back: the cutting as a computation, and its correctness from `Rooms/` |
| `Algorithm/Colr/` | the coloring as a computation, and its correctness from `RightAngle/` |
| `Algorithm/Colr/Main.lean` | the parts joined: the second theorem |
| `Audit/` | the reader's own definitions and tests: `OwnTheoremA` (only distances, discs, explicit points), `OwnTheoremB` (outer polygon minus the insides of the holes), `Tests` (an L, a rectangle with a hole, edges alone are no region, one corner is not enough for the rectangle with a hole) |

**Build.** Lean `v4.37.1`, Mathlib `v4.37.1`: `lake exe cache get`, then `lake build` (about 4 minutes after the download). To replay: `lake env leanchecker Solution` and
the other modules. To compare statement and proof: `lake comparator` (Linux, with `bubblewrap`). All files use Lean's module system.

**What it does not say.** Lean proves the theorem, but by a route that differs in places from the written proof (paper): the text of the paper
itself is not checked by Lean. If P is not connected, h means "number of boundary polygons minus one". Holes that touch each other or the outer wall are outside the theorem.
The second theorem says that a program exists; the proof builds it, but it is not meant to be run, and c and d are not worked out. A program to run is in the folder `algorithm/` of this repository.
