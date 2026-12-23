# Shermer's conjecture for orthogonal polygons with holes in Lean 4: a complete formal proof

**Theorem** (`ArtGallery.lean`, `orthogonal_art_gallery_with_holes`). Let P be a closed region of the plane bounded by h + 1 pairwise
disjoint simple polygons whose edges are horizontal or vertical, with n corners altogether. Then at most (n + h) / 4, rounded down, of
these corners see all of P. (Conjecture of T. Shermer for orthogonal polygons with holes, 1980s.)

* **Complete:** no `sorry` outside `Challenge.lean`, no `native_decide`, no axiom of its own. Axioms used: `propext`, `Classical.choice`, `Quot.sound` (Lean's three standard ones).
* **To read the statement** only `Challenge.lean` is needed (about 80 lines; definitions of polygon and region, and the theorem). The same definitions are in `Rooms/Statement.lean`, where the proof uses them.
* **Checked** on 23 December 2026: built from source; Lean's separate checker (`leanchecker`) replayed every module, exit code 0; a fresh
  reader compared the statement with the words, rebuilt all files, and derived the theorem from two sets of definitions of their own (`AUDIT.md`, folder `Audit/`).
  These checks were made with Claude (Anthropic); no human expert has read the formal proof yet.

| file or folder | content |
|---|---|
| `Challenge.lean` | the statement, with a deliberate `sorry` in place of the proof |
| `Solution.lean` | the same statement, proved from `ArtGallery.lean` |
| `comparator.json` | tells `lake comparator` to check that the two statements agree and which axioms are allowed |
| `formalization.yaml` | sources, earlier work, how the proof was made, limits, state of review |
| `Rooms/` | from polygons to complexes of quads: the cutting (sweep), regions, turning numbers, general position and the limit, guards |
| `RightAngle/` | the combinatorial half: `theorem3` = every connected complex of the class C in the plane has a coloring with at most h breaks |
| `ArtGallery.lean` | the two halves joined: the final theorem |
| `Audit/` | the reader's own definitions and tests: `OwnTheoremA` (only distances, discs, explicit points), `OwnTheoremB` (outer polygon minus the insides of the holes), `Tests` (an L, a rectangle with a hole, edges alone are no region, one corner is not enough for the rectangle with a hole) |

**Build.** Lean `v4.37.1`, Mathlib `v4.37.1`: `lake exe cache get`, then `lake build` (about 2 minutes after the download). To replay: `lake env leanchecker Solution` and
the other modules. To compare statement and proof: `lake comparator` (Linux, with `bubblewrap`). All files use Lean's module system.

**What it does not say.** Lean proves the theorem, but by a route that differs in places from the written proof (paper): the text of the paper
itself is not checked by Lean. If P is not connected, h means "number of boundary polygons minus one". Holes that touch each other or the outer wall are outside the theorem.
