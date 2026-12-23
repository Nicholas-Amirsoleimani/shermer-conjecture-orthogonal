# Audit of the statement of `orthogonal_art_gallery_with_holes` (23 December 2026)

## Verdict: FAITHFUL WITH REMARKS

The Lean theorem says what the words say. It is a little more general than the words (the region need not be connected).
The remarks at the end are about wording; none weakens the theorem. No axiom, trick or changed meaning was found.

What was audited: `lean/whole` as it stood on 23 December 2026, 03:50 to 04:13. SHA-256 of `Rooms/Statement.lean` began
`ec98a333fefd997b`, of `ArtGallery.lean` `27870ec1c98abafd`. The files were moved to Lean's module system afterwards; section 6 says
what changed and what was checked again.
Not audited: whether the proof idea is good, the names in the comments (Shermer), and Mathlib itself.

## 1. The definitions, one by one

| Lean | In ordinary words | Against the usual meaning |
|---|---|---|
| `Pt := ℝ × ℝ` | the plane, a point is (x, y) | equal. The topology is Mathlib's product topology; `OwnTheoremA.lean` proves that inner point, closure, boundary point and "bounded" are the ones of Euclidean discs |
| `Polygon.N`, `pos` | number of corners, not 0 | without "not 0", `ZMod 0` would be the whole numbers (an endless chain); that is shut out |
| `corner : ZMod N → Pt` | corners numbered around a circle, so N-1 is followed by 0 | equal |
| `ne_next` | an edge has two different ends | equal |
| `turn` | of two edges in a row one is level, the other upright | equal to "all edges level or upright and every corner a real corner". Corners of 180 degrees are not allowed (remark 1) |
| `simple` | edges that are not neighbors have no common point | together with `turn` (neighbors meet only in their corner) and `ne_next`: exactly "simple closed polygon" |
| small N | N = 1, 2, 3 and all odd N are impossible | proved: `Own.rooms_even`: N is even and at least 4 |
| `edge`, `carrier` | the closed segment between two corners; the closed curve | equal |
| `IsRegion.disjoint` | two different polygons have no common point | equal to "pairwise disjoint" |
| `IsRegion.compact` | P is closed and bounded | equal to "bounded" (closed follows from the next line) |
| `IsRegion.regular` | P is the closure of its interior | equal |
| `IsRegion.boundary` | the boundary of P is the union of the h + 1 polygons | equal. No ordering, no "outer" polygon is named; none is needed |
| connected | not asked for | more general (remark 2) |
| `segment ℝ g x ⊆ P` | the closed segment from g to x lies in P | equal; touching walls and corners is allowed, as in the words |
| `∃ i j, g = (C i).corner j` | every guard is a corner of one of the polygons, holes included | equal |
| `G.card ≤ ((∑ i, (C i).N) + h) / 4` | number of guards at most floor((n + h) / 4) | equal. `/` is division of natural numbers, rounded down; the fully written-out print shows h is added once, outside the sum |
| `∀ x ∈ P, ∃ g ∈ G, ...` | the guards together see every point, boundary included | equal |

Nothing like "general position" is asked for: corners of different polygons on one line, or edges on one line, are allowed.

## 2. Tricks and accidents

- `Audit.lean` / `Audit.out`: the statement printed with `pp.all`. It rests on 81 constants: the 10 of `Rooms/Statement.lean`
  (`Pt, Polygon, Polygon.mk, N, corner, edge, carrier, IsRegion, IsRegion.mk, MainStatement`) and otherwise only Lean's and Mathlib's own
  (`segment` = `Mathlib.Analysis.Convex.Segment`, `frontier`, `closure`, `interior`, `IsCompact`, `ZMod`, `Finset`, ...).
- Axioms, printed from my own files: `propext, Classical.choice, Quot.sound`. The package declares no axiom at all (`Audit2.out`).
  The 19 helper constants listed there as unsafe are made by Lean's compiler for running programs; no proof uses them.
- Text search over all sources: no `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `notation`, `macro`,
  `syntax`, `elab`, `run_cmd`, no `local`/`scoped`, no `open ... in` other than `open Classical in`. Options set: only linter
  switches and search limits. No odd or look-alike letters.
- Instances added by the package: 21, all about its own types; none touches ℝ, ℝ × ℝ, sets, `Finset`, `ZMod` or topology.
- Shadowed names: of the names in the statement only `Rooms.Pt` and `Rooms.Polygon` exist in the package, and those are meant.
- Imports: only Mathlib and the package's own files. Mathlib and its helpers are at the pinned commits, no file changed
  (`git status` empty; compiled Mathlib files were taken as they are).
- Own rebuild: all 66 source files compiled again from the sources with plain `lean`, without using the package's compiled files
  (`rebuild.py`, `rebuild.out`: 66 of 66 without error).
- Lean's separate checker on my rebuild and my own files (`check.sh`, `check.out`): 71 modules accepted, exit code 0, about three minutes
  (Mathlib's compiled files are trusted).

## 3. The theorem in my own words, derived from the package's theorem

No extra hypothesis was needed in either version.

**Version A** (`OwnTheoremA.lean`, `OwnA.statement_true`): only distances, discs and explicit points
`((1 - t) g + t x)`; no Mathlib topology, segments or cyclic numbers in the definitions. P bounded, connected, closure of its inner
points, boundary = one `outer` polygon and h `hole`s, pairwise disjoint; corners are functions on `Fin n`, all different; edges level
or upright; neighbors meet only in their corner, others not at all; 180 degree corners ALLOWED; the bound is the floor of the real
number (n + h) / 4. Connectedness is assumed but never used.

**Version B** (`OwnTheoremB.lean`, `OwnB.statement_true`): the gallery is built: an outer polygon with its inside, without the
insides of the holes; "inside" = the ray to the right crosses an odd number of upright edges; each hole inside the outer polygon,
holes disjoint and not inside one another. Nothing is assumed about closure, interior or boundary.
`region_isRegion` PROVES that every such gallery satisfies `IsRegion`. This is the direction that matters most: the hypotheses leave
out no orthogonal polygon with holes. ("Odd number of crossings" is the usual computer definition of inside. That it equals "in a
bounded part of the complement" is Jordan's theorem for polygons, which I use on paper only.)

**Same class of polygons** (`OwnPolygon.lean`, `SameClass.lean`): every textbook polygon, after taking out its 180 degree corners, is a
`Polygon` of the package with the same curve and at most as many corners (`toRooms`); every `Polygon` of the package is a textbook
polygon with the same corners (`rooms_to_own`).

## 4. Tests (all proved in Lean, standard axioms only)

| Test | Result |
|---|---|
| L-shaped hexagon, n = 6, h = 0, satisfies `IsRegion` | proved, `Tests.L_isRegion` |
| rectangle 5 x 4 with the hole 1..2 x 1..3, n = 8, h = 1 | proved, `Tests.ring_isRegion` (own proof; I had read `Rooms/Check.lean` before) |
| the edges alone, without the inside | never satisfy `IsRegion`, for any polygons: `Tests.edges_alone` |
| rectangle with the hole: no single corner sees everything | proved, `Tests.no_single_corner`; so the theorem's 2 guards are needed there (`Tests.ring_two_guards`) |
| no polygon with 1, 2, 3 or an odd number of corners | proved, `Own.rooms_even` |
| my own "inside" is right for rectangles, and version B's gallery for the 5 x 4 example is the expected set | proved, `SameClass.rect_inside`, `SameClass.ringGallery_region` |

## 5. Findings and remarks (none is an error)

1. **Corners of 180 degrees.** The package's `Polygon` does not allow them. Nothing is lost: version A and B allow them and follow,
   because taking them out only lowers n. A reader who counts flat corners still gets a true theorem.
2. **Connectedness is not a hypothesis.** So `h` is "number of boundary polygons minus one". It is the number of holes when P is
   connected. For a region of several pieces it is holes + pieces - 1; the statement is then a further true claim. The comment in
   `Statement.lean` says this; a paper should say it too.
3. **Holes that touch each other or the outer wall, even in one point, are outside the theorem**, in the words as in Lean.
4. The guard set may be smaller than the bound; that is what "at most" says.
5. The package was still being worked on: `RightAngle/CheckRing.lean` (a test, imported by nothing) appeared at 04:06, after my
   rebuild. It is not part of the theorem. I looked at it only for the words of section 2 and found nothing.

## 6. After the audit: Lean's module system (23 December 2026, later the same day)

The audited files did not use Lean's module system. All 72 were moved to it, and the statement was put into a file of its own.

What changed in the 72 files: the line `module` on top, `public import` in place of `import`, and `@[expose] public section` after the
first comment. In `RightAngle/Signed.lean` and `RightAngle/Complex.lean` three references in comments were corrected. Nothing else. New files:
`Challenge.lean` (the definitions of `Rooms/Statement.lean` and the theorem, without proof), `Solution.lean` (the same theorem, proved from
`ArtGallery.lean`), `comparator.json`, `formalization.yaml`. SHA-256 of `Rooms/Statement.lean` now begins `0169d8a1d3aa1741`, of
`ArtGallery.lean` `8a77890e27968bad`, of `Challenge.lean` `b489a49ded51c9b3`.

Checked again after the change:

- A program compared the old and the new files as text: 0 differences besides those named above.
- Old and new sources were built side by side, and all 2,720 declarations of the package were compared inside Lean (names, types, bodies of
  definitions, leaving out the helper proofs that Lean numbers by itself). The same names occur. All types and definitions written in the
  files agree. Lean itself adds four small case functions in the new build, and four of its case splitters look different.
- A build from the sources without error, and `leanchecker` on all 73 modules that contain proofs: exit code 0.
- Axioms of `shermer_conjecture_orthogonal`: `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts `Solution.lean` against `Challenge.lean`.

These checks were made by Claude (Anthropic) as well.

## Files

`Audit.lean`, `Audit2.lean` (with `.out`), `OwnPolygon.lean`, `OwnTheoremA.lean`, `OwnTheoremB.lean`, `SameClass.lean`, `Tests.lean`;
compile one with `bash run.sh NAME` (order: OwnPolygon, then OwnTheoremA, OwnTheoremB, Tests, SameClass).
