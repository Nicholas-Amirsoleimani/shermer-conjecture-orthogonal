module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.ZMod.Basic

/-!
# Shermer's conjecture for orthogonal polygons with holes: the statement

*Let `P` be a closed region of the plane bounded by `h + 1` pairwise disjoint simple polygons with
horizontal and vertical edges, `n` corners altogether.  Then at most `(n + h) / 4` (rounded down)
of these corners see all of `P`.*

This file contains everything that is needed to read the theorem.  The definitions are those of
`Rooms/Statement.lean`; the proof is in `Solution.lean`.

No inside or outside of a polygon has to be defined: the region is given as a set, and the polygons
are its boundary.  An orthogonal polygon with `h` holes is the case in which `P` is connected; then
one of the `h + 1` polygons is the outer boundary and the other `h` are the holes.
-/

@[expose] public section

namespace Rooms

/-- The plane. -/
abbrev Pt := ℝ × ℝ

/-- A simple closed polygon whose edges are horizontal and vertical in turn.
The corners are numbered cyclically; edge `i` goes from corner `i` to corner `i + 1`. -/
structure Polygon where
  /-- the number of corners -/
  N : ℕ
  [pos : NeZero N]
  /-- the corners -/
  corner : ZMod N → Pt
  /-- every edge has two different ends -/
  ne_next : ∀ i, corner i ≠ corner (i + 1)
  /-- of two consecutive edges one is horizontal and one is vertical -/
  turn : ∀ i,
    ((corner i).2 = (corner (i + 1)).2 ∧ (corner (i + 1)).1 = (corner (i + 1 + 1)).1) ∨
    ((corner i).1 = (corner (i + 1)).1 ∧ (corner (i + 1)).2 = (corner (i + 1 + 1)).2)
  /-- edges that are not neighbors have no point in common -/
  simple : ∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
    Disjoint (segment ℝ (corner i) (corner (i + 1))) (segment ℝ (corner j) (corner (j + 1)))

attribute [instance] Polygon.pos

namespace Polygon

/-- Edge `i` as a set of points. -/
def edge (C : Polygon) (i : ZMod C.N) : Set Pt := segment ℝ (C.corner i) (C.corner (i + 1))

/-- The polygon as a set of points (a closed curve). -/
def carrier (C : Polygon) : Set Pt := ⋃ i, C.edge i

end Polygon

/-- `P` is a closed region bounded by the pairwise disjoint polygons `C 0, .., C h`:
`P` is compact, it is the closure of its interior, and its boundary is the union of the polygons.
(`P` need not be connected; the theorem is true without it.) -/
structure IsRegion {h : ℕ} (C : Fin (h + 1) → Polygon) (P : Set Pt) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier
  compact : IsCompact P
  regular : closure (interior P) = P
  boundary : frontier P = ⋃ i, (C i).carrier

end Rooms

/-- **The art gallery theorem for orthogonal polygons with holes** (conjecture of T. Shermer, 1980s).
Let `P` be bounded by the `h + 1` polygons `C 0, .., C h`, with `n = ∑ i, (C i).N` corners
altogether.  Then there is a set `G` of at most `(n + h) / 4` corners (division of natural numbers,
so rounded down) such that every point `x` of `P` is seen from some `g` in `G`: the closed segment
from `g` to `x` lies in `P`.  If `P` is connected, `h` is the number of holes. -/
theorem shermer_conjecture_orthogonal
    (h : ℕ) (C : Fin (h + 1) → Rooms.Polygon) (P : Set (ℝ × ℝ)) (hP : Rooms.IsRegion C P) :
    ∃ G : Finset (ℝ × ℝ),
      (∀ g ∈ G, ∃ i j, g = (C i).corner j) ∧
      G.card ≤ ((∑ i, (C i).N) + h) / 4 ∧
      ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P := by
  sorry
