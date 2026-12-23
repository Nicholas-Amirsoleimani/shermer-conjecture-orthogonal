module

public import Rooms.Final
public import RightAngle.RingRegion

/-!
# The theorem

Every closed region of the plane bounded by `h + 1` pairwise disjoint simple polygons with
horizontal and vertical edges and `n` corners altogether can be guarded from at most
`(n + h) / 4` (rounded down) of its corners.

All words of the statement are defined in `Rooms/Statement.lean`.
-/

@[expose] public section

/-- **The art gallery theorem for orthogonal polygons with holes** (conjecture of Shermer). -/
theorem orthogonal_art_gallery_with_holes : Rooms.MainStatement :=
  Rooms.main RightAngle.theorem3

/-- The same, written out. -/
theorem orthogonal_art_gallery_with_holes'
    (h : ℕ) (C : Fin (h + 1) → Rooms.Polygon) (P : Set (ℝ × ℝ)) (hP : Rooms.IsRegion C P) :
    ∃ G : Finset (ℝ × ℝ),
      (∀ g ∈ G, ∃ i j, g = (C i).corner j) ∧
      G.card ≤ ((∑ i, (C i).N) + h) / 4 ∧
      ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P :=
  orthogonal_art_gallery_with_holes h C P hP

#print axioms orthogonal_art_gallery_with_holes
#print axioms orthogonal_art_gallery_with_holes'
