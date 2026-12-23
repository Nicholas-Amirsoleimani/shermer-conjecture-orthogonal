module

public import ArtGallery

/-!
# The proved statement

`Challenge.lean` states the theorem with nothing but Mathlib and the definitions it needs.  Here the
same statement is derived from the full proof (`ArtGallery.lean`).
-/

@[expose] public section

theorem shermer_conjecture_orthogonal
    (h : ℕ) (C : Fin (h + 1) → Rooms.Polygon) (P : Set (ℝ × ℝ)) (hP : Rooms.IsRegion C P) :
    ∃ G : Finset (ℝ × ℝ),
      (∀ g ∈ G, ∃ i j, g = (C i).corner j) ∧
      G.card ≤ ((∑ i, (C i).N) + h) / 4 ∧
      ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P :=
  orthogonal_art_gallery_with_holes h C P hP
