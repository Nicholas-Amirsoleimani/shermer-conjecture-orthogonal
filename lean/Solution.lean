module

public import ArtGallery
public import Algorithm.Colr.Main

/-!
# The proved statements

`Challenge.lean` states the two theorems with nothing but Mathlib and the definitions they need.  Here the
same statements are derived from the full proofs (`ArtGallery.lean` and `Algorithm/Colr/Main.lean`).
-/

@[expose] public section

theorem shermer_conjecture_orthogonal
    (h : ℕ) (C : Fin (h + 1) → Rooms.Polygon) (P : Set (ℝ × ℝ)) (hP : Rooms.IsRegion C P) :
    ∃ G : Finset (ℝ × ℝ),
      (∀ g ∈ G, ∃ i j, g = (C i).corner j) ∧
      G.card ≤ ((∑ i, (C i).N) + h) / 4 ∧
      ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P :=
  orthogonal_art_gallery_with_holes h C P hP

theorem orthogonal_guards_in_polynomial_time :
    ∃ (p : Algorithm.Prog) (c d : ℕ),
      ∀ (h : ℕ) (C : Fin (h + 1) → Rooms.Polygon) (P : Set (ℝ × ℝ)), Rooms.IsRegion C P →
        ∃ (s : Algorithm.State) (t : ℕ),
          Algorithm.Run (Algorithm.corners C) (c * (∑ i, (C i).N) ^ d) p (Algorithm.start C) s t ∧
          t ≤ c * (∑ i, (C i).N) ^ d ∧ Algorithm.GoodOutput C P s :=
  Algorithm.orthogonal_art_gallery_polynomial
