module

public import Audit.OwnPolygon
public import Audit.OwnTheoremB
public import Audit.Tests

/-! # The other direction, and a check of my own words

1. Every `Polygon` of the package is a polygon in my textbook sense (so together with `toRooms` the package's
   polygons are exactly the textbook's simple orthogonal polygons without corners of 180 degrees).
2. For a rectangle my `Inside` is the open rectangle; the gallery "5 x 4 without 1..2 x 1..3" exists in version B
   and its floor is the set `RP` of Tests.lean.  So version B is not empty talk. -/

@[expose] public section

namespace SameClass
open Set Own

theorem meet {a b c : Plane} (h : (a.2 = b.2 ∧ b.1 = c.1) ∨ (a.1 = b.1 ∧ b.2 = c.2)) :
    segment ℝ a b ∩ segment ℝ b c = {b} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.2 ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 h2 <;> subst h1 <;> subst h2
  · rw [seg_h, seg_v]; rintro z ⟨h1, h2⟩; exact Prod.ext h2.1 h1.1
  · rw [seg_v, seg_h]; rintro z ⟨h1, h2⟩; exact Prod.ext h1.1 h2.1

/-- **a polygon of the package is a textbook polygon, with the same corners in the same order** -/
theorem rooms_to_own (C : Rooms.Polygon) : ∃ v : Fin C.N → Plane, OrthogonalPolygon v ∧
    curve v = C.carrier ∧ range v = range C.corner := by
  have h4 := (rooms_even C).2
  obtain ⟨N, v, ne, turn, simple⟩ := C
  rename_i pos
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := pos.out; omega⟩
  let w : Fin (m + 1) → Plane := v
  have ne' : ∀ i : Fin (m + 1), w i ≠ w (i + 1) := ne
  have turn' : ∀ i : Fin (m + 1), ((w i).2 = (w (i + 1)).2 ∧ (w (i + 1)).1 = (w (i + 1 + 1)).1) ∨
    ((w i).1 = (w (i + 1)).1 ∧ (w (i + 1)).2 = (w (i + 1 + 1)).2) := turn
  have simple' : ∀ i j : Fin (m + 1), i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
    Disjoint (segment ℝ (w i) (w (i + 1))) (segment ℝ (w j) (w (j + 1))) := simple
  have h4 : 4 ≤ m + 1 := h4
  refine ⟨w, ⟨by omega, ?_, ?_, ?_, ?_⟩, ?_, rfl⟩
  · intro i j hij
    by_contra h1
    by_cases h2 : i + 1 = j
    · subst h2; exact ne' i hij
    by_cases h3 : j + 1 = i
    · subst h3; exact ne' j hij.symm
    exact Set.disjoint_left.1 (simple' i j h1 h2 h3) (left_mem_segment _ _ _) (hij ▸ left_mem_segment _ _ _)
  · intro i; rw [finRotate_apply]
    rcases turn' i with h | h
    · exact .inl h.1
    · exact .inr h.1
  · intro i; simp only [side]; rw [finRotate_apply, finRotate_apply]; exact meet (turn' i)
  · intro i j h1 h2 h3
    rw [finRotate_apply] at h2 h3
    simp only [side]; rw [finRotate_apply, finRotate_apply]
    exact Set.disjoint_iff_inter_eq_empty.1 (simple' i j h1 h2 h3)
  · exact iUnion_congr fun i => by simp only [side]; rw [finRotate_apply]; rfl

/-! ## 2 -/

theorem rect_own {a b c d : ℝ} (h1 : a < b) (h2 : c < d) :
    OrthogonalPolygon (Tests.rc a b c d) ∧ curve (Tests.rc a b c d) = (Tests.rect a b c d h1 h2).carrier := by
  refine ⟨⟨by norm_num, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [Tests.rc] at e1 e2; try linarith)
  · intro i; rw [finRotate_apply]
    rcases (Tests.rect a b c d h1 h2).turn i with h | h
    · exact .inl h.1
    · exact .inr h.1
  · intro i; simp only [side]; rw [finRotate_apply, finRotate_apply]
    exact meet ((Tests.rect a b c d h1 h2).turn i)
  · intro i j e1 e2 e3
    rw [finRotate_apply] at e2 e3
    simp only [side]; rw [finRotate_apply, finRotate_apply]
    exact Set.disjoint_iff_inter_eq_empty.1 ((Tests.rect a b c d h1 h2).simple i j e1 e2 e3)
  · exact iUnion_congr fun i => by simp only [side]; rw [finRotate_apply]; rfl

/-- **for a rectangle, `Inside` is the open rectangle** -/
theorem rect_inside {a b c d : ℝ} (h1 : a < b) (h2 : c < d) (p : Plane) :
    OwnB.Inside (Tests.rc a b c d) p ↔ a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d := by
  have e : ∀ i : Fin 4, OwnB.c (Tests.rc a b c d) i p =
      if (Tests.rc a b c d i).1 = (Tests.rc a b c d (i + 1)).1 ∧ p.1 < (Tests.rc a b c d i).1 ∧
        min (Tests.rc a b c d i).2 (Tests.rc a b c d (i + 1)).2 ≤ p.2 ∧
        p.2 < max (Tests.rc a b c d i).2 (Tests.rc a b c d (i + 1)).2 then 1 else 0 := by
    intro i; simp only [OwnB.c]; rw [finRotate_apply]
  have p0 : OwnB.c (Tests.rc a b c d) 0 p = 0 := by
    rw [e]; exact ite_eq_right fun h => h1.ne h.1
  have p1 : OwnB.c (Tests.rc a b c d) 1 p = if p.1 < b ∧ c ≤ p.2 ∧ p.2 < d then 1 else 0 := by
    rw [e]; change (if b = b ∧ p.1 < b ∧ min c d ≤ p.2 ∧ p.2 < max c d then _ else _) = _
    rw [min_eq_left h2.le, max_eq_right h2.le]; simp only [true_and]
  have p2 : OwnB.c (Tests.rc a b c d) 2 p = 0 := by
    rw [e]; exact ite_eq_right fun h => h1.ne' h.1
  have p3 : OwnB.c (Tests.rc a b c d) 3 p = if p.1 < a ∧ c ≤ p.2 ∧ p.2 < d then 1 else 0 := by
    rw [e]; change (if a = a ∧ p.1 < a ∧ min d c ≤ p.2 ∧ p.2 < max d c then _ else _) = _
    rw [min_eq_right h2.le, max_eq_left h2.le]; simp only [true_and]
  have ps : OwnB.par (Tests.rc a b c d) p = (if p.1 < b ∧ c ≤ p.2 ∧ p.2 < d then 1 else 0) +
      if p.1 < a ∧ c ≤ p.2 ∧ p.2 < d then 1 else 0 := by
    unfold OwnB.par; rw [Fin.sum_univ_four, p0, p1, p2, p3]; ring
  rw [OwnB.inside_iff, mem_ofPred_eq, ps, (rect_own h1 h2).2, Tests.rect_carrier]
  constructor
  · rintro ⟨g1, g2⟩
    by_cases k1 : c ≤ p.2 ∧ p.2 < d
    · by_cases k2 : p.1 < a
      · rw [ite_eq_left ⟨k2.trans h1, k1⟩, ite_eq_left ⟨k2, k1⟩] at g2; exact absurd g2 (by decide)
      · by_cases k3 : p.1 < b
        · push Not at k2 g1
          have g := g1 ⟨k2, k3.le, k1.1, k1.2.le⟩
          exact ⟨lt_of_le_of_ne k2 (Ne.symm g.1), k3, lt_of_le_of_ne k1.1 (Ne.symm g.2.2.1), k1.2⟩
        · rw [ite_eq_right fun h => k3 h.1, ite_eq_right fun h => k2 h.1] at g2; exact absurd g2 (by decide)
    · rw [ite_eq_right fun h => k1 h.2, ite_eq_right fun h => k1 h.2] at g2; exact absurd g2 (by decide)
  · rintro ⟨g1, g2, g3, g4⟩
    refine ⟨fun h => ?_, ?_⟩
    · rcases h.2 with h | h | h | h <;> linarith
    · rw [ite_eq_left ⟨g2, g3.le, g4⟩, ite_eq_right fun h => g1.not_gt h.1, add_zero]

/-- the rectangle with a hole as a gallery of version B -/
def ringGallery : OwnB.Gallery 4 1 (fun _ => 4) where
  outer := Tests.rc 0 5 0 4
  hole _ := Tests.rc 1 2 1 3
  outer_polygon := (rect_own (by norm_num) (by norm_num)).1
  hole_polygon _ := (rect_own (by norm_num) (by norm_num)).1
  hole_inside := by
    intro _ p hp
    rw [(rect_own (by norm_num) (by norm_num)).2, Tests.rect_carrier] at hp
    obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := hp
    rw [rect_inside (by norm_num) (by norm_num)]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  holes_apart k l h := absurd (Fin.ext (by omega)) h

/-- **its floor is the set `RP`: everything in the big rectangle that is not in the open hole** -/
theorem ringGallery_region : ringGallery.region = Tests.RP := by
  ext p
  have a1 : p ∈ curve ringGallery.outer ↔
      (0 ≤ p.1 ∧ p.1 ≤ 5 ∧ 0 ≤ p.2 ∧ p.2 ≤ 4) ∧ (p.1 = 0 ∨ p.1 = 5 ∨ p.2 = 0 ∨ p.2 = 4) := by
    change p ∈ curve (Tests.rc 0 5 0 4) ↔ _
    rw [(rect_own (by norm_num) (by norm_num)).2]; exact Tests.rect_carrier (by norm_num) (by norm_num) p
  have a2 : OwnB.Inside ringGallery.outer p ↔ 0 < p.1 ∧ p.1 < 5 ∧ 0 < p.2 ∧ p.2 < 4 :=
    rect_inside (by norm_num) (by norm_num) p
  have a3 : ∀ k, OwnB.Inside (ringGallery.hole k) p ↔ 1 < p.1 ∧ p.1 < 2 ∧ 1 < p.2 ∧ p.2 < 3 := fun _ =>
    rect_inside (by norm_num) (by norm_num) p
  simp only [OwnB.Gallery.region, Tests.RP, mem_ofPred_eq, a1, a2, a3]
  refine and_congr ⟨?_, fun h => ?_⟩ ⟨fun h => h 0, fun h _ => h⟩
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · exact h.1
    · exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  · by_cases k : p.1 = 0 ∨ p.1 = 5 ∨ p.2 = 0 ∨ p.2 = 4
    · exact .inl ⟨h, k⟩
    · push Not at k
      exact .inr ⟨lt_of_le_of_ne h.1 (Ne.symm k.1), lt_of_le_of_ne h.2.1 k.2.1,
        lt_of_le_of_ne h.2.2.1 (Ne.symm k.2.2.1), lt_of_le_of_ne h.2.2.2 k.2.2.2⟩

#print axioms rooms_to_own
#print axioms rect_inside
#print axioms ringGallery_region

end SameClass
