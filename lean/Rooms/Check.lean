module

public import Rooms.Final

/-! # Tests of the definitions

A rectangle is a region with `n = 4`, `h = 0`; a square ring is a region with `n = 8`, `h = 1`. -/

@[expose] public section

open Finset

noncomputable section

namespace Rooms
namespace Check

/-- The corners of a rectangle, counterclockwise. -/
def rc (a b c d : ℝ) : ZMod 4 → Pt := fun i => (![(a, c), (b, c), (b, d), (a, d)] : Fin 4 → Pt) i

variable {a b c d : ℝ}

theorem rc0 : rc a b c d 0 = (a, c) := rfl
theorem rc1 : rc a b c d 1 = (b, c) := rfl
theorem rc2 : rc a b c d 2 = (b, d) := rfl
theorem rc3 : rc a b c d 3 = (a, d) := rfl

theorem z4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
theorem a0 : (0 : ZMod 4) + 1 = 1 := by decide
theorem a1 : (1 : ZMod 4) + 1 = 2 := by decide
theorem a2 : (2 : ZMod 4) + 1 = 3 := by decide
theorem a3 : (3 : ZMod 4) + 1 = 0 := by decide

/-- A rectangle as a polygon. -/
def rect (hab : a < b) (hcd : c < d) : Polygon where
  N := 4
  corner := rc a b c d
  ne_next i := by
    rcases z4 i with rfl | rfl | rfl | rfl <;>
      simp only [a0, a1, a2, a3, rc0, rc1, rc2, rc3, ne_eq, Prod.mk.injEq, not_and] <;> intros <;>
      linarith
  turn i := by
    rcases z4 i with rfl | rfl | rfl | rfl <;>
      simp only [a0, a1, a2, a3, rc0, rc1, rc2, rc3, true_and, and_true, true_or, or_true]
  simple i j h1 h2 h3 := by
    have h : j = i + 1 + 1 := by revert i j; decide
    subst h
    rcases z4 i with rfl | rfl | rfl | rfl <;>
      simp only [a0, a1, a2, a3, rc0, rc1, rc2, rc3, segment_vert, segment_hor] <;>
      rw [Set.disjoint_left] <;> rintro z ⟨h4, _⟩ ⟨h5, _⟩ <;> linarith

theorem rect_carrier (hab : a < b) (hcd : c < d) : (rect hab hcd).carrier =
    {z : Pt | (z.1 ∈ Set.Icc a b ∧ z.2 ∈ Set.Icc c d) ∧ (z.1 = a ∨ z.1 = b ∨ z.2 = c ∨ z.2 = d)} := by
  have e : ∀ i : ZMod 4, (rect hab hcd).edge i = segment ℝ (rc a b c d i) (rc a b c d (i + 1)) :=
    fun _ => rfl
  have u1 : Set.uIcc b a = Set.Icc a b := by rw [Set.uIcc_comm, Set.uIcc_of_le hab.le]
  have u2 : Set.uIcc d c = Set.Icc c d := by rw [Set.uIcc_comm, Set.uIcc_of_le hcd.le]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  rw [a0, rc0, rc1, segment_hor, Set.uIcc_of_le hab.le] at e0
  rw [a1, rc1, rc2, segment_vert, Set.uIcc_of_le hcd.le] at e1
  rw [a2, rc2, rc3, segment_hor, u1] at e2
  rw [a3, rc3, rc0, segment_vert, u2] at e3
  ext z
  constructor
  · intro hz
    obtain ⟨i, hz⟩ := Set.mem_iUnion.1 hz
    rcases z4 i with rfl | rfl | rfl | rfl
    · rw [e0] at hz
      exact ⟨⟨hz.2, by rw [hz.1]; exact ⟨le_rfl, hcd.le⟩⟩, .inr (.inr (.inl hz.1))⟩
    · rw [e1] at hz
      exact ⟨⟨by rw [hz.1]; exact ⟨hab.le, le_rfl⟩, hz.2⟩, .inr (.inl hz.1)⟩
    · rw [e2] at hz
      exact ⟨⟨hz.2, by rw [hz.1]; exact ⟨hcd.le, le_rfl⟩⟩, .inr (.inr (.inr hz.1))⟩
    · rw [e3] at hz
      exact ⟨⟨by rw [hz.1]; exact ⟨le_rfl, hab.le⟩, hz.2⟩, .inl hz.1⟩
  · rintro ⟨⟨h1, h2⟩, h3 | h3 | h3 | h3⟩
    · exact Set.mem_iUnion.2 ⟨(3 : ZMod 4), by rw [e3]; exact ⟨h3, h2⟩⟩
    · exact Set.mem_iUnion.2 ⟨(1 : ZMod 4), by rw [e1]; exact ⟨h3, h2⟩⟩
    · exact Set.mem_iUnion.2 ⟨(0 : ZMod 4), by rw [e0]; exact ⟨h3, h1⟩⟩
    · exact Set.mem_iUnion.2 ⟨(2 : ZMod 4), by rw [e2]; exact ⟨h3, h1⟩⟩

theorem box_closure (hab : a < b) (hcd : c < d) :
    closure (Set.Ioo a b ×ˢ Set.Ioo c d) = Set.Icc a b ×ˢ Set.Icc c d := by
  rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]

theorem box_interior : interior (Set.Icc a b ×ˢ Set.Icc c d) = Set.Ioo a b ×ˢ Set.Ioo c d := by
  rw [interior_prod_eq, interior_Icc, interior_Icc]

/-- **A rectangle is a region** (`h = 0`, `n = 4`: one guard). -/
theorem rect_region (hab : a < b) (hcd : c < d) :
    IsRegion (h := 0) (fun _ => rect hab hcd) (Set.Icc a b ×ˢ Set.Icc c d) := by
  refine ⟨fun i j hij => absurd (Fin.ext (by omega)) hij, isCompact_Icc.prod isCompact_Icc, ?_, ?_⟩
  · rw [box_interior, box_closure hab hcd]
  · rw [Set.iUnion_const, rect_carrier, (isClosed_Icc.prod isClosed_Icc).frontier_eq, box_interior]
    ext z
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      refine ⟨⟨⟨h1, h2⟩, h3, h4⟩, ?_⟩
      by_contra h6
      push Not at h6
      exact h5 ⟨⟨lt_of_le_of_ne h1 (Ne.symm h6.1), lt_of_le_of_ne h2 h6.2.1⟩,
        lt_of_le_of_ne h3 (Ne.symm h6.2.2.1), lt_of_le_of_ne h4 h6.2.2.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h3 => ?_⟩
      rcases h2 with h2 | h2 | h2 | h2 <;> linarith [h3.1.1, h3.1.2, h3.2.1, h3.2.2]

/-- The two polygons of a square ring. -/
def ringC : Fin (1 + 1) → Polygon :=
  ![rect (a := 0) (b := 3) (c := 0) (d := 3) (by norm_num) (by norm_num),
    rect (a := 1) (b := 2) (c := 1) (d := 2) (by norm_num) (by norm_num)]

/-- The big square without the inside of the small one. -/
def ringP : Set Pt := (Set.Icc 0 3 ×ˢ Set.Icc 0 3) \ (Set.Ioo 1 2 ×ˢ Set.Ioo 1 2)

/-- **A square ring is a region** (`h = 1`, `n = 8`: two guards). -/
theorem ring_region : IsRegion ringC ringP := by
  have c0 : (ringC 0).carrier = _ := rect_carrier (a := 0) (b := 3) (c := 0) (d := 3) (by norm_num) (by norm_num)
  have c1 : (ringC 1).carrier = _ := rect_carrier (a := 1) (b := 2) (c := 1) (d := 2) (by norm_num) (by norm_num)
  have hd : Disjoint (ringC 0).carrier (ringC 1).carrier := by
    rw [c0, c1, Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨⟨⟨h2, h3⟩, h4, h5⟩, _⟩
    rcases h1 with h1 | h1 | h1 | h1 <;> linarith
  have hop : IsOpen (Set.Ioo (1 : ℝ) 2 ×ˢ Set.Ioo (1 : ℝ) 2) := isOpen_Ioo.prod isOpen_Ioo
  have hcl : IsClosed ringP := (isClosed_Icc.prod isClosed_Icc).sdiff hop
  have hint : interior ringP = (Set.Ioo 0 3 ×ˢ Set.Ioo 0 3) \ (Set.Icc 1 2 ×ˢ Set.Icc 1 2) := by
    unfold ringP
    rw [Set.sdiff_eq, interior_inter, box_interior, interior_compl, box_closure (by norm_num) (by norm_num),
      ← Set.sdiff_eq]
  refine ⟨?_, (isCompact_Icc.prod isCompact_Icc).diff hop, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  · refine Set.Subset.antisymm (hcl.closure_subset_iff.2 interior_subset) ?_
    -- four rectangles
    have key : ∀ {a b c d : ℝ}, a < b → c < d →
        Set.Ioo a b ×ˢ Set.Ioo c d ⊆ interior ringP → Set.Icc a b ×ˢ Set.Icc c d ⊆ closure (interior ringP) := by
      intro a b c d h1 h2 h3
      rw [← box_closure h1 h2]; exact closure_mono h3
    have k1 := key (a := 0) (b := 1) (c := 0) (d := 3) (by norm_num) (by norm_num) (by
      rw [hint]; rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, by linarith⟩, h3, h4⟩, fun h => by linarith [h.1.1]⟩)
    have k2 := key (a := 2) (b := 3) (c := 0) (d := 3) (by norm_num) (by norm_num) (by
      rw [hint]; rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨by linarith, h2⟩, h3, h4⟩, fun h => by linarith [h.1.2]⟩)
    have k3 := key (a := 0) (b := 3) (c := 0) (d := 1) (by norm_num) (by norm_num) (by
      rw [hint]; rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3, by linarith⟩, fun h => by linarith [h.2.1]⟩)
    have k4 := key (a := 0) (b := 3) (c := 2) (d := 3) (by norm_num) (by norm_num) (by
      rw [hint]; rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, by linarith, h4⟩, fun h => by linarith [h.2.2]⟩)
    rintro z ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    by_cases h6 : z.1 ≤ 1
    · exact k1 ⟨⟨h1, h6⟩, h3, h4⟩
    by_cases h7 : 2 ≤ z.1
    · exact k2 ⟨⟨h7, h2⟩, h3, h4⟩
    by_cases h8 : z.2 ≤ 1
    · exact k3 ⟨⟨h1, h2⟩, h3, h8⟩
    by_cases h9 : 2 ≤ z.2
    · exact k4 ⟨⟨h1, h2⟩, h9, h4⟩
    exact absurd ⟨⟨not_le.1 h6, not_le.1 h7⟩, not_le.1 h8, not_le.1 h9⟩ h5
  · have hU : (⋃ i, (ringC i).carrier) = (ringC 0).carrier ∪ (ringC 1).carrier := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact .inl hi
        · exact .inr hi
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    rw [hU, c0, c1, hcl.frontier_eq, hint]
    ext z
    simp only [ringP, Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, Set.mem_ofPred_eq,
      Set.mem_union]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩
      by_cases h7 : z.1 = 0 ∨ z.1 = 3 ∨ z.2 = 0 ∨ z.2 = 3
      · exact .inl ⟨⟨⟨h1, h2⟩, h3, h4⟩, h7⟩
      · push Not at h7
        have h8 : (1 ≤ z.1 ∧ z.1 ≤ 2) ∧ 1 ≤ z.2 ∧ z.2 ≤ 2 := by
          by_contra h8
          exact h6 ⟨⟨⟨lt_of_le_of_ne h1 (Ne.symm h7.1), lt_of_le_of_ne h2 h7.2.1⟩,
            lt_of_le_of_ne h3 (Ne.symm h7.2.2.1), lt_of_le_of_ne h4 h7.2.2.2⟩, h8⟩
        refine .inr ⟨h8, ?_⟩
        by_contra h9
        push Not at h9
        exact h5 ⟨⟨lt_of_le_of_ne h8.1.1 (Ne.symm h9.1), lt_of_le_of_ne h8.1.2 h9.2.1⟩,
          lt_of_le_of_ne h8.2.1 (Ne.symm h9.2.2.1), lt_of_le_of_ne h8.2.2 h9.2.2.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨⟨h1, fun h3 => ?_⟩, fun h3 => ?_⟩
        · rcases h2 with h2 | h2 | h2 | h2 <;> linarith [h3.1.1, h3.1.2, h3.2.1, h3.2.2]
        · have h3 := h3.1
          rcases h2 with h2 | h2 | h2 | h2 <;> linarith [h3.1.1, h3.1.2, h3.2.1, h3.2.2]
      · refine ⟨⟨⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, by linarith [h1.2.1], by linarith [h1.2.2]⟩,
          fun h3 => ?_⟩, fun h3 => h3.2 h1⟩
        rcases h2 with h2 | h2 | h2 | h2 <;> linarith [h3.1.1, h3.1.2, h3.2.1, h3.2.2]

/-- The numbers of the theorem: one guard for the rectangle, two for the square ring. -/
theorem numbers : (∑ _i : Fin (0 + 1), (rect (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ))).N + 0) / 4 = 1 ∧
    (∑ i, (ringC i).N + 1) / 4 = 2 := by
  constructor
  · simp [rect]
  · simp [ringC, rect, Fin.sum_univ_two]

end Check
end Rooms
