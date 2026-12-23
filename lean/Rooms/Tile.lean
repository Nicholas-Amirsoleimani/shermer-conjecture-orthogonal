module

public import Rooms.Cutting

/-!
# The quads of a cutting tile the room

`cr p q x` = +1 if the edge `p → q` is a floor below `x`, -1 if it is a ceiling below `x`, else 0.
Added over the four sides of a good quad this is 1 inside and 0 outside (`quad_cr`); so by
`Cut.sum` the count for the first permutation is the number of quads that contain `x`.
-/

@[expose] public section

namespace Rooms

open Classical in
/-- (Floors) - (ceilings) below `x`, for one edge `p → q`. -/
noncomputable def cr (p q x : Pt) : ℤ :=
  (if p.1 < x.1 ∧ x.1 < q.1 ∧ 0 < ccw p q x then 1 else 0) -
  (if q.1 < x.1 ∧ x.1 < p.1 ∧ ccw p q x < 0 then 1 else 0)

theorem ccw_swap (p q x : Pt) : ccw q p x = - ccw p q x := by simp only [ccw]; ring

theorem ccw_rot (p q x : Pt) : ccw q x p = ccw p q x := by simp only [ccw]; ring

theorem ccw_add (p q r x : Pt) : ccw p q x + ccw q r x + ccw r p x = ccw p q r := by
  simp only [ccw]; ring

theorem ccw_bary (p q r x : Pt) :
    ccw q r x * (p.1 - x.1) + ccw r p x * (q.1 - x.1) + ccw p q x * (r.1 - x.1) = 0 := by
  simp only [ccw]; ring

theorem cr_swap (p q x : Pt) : cr q p x = - cr p q x := by
  simp only [cr, ccw_swap p q x]
  simp only [Left.neg_pos_iff, Left.neg_neg_iff]
  ring

theorem cr_vert {p q x : Pt} (h : p.1 = q.1) : cr p q x = 0 := by
  have h1 : ¬ (p.1 < x.1 ∧ x.1 < q.1 ∧ 0 < ccw p q x) := fun ⟨a, b, _⟩ => by linarith
  have h2 : ¬ (q.1 < x.1 ∧ x.1 < p.1 ∧ ccw p q x < 0) := fun ⟨a, b, _⟩ => by linarith
  simp [cr, h1, h2]

/-- `x` lies strictly inside the triangle. -/
def InTri (p q r x : Pt) : Prop := 0 < ccw p q x ∧ 0 < ccw q r x ∧ 0 < ccw r p x

open Classical in
theorem tri_aux {p q r x : Pt} (hD : 0 < ccw p q r) (h1 : ccw p q x ≠ 0) (h2 : ccw q r x ≠ 0)
    (h3 : ccw r p x ≠ 0) (hp : p.1 < x.1) (hq : x.1 < q.1) (hr : x.1 < r.1) :
    cr p q x + cr q r x + cr r p x = if InTri p q r x then 1 else 0 := by
  have e1 := ccw_add p q r x
  have e2 := ccw_bary p q r x
  have c2 : cr q r x = 0 := by
    have k1 : ¬ (q.1 < x.1 ∧ x.1 < r.1 ∧ 0 < ccw q r x) := fun h => lt_asymm hq h.1
    have k2 : ¬ (r.1 < x.1 ∧ x.1 < q.1 ∧ ccw q r x < 0) := fun h => lt_asymm hr h.1
    simp [cr, k1, k2]
  have c1 : cr p q x = if 0 < ccw p q x then 1 else 0 := by
    have k2 : ¬ (q.1 < x.1 ∧ x.1 < p.1 ∧ ccw p q x < 0) := fun h => lt_asymm hq h.1
    simp [cr, k2, hp, hq]
  have c3 : cr r p x = - if ccw r p x < 0 then 1 else 0 := by
    have k2 : ¬ (r.1 < x.1 ∧ x.1 < p.1 ∧ 0 < ccw r p x) := fun h => lt_asymm hr h.1
    simp [cr, k2, hp, hr]
  rw [c1, c2, c3]
  simp only [InTri]
  rcases lt_or_gt_of_ne h1 with g | g <;> rcases lt_or_gt_of_ne h3 with b | b
  · exfalso
    have : ccw q r x < 0 := by
      by_contra hc
      have hc' : 0 < ccw q r x := lt_of_le_of_ne (not_lt.1 hc) h2.symm
      nlinarith [mul_pos hc' (sub_pos.2 hp), mul_pos (neg_pos.2 b) (sub_pos.2 hq),
        mul_pos (neg_pos.2 g) (sub_pos.2 hr)]
    linarith
  · simp [not_lt.2 g.le, not_lt.2 b.le]
  · simp [g, b, not_lt.2 b.le]
  · have : 0 < ccw q r x := by
      by_contra hc
      have hc' : ccw q r x < 0 := lt_of_le_of_ne (not_lt.1 hc) h2
      nlinarith [mul_pos (neg_pos.2 hc') (sub_pos.2 hp), mul_pos b (sub_pos.2 hq),
        mul_pos g (sub_pos.2 hr)]
    simp [g, b, not_lt.2 b.le, this]

open Classical in
theorem tri_aux' {p q r x : Pt} (hD : 0 < ccw p q r) (h1 : ccw p q x ≠ 0) (h2 : ccw q r x ≠ 0)
    (h3 : ccw r p x ≠ 0) (hp : x.1 < p.1) (hq : q.1 < x.1) (hr : r.1 < x.1) :
    cr p q x + cr q r x + cr r p x = if InTri p q r x then 1 else 0 := by
  have e1 := ccw_add p q r x
  have e2 := ccw_bary p q r x
  have c2 : cr q r x = 0 := by
    have k1 : ¬ (q.1 < x.1 ∧ x.1 < r.1 ∧ 0 < ccw q r x) := fun h => lt_asymm hr h.2.1
    have k2 : ¬ (r.1 < x.1 ∧ x.1 < q.1 ∧ ccw q r x < 0) := fun h => lt_asymm hq h.2.1
    simp [cr, k1, k2]
  have c1 : cr p q x = - if ccw p q x < 0 then 1 else 0 := by
    have k2 : ¬ (p.1 < x.1 ∧ x.1 < q.1 ∧ 0 < ccw p q x) := fun h => lt_asymm hq h.2.1
    simp [cr, k2, hp, hq]
  have c3 : cr r p x = if 0 < ccw r p x then 1 else 0 := by
    have k2 : ¬ (p.1 < x.1 ∧ x.1 < r.1 ∧ ccw r p x < 0) := fun h => lt_asymm hr h.2.1
    simp [cr, k2, hp, hr]
  rw [c1, c2, c3]
  simp only [InTri]
  rcases lt_or_gt_of_ne h1 with g | g <;> rcases lt_or_gt_of_ne h3 with b | b
  · exfalso
    have : ccw q r x < 0 := by
      by_contra hc
      have hc' : 0 < ccw q r x := lt_of_le_of_ne (not_lt.1 hc) h2.symm
      nlinarith [mul_pos hc' (sub_pos.2 hp), mul_pos (neg_pos.2 b) (sub_pos.2 hq),
        mul_pos (neg_pos.2 g) (sub_pos.2 hr)]
    linarith
  · simp [g, b, not_lt.2 g.le]
  · simp [not_lt.2 g.le, not_lt.2 b.le]
  · have : 0 < ccw q r x := by
      by_contra hc
      have hc' : ccw q r x < 0 := lt_of_le_of_ne (not_lt.1 hc) h2
      nlinarith [mul_pos (neg_pos.2 hc') (sub_pos.2 hp), mul_pos b (sub_pos.2 hq),
        mul_pos g (sub_pos.2 hr)]
    simp [g, b, not_lt.2 g.le, this]

open Classical in
theorem tri_cr {p q r x : Pt} (hD : 0 < ccw p q r) (h1 : ccw p q x ≠ 0) (h2 : ccw q r x ≠ 0)
    (h3 : ccw r p x ≠ 0) (hp : p.1 ≠ x.1) (hq : q.1 ≠ x.1) (hr : r.1 ≠ x.1) :
    cr p q x + cr q r x + cr r p x = if InTri p q r x then 1 else 0 := by
  have r1 : InTri q r p x ↔ InTri p q r x := by simp only [InTri]; tauto
  have r2 : InTri r p q x ↔ InTri p q r x := by simp only [InTri]; tauto
  have D1 : 0 < ccw q r p := by rw [ccw_rot]; exact hD
  have D2 : 0 < ccw r p q := by rw [ccw_rot, ccw_rot]; exact hD
  have e2 := ccw_bary p q r x
  have e1 := ccw_add p q r x
  rcases lt_or_gt_of_ne hp with a | a <;> rcases lt_or_gt_of_ne hq with b | b <;>
    rcases lt_or_gt_of_ne hr with d | d
  · -- all left
    have : ¬ InTri p q r x := fun ⟨t1, t2, t3⟩ => by
      nlinarith [mul_pos t1 (sub_pos.2 d), mul_pos t2 (sub_pos.2 a), mul_pos t3 (sub_pos.2 b)]
    simp [cr, this, not_lt.2 a.le, not_lt.2 b.le, not_lt.2 d.le]
  · rw [← r2, ← tri_aux' D2 h3 h1 h2 d a b]; ring
  · rw [← r1, ← tri_aux' D1 h2 h3 h1 b d a]; ring
  · exact tri_aux hD h1 h2 h3 a b d
  · exact tri_aux' hD h1 h2 h3 a b d
  · rw [← r1, ← tri_aux D1 h2 h3 h1 b d a]; ring
  · rw [← r2, ← tri_aux D2 h3 h1 h2 d a b]; ring
  · have : ¬ InTri p q r x := fun ⟨t1, t2, t3⟩ => by
      nlinarith [mul_pos t1 (sub_pos.2 d), mul_pos t2 (sub_pos.2 a), mul_pos t3 (sub_pos.2 b)]
    simp [cr, this, not_lt.2 a.le, not_lt.2 b.le, not_lt.2 d.le]

/-- `x` lies strictly inside the quad `a b r l`. -/
def InQuad (a b r l x : Pt) : Prop :=
  0 < ccw a b x ∧ 0 < ccw b r x ∧ 0 < ccw r l x ∧ 0 < ccw l a x

/-- `x` lies on none of the lines through two of the corners and on no vertical line through one. -/
structure Off (a b r l x : Pt) : Prop where
  ab : ccw a b x ≠ 0
  br : ccw b r x ≠ 0
  rl : ccw r l x ≠ 0
  la : ccw l a x ≠ 0
  ar : ccw a r x ≠ 0
  a : a.1 ≠ x.1
  b : b.1 ≠ x.1
  r : r.1 ≠ x.1
  l : l.1 ≠ x.1

open Classical in
theorem quad_cr {a b r l x : Pt} (h1 : 0 < ccw a b r) (h2 : 0 < ccw a b l) (h3 : 0 < ccw r l a)
    (h4 : 0 < ccw r l b) (h : Off a b r l x) :
    cr a b x + cr b r x + cr r l x + cr l a x = if InQuad a b r l x then 1 else 0 := by
  have hra : ccw r a x ≠ 0 := by rw [ccw_swap]; exact neg_ne_zero.2 h.ar
  have t1 := tri_cr h1 h.ab h.br hra h.a h.b h.r
  have t2 := tri_cr (p := a) (q := r) (r := l) (by rw [← ccw_rot]; exact h3) h.ar h.rl h.la
    h.a h.r h.l
  have e : cr r a x = - cr a r x := cr_swap a r x
  have hs : ccw r a x = - ccw a r x := ccw_swap a r x
  have key : cr a b x + cr b r x + cr r l x + cr l a x =
      (if InTri a b r x then 1 else 0) + (if InTri a r l x then 1 else 0) := by
    rw [← t1, ← t2, e]; ring
  rw [key]
  -- the sum of the four small areas, in two ways
  have s1 := ccw_add a b r x
  have s2 := ccw_add a r l x
  have b1 := ccw_bary a b r x
  have b2 := ccw_bary a r l x
  by_cases hT1 : InTri a b r x
  · have hn : ¬ InTri a r l x := fun h' => by
      have := hT1.2.2; have := h'.1; linarith
    have hin : InQuad a b r l x := by
      refine ⟨hT1.1, hT1.2.1, ?_, ?_⟩
      · -- `x` is a mean of `a, b, r`
        have : ccw r l x * ccw a b r = ccw b r x * ccw r l a + ccw r a x * ccw r l b := by
          simp only [ccw]; ring
        have h5 := mul_pos hT1.2.1 h3
        have h6 := mul_pos hT1.2.2 h4
        by_contra hc
        nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) h1.le]
      · have : ccw l a x * ccw a b r = ccw r a x * ccw a b l + ccw a b x * ccw r l a := by
          simp only [ccw]; ring
        have h5 := mul_pos hT1.2.2 h2
        have h6 := mul_pos hT1.1 h3
        by_contra hc
        nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) h1.le]
    simp [hT1, hn, hin]
  · by_cases hT2 : InTri a r l x
    · have hin : InQuad a b r l x := by
        refine ⟨?_, ?_, hT2.2.1, hT2.2.2⟩
        · have : ccw a b x * ccw r l a = ccw l a x * ccw a b r + ccw a r x * ccw a b l := by
            simp only [ccw]; ring
          have h5 := mul_pos hT2.2.2 h1
          have h6 := mul_pos hT2.1 h2
          by_contra hc
          nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) h3.le]
        · have : ccw b r x * ccw r l a = ccw r l x * ccw a b r + ccw a r x * ccw r l b := by
            simp only [ccw]; ring
          have h5 := mul_pos hT2.2.1 h1
          have h6 := mul_pos hT2.1 h4
          by_contra hc
          nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) h3.le]
      simp [hT1, hT2, hin]
    · have hn : ¬ InQuad a b r l x := by
        rintro ⟨q1, q2, q3, q4⟩
        rcases lt_or_gt_of_ne h.ar with g | g
        · exact hT1 ⟨q1, q2, by linarith⟩
        · exact hT2 ⟨g, q3, q4⟩
      simp [hT1, hT2, hn]

end Rooms
