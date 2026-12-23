module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import RightAngle.Defs

/-! # Signed pairs

The pair of colours {x, y} has the axis x + y and the sign x1 y2 + x2 y1 (0 for the pair {0, a} of
the axis a, 1 for its complement). A signed pair is an axis with a sign in Z/2. The colours may be
permuted by x -> x + b (`flip b`) and by a linear map of order 3 (`rot`). -/

@[expose] public section

namespace RightAngle

/-- signed pairs: axis and sign -/
abbrev SP := Col × ZMod 2

def om (a b : Col) : ZMod 2 := a.1 * b.2 + a.2 * b.1
def flip (b : Col) (x : SP) : SP := (x.1, x.2 + om x.1 b)
def ro (a : Col) : Col := (a.2, a.1 + a.2)
def rot (x : SP) : SP := (ro x.1, x.2)
def neg (x : SP) : SP := (x.1, x.2 + 1)

/-- the scalar product -/
def ip (x y : SP) : ℤ := if x.1 = y.1 then (if x.2 = y.2 then 1 else -1) else 0

theorem ip_comm : ∀ x y : SP, ip x y = ip y x := by decide +kernel
theorem ip_flip : ∀ (b : Col) (x y : SP), ip (flip b x) (flip b y) = ip x y := by decide +kernel
theorem ip_rot : ∀ x y : SP, ip (rot x) (rot y) = ip x y := by decide +kernel
theorem ip_neg : ∀ x y : SP, ip (neg x) y = - ip x y := by decide +kernel
theorem ip_le : ∀ x y : SP, ip x y ≤ 1 := by decide +kernel
theorem ip_ge : ∀ x y : SP, -1 ≤ ip x y := by decide +kernel
theorem ip_eq_one : ∀ x y : SP, ip x y = 1 → x = y := by decide +kernel
theorem flip_flip : ∀ (a b : Col) (x : SP), flip a (flip b x) = flip (a + b) x := by decide +kernel
theorem flip_axis (b : Col) (x : SP) : (flip b x).1 = x.1 := rfl
theorem rot_axis_ne : ∀ x : SP, x.1 ≠ 0 → (rot x).1 ≠ 0 := by decide +kernel
theorem ip_flip_sum : ∀ x y : SP, y.1 ≠ 0 → ∑ b : Col, ip x (flip b y) = 0 := by decide +kernel
theorem ip_flip_same : ∀ x y : SP, ip x (flip x.1 y) = ip x y := by decide +kernel
theorem ip_flip_other : ∀ (a : Col) (x y : SP), a ≠ 0 → x.1 ≠ 0 → x.1 ≠ a →
    ip x (flip a y) = - ip x y := by decide +kernel
theorem ip_odd : ∀ x y : SP, ((ip x y : ℤ) : ZMod 2) = if x.1 = y.1 then 1 else 0 := by
  decide +kernel
theorem ro_sum : ∀ a b : Col, a ≠ 0 → b ≠ 0 →
    ((if a = b then 1 else 0) + (if a = ro b then 1 else 0) + (if a = ro (ro b) then 1 else 0) :
      ZMod 2) = 1 := by decide +kernel
theorem exists_to_neg : ∀ x y : SP, x.1 ≠ 0 → y.1 ≠ 0 →
    ∃ b, flip b y = neg x ∨ flip b (rot y) = neg x ∨ flip b (rot (rot y)) = neg x := by
  decide +kernel

/-- the signed pair of a side with the colours `x, y`, for an even side -/
def sp (x y : Col) : SP := (x + y, om x y)
theorem sp_comm : ∀ x y : Col, sp x y = sp y x := by decide +kernel
theorem sp_flip : ∀ b x y : Col, sp (x + b) (y + b) = flip b (sp x y) := by decide +kernel
theorem sp_rot : ∀ x y : Col, sp (ro x) (ro y) = rot (sp x y) := by decide +kernel
theorem sp_axis_ne : ∀ x y : Col, x ≠ y → (sp x y).1 ≠ 0 := by decide +kernel

end RightAngle

open Finset Classical

namespace RightAngle
variable {E : Type*}

/-- a block is good: (alpha) or (beta) -/
def GoodS (g : E → SP) (B : Finset E) : Prop :=
  (∃ a, Odd (B.filter fun p => (g p).1 = a).card) ∨
  (∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ g q = neg (g p) ∧
    ∀ r ∈ B, (g r).1 = (g p).1 → r = p ∨ r = q)

/-- `w(s)` for the permutation `s` -/
theorem exists_flip (B : Finset E) (g y : E → SP) (hy : ∀ p ∈ B, (y p).1 ≠ 0) :
    (∃ b, ∑ p ∈ B, ip (g p) (flip b (y p)) ≤ 0) ∧
      ((∃ b, ∑ p ∈ B, ip (g p) (flip b (y p)) ≠ 0) →
        ∃ b, ∑ p ∈ B, ip (g p) (flip b (y p)) ≤ -1) := by
  have h : ∑ b : Col, ∑ p ∈ B, ip (g p) (flip b (y p)) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun p hp => ip_flip_sum _ _ (hy p hp)
  constructor
  · by_contra hc
    push Not at hc
    have : 0 < ∑ b : Col, ∑ p ∈ B, ip (g p) (flip b (y p)) :=
      Finset.sum_pos (fun b _ => hc b) univ_nonempty
    omega
  · rintro ⟨b0, hb0⟩
    by_contra hc
    push Not at hc
    have h1 : ∀ b ∈ (univ : Finset Col), 0 ≤ ∑ p ∈ B, ip (g p) (flip b (y p)) := fun b _ => by
      have := hc b; omega
    exact hb0 ((Finset.sum_eq_zero_iff_of_nonneg h1).1 h b0 (mem_univ _))

/-- The three rotations. -/
def rots (i : Fin 3) (x : SP) : SP := if i = 0 then x else if i = 1 then rot x else rot (rot x)

theorem rots_ne : ∀ (i : Fin 3) (x : SP), x.1 ≠ 0 → (rots i x).1 ≠ 0 := by
  intro i x h
  unfold rots
  split_ifs
  · exact h
  · exact rot_axis_ne _ h
  · exact rot_axis_ne _ (rot_axis_ne _ h)

theorem ip_rots (i : Fin 3) (x y : SP) : ip (rots i x) (rots i y) = ip x y := by
  unfold rots
  split_ifs
  · rfl
  · exact ip_rot _ _
  · rw [ip_rot, ip_rot]

/-- **(alpha)** -/
theorem alpha (B : Finset E) (g y : E → SP) (hg : ∀ p ∈ B, (g p).1 ≠ 0)
    (hy : ∀ p ∈ B, (y p).1 ≠ 0) (h : ∃ a, Odd (B.filter fun p => (g p).1 = a).card) :
    ∃ i b, ∑ p ∈ B, ip (g p) (flip b (rots i (y p))) ≤ -1 := by
  obtain ⟨a, ha⟩ := h
  have ha0 : a ≠ 0 := by
    obtain ⟨p, hp⟩ := Finset.card_pos.1 ha.pos
    rw [mem_filter] at hp
    exact hp.2 ▸ hg p hp.1
  set D := B.filter fun p => (g p).1 = a with hD
  -- some rotation gives an odd sum over D
  have h1 : ∃ i : Fin 3, ((∑ p ∈ D, ip (g p) (rots i (y p)) : ℤ) : ZMod 2) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h2 : ∑ i : Fin 3, ((∑ p ∈ D, ip (g p) (rots i (y p)) : ℤ) : ZMod 2) = (D.card : ZMod 2) := by
      simp only [Int.cast_sum]
      rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := mem_filter.1 hp
      rw [Fin.sum_univ_three, ip_odd, ip_odd, ip_odd, Nat.cast_one]
      exact ro_sum _ _ (hg p hp'.1) (hy p hp'.1)
    rw [Finset.sum_eq_zero fun i _ => hc i] at h2
    exact (ZMod.natCast_ne_zero_iff_odd.2 ha) h2.symm
  obtain ⟨i, hi⟩ := h1
  have h3 : ∑ p ∈ B, ip (g p) (flip 0 (rots i (y p))) + ∑ p ∈ B, ip (g p) (flip a (rots i (y p))) =
      2 * ∑ p ∈ D, ip (g p) (rots i (y p)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, hD, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h0 : ∀ x : SP, flip 0 x = x := by decide +kernel
    rw [h0]
    split_ifs with h4
    · rw [← h4, ip_flip_same]; ring
    · rw [ip_flip_other a _ _ ha0 (hg p hp) h4]; ring
  obtain ⟨b, hb⟩ := (exists_flip B g (fun p => rots i (y p))
    (fun p hp => rots_ne i _ (hy p hp))).2 (by
      by_contra hc
      push Not at hc
      have h5 : ∑ p ∈ D, ip (g p) (rots i (y p)) = 0 := by
        have e1 := hc 0
        have e2 := hc a
        rw [e1, e2] at h3
        omega
      exact hi (by rw [h5]; rfl))
  exact ⟨i, b, hb⟩

/-- **(beta)**, in one line for all cases: the sum becomes at most `<y_p, y_q> - 1`. -/
theorem beta (B : Finset E) (g y : E → SP) (hg : ∀ p ∈ B, (g p).1 ≠ 0)
    (hy : ∀ p ∈ B, (y p).1 ≠ 0) {p q : E} (hp : p ∈ B) (hq : q ∈ B) (hpq : p ≠ q)
    (hn : g q = neg (g p)) (hr : ∀ r ∈ B, (g r).1 = (g p).1 → r = p ∨ r = q) :
    ∃ i b, ∑ r ∈ B, ip (g r) (flip b (rots i (y r))) ≤ ip (y p) (y q) - 1 := by
  obtain ⟨i, b, hb⟩ : ∃ i b, flip b (rots i (y p)) = neg (g p) := by
    obtain ⟨b, h | h | h⟩ := exists_to_neg (g p) (y p) (hg p hp) (hy p hp)
    · exact ⟨0, b, h⟩
    · exact ⟨1, b, h⟩
    · exact ⟨2, b, h⟩
  set a := (g p).1 with ha
  set F := fun r => ip (g r) (flip b (rots i (y r))) with hF
  set G := fun r => ip (g r) (flip (a + b) (rots i (y r))) with hG
  have h1 : ∑ r ∈ B, F r + ∑ r ∈ B, G r = 2 * (F p + F q) := by
    rw [← Finset.sum_add_distrib]
    have h2 : ∀ r ∈ B, r ∉ ({p, q} : Finset E) → F r + G r = 0 := by
      intro r hr1 hr2
      have h3 : (g r).1 ≠ a := fun h => hr2 (by simpa using hr r hr1 h)
      simp only [hF, hG]
      rw [← flip_flip a b, ip_flip_other a _ _ (hg p hp) (hg r hr1) h3]
      ring
    rw [← Finset.sum_subset (s₁ := {p, q}) (by
      intro r hr1
      simp only [mem_insert, mem_singleton] at hr1
      rcases hr1 with rfl | rfl <;> assumption) h2, Finset.sum_pair hpq]
    have h4 : G p = F p := by
      simp only [hF, hG]; rw [← flip_flip a b, ip_flip_same]
    have h5 : G q = F q := by
      have : (g q).1 = a := by rw [hn]; rfl
      simp only [hF, hG]; rw [← flip_flip a b, ← this, ip_flip_same]
    rw [h4, h5]; ring
  have h6 : F p = -1 := by
    simp only [hF]; rw [hb]
    have : ∀ x : SP, ip x (neg x) = -1 := by decide +kernel
    exact this _
  have h7 : F q = ip (y p) (y q) := by
    simp only [hF]; rw [hn, ← hb, ip_flip, ip_rots]
  rw [h6, h7] at h1
  rcases le_total (∑ r ∈ B, F r) (∑ r ∈ B, G r) with h | h
  · exact ⟨i, b, by show ∑ r ∈ B, F r ≤ _; omega⟩
  · exact ⟨i, a + b, by show ∑ r ∈ B, G r ≤ _; omega⟩

end RightAngle
