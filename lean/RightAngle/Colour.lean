module

public import RightAngle.Defs

/-! # The group of the four colours

The axis of the pair `{u, v}` is `u + v`; the three axes are the three non-zero elements. -/

@[expose] public section

namespace RightAngle

theorem col_add_self (x : Col) : x + x = 0 := by revert x; decide

theorem col_nsmul (n : ℕ) (x : Col) : n • x = if Odd n then x else 0 := by
  rcases Nat.even_or_odd n with h | h
  · rw [ite_eq_right (Nat.not_odd_iff_even.2 h)]
    obtain ⟨k, rfl⟩ := h
    rw [add_smul, col_add_self]
  · rw [ite_eq_left h]
    obtain ⟨k, rfl⟩ := h
    rw [add_smul, mul_smul, two_smul, col_add_self, zero_add, one_smul]

theorem col_add_ne_zero {x y : Col} : x + y ≠ 0 ↔ x ≠ y := by revert x y; decide

theorem col_card : Fintype.card Col = 4 := by decide

/-- At most three forbidden colours: one is free. -/
theorem exists_free (F : Finset Col) (h : F.card ≤ 3) : ∃ c, c ∉ F := by
  by_contra hc
  push Not at hc
  have : F = Finset.univ := Finset.eq_univ_iff_forall.2 hc
  rw [this, Finset.card_univ, col_card] at h
  omega

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
/-- The heart of the merging lemma (Lemma 4). -/
theorem exists_free_of_sum : ∀ x y z : Col, x + y + z ≠ 0 →
    ∃ c : Col, c ≠ 0 ∧ c ≠ x ∧ c + y ≠ 0 ∧ c + z ≠ 0 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem col_two : ∀ a b x : Col, a ≠ b → a ≠ 0 → b ≠ 0 → x ≠ 0 → x ≠ a + b → x = a ∨ x = b := by
  decide +kernel

end RightAngle
