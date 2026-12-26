module

public import RightAngle.Three

/-! # From a painting of the pieces to a colouring of the complex; Theorem 3

Every soft link has a master and a slave side; the slave side lies on a straight quad and takes the
colours of the master side. The walls of a straight quad are then painted by Lemma 3 (`strip`). -/

@[expose] public section

namespace RightAngle
theorem ip_neg_both : ∀ x y : SP, ip x (neg y) = ip (neg x) y := by decide +kernel
theorem even_add_two {Q : Type*} (q : Q) : ∀ i : Fin 4,
    (Sd.Even (q, i + 2) ↔ Sd.Even (q, i)) := by
  have : ∀ i : Fin 4, (i + 2 = 0 ∨ i + 2 = 2) ↔ (i = 0 ∨ i = 2) := by decide
  exact this
theorem fin4_off : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by decide
theorem fin4_two : ∀ i : Fin 4, i ≠ i + 2 := by decide
end RightAngle

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
namespace QuadComplex
variable {Q : Type*} [Fintype Q] (S : QuadComplex Q)

/-! ## The count of `h` -/

theorem sum_regions (φ : Q → ℤ) : ∑ K ∈ S.net.X, ∑ q ∈ K, φ q = ∑ q, φ q := by
  have h1 : ∀ K ∈ S.net.X, ∑ q ∈ K, φ q = ∑ q ∈ univ.filter (fun q => S.region q = K), φ q := by
    intro K hK
    have : ∃ r, S.region r = K := by
      have h : K ∈ univ.image S.region := hK
      simpa using h
    obtain ⟨r, rfl⟩ := this
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter, mem_univ, true_and]
    exact (nd_iff (S := S) (s := (q, 0))).symm
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (fun q _ => mem_image_of_mem _ (mem_univ q)) φ

/-- the breaks of the regions are the breaks of the quads -/
theorem sum_brk (F : Sd Q → Col × Col) :
    ∑ K ∈ S.net.X, (brk K F : ℤ) = ∑ q, ((bq fun j => F (q, j) : ℕ) : ℤ) := by
  rw [← S.sum_regions]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [brk_eq, Nat.cast_sum]

/-- hard sides of a quad -/
def hq (q : Q) : ℤ := ∑ j : Fin 4, if ∃ w, S.HL (q, j) w then 1 else 0

theorem hs_eq (r : Q) : (S.hs (S.region r) : ℤ) = ∑ q ∈ S.region r, S.hq q := by
  unfold hs hq
  rw [Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum,
    ← Finset.sum_subset (subset_univ (S.region r))]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (q ∈ S.region r ∧ ∃ w, S.HL (q, j) w ∧ w.1 ∈ S.region r) ↔ ∃ w, S.HL (q, j) w := by
      constructor
      · rintro ⟨_, w, h, _⟩; exact ⟨w, h⟩
      · rintro ⟨w, h⟩
        exact ⟨hq, w, h, by rw [← region_eq hq, ← region_hard h.1 h.2]; exact region_self _⟩
    by_cases h : ∃ w, S.HL (q, j) w
    · rw [ite_eq_left (this.2 h), ite_eq_left h]; rfl
    · rw [ite_eq_right fun h' => h (this.1 h'), ite_eq_right h]; rfl
  · intro q _ hq
    simp [hq]

theorem two_h (hC : S.InC) (q : Q) :
    2 * S.paint.h (S.region q) = S.hs (S.region q) - 2 * (S.region q).card + 2 := by
  have h0 : S.paint.h (S.region q) = if S.Rg (S.region q) then 1 else 0 := rfl
  by_cases hs : S.Straight q
  · have h1 : ¬ S.Rg (S.region q) := by
      rintro ⟨r, h2, h3, _⟩
      have h4 : r ∈ S.region q := h2 ▸ region_self r
      rw [region_straight hs, mem_singleton] at h4
      exact h3 (h4 ▸ hs)
    rw [h0, ite_eq_right h1, hs_straight hs, region_straight hs]; simp
  · rw [h0, hs_region hs]
    rcases hC q hs with h | h
    · have h1 : ¬ S.Rg (S.region q) := by
        rintro ⟨r, _, _, h3, _⟩
        have := h.1; omega
      rw [ite_eq_right h1]
      have := h.1; push_cast; omega
    · rw [ite_eq_left ⟨q, rfl, hs, h⟩, h.1]; push_cast; ring

theorem two_links : (2 * S.links : ℤ) = ∑ s : Sd Q, if S.glue s ≠ none then 1 else 0 := by
  have h1 : (univ.filter fun s : Sd Q => S.glue s ≠ none).card =
      (univ.filter fun s : Sd Q => s.Even ∧ S.glue s ≠ none).card +
      (univ.filter fun s : Sd Q => ¬ s.Even ∧ S.glue s ≠ none).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext s; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
    · rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact h2.1 h1.1
  have h2 : (univ.filter fun s : Sd Q => s.Even ∧ S.glue s ≠ none).card =
      (univ.filter fun s : Sd Q => ¬ s.Even ∧ S.glue s ≠ none).card := by
    refine Finset.card_bij' (fun s _ => (S.glue s).getD s) (fun s _ => (S.glue s).getD s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hs.2
      rw [ht, Option.getD_some, S.symm _ _ ht]
      exact ⟨(S.parity _ _ ht).1 hs.1, Option.some_ne_none _⟩
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hs.2
      rw [ht, Option.getD_some, S.symm _ _ ht]
      refine ⟨?_, Option.some_ne_none _⟩
      by_contra h
      exact hs.1 ((S.parity _ _ ht).2 h)
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hs.2
      simp only [ht, Option.getD_some, S.symm _ _ ht]
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hs.2
      simp only [ht, Option.getD_some, S.symm _ _ ht]
  have h3 : ((univ.filter fun s : Sd Q => S.glue s ≠ none).card : ℤ) =
      ∑ s : Sd Q, if S.glue s ≠ none then 1 else 0 := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [← h3, h1, ← h2]
  unfold links
  push_cast; ring

/-- twice `h` of the net is twice `h(S)` -/
theorem bound_eq (hC : S.InC) :
    S.net.bound S.paint.h = 2 * (S.links : ℤ) - 2 * Fintype.card Q + 2 := by
  unfold Net.bound
  have h1 : ∀ K ∈ S.net.X, 2 * S.paint.h K = ∑ q ∈ K, (S.hq q - 2) + 2 := by
    intro K hK
    have : ∃ r, S.region r = K := by
      have h : K ∈ univ.image S.region := hK
      simpa using h
    obtain ⟨r, rfl⟩ := this
    rw [S.two_h hC r, S.hs_eq, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_add_distrib, S.sum_regions,
    Finset.sum_sub_distrib, Net.card_Lk, S.two_links]
  have h2 : ∑ s : Sd Q, (if S.glue s ≠ none then (1 : ℤ) else 0) =
      ∑ q, S.hq q + ∑ s, (if S.net.lk s = s then 0 else 1) := by
    unfold hq
    rw [← Fintype.sum_prod_type' (f := fun q j => if ∃ w, S.HL (q, j) w then (1 : ℤ) else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h3 : S.net.lk s = S.lk s := rfl
    rw [h3]
    by_cases h4 : S.glue s = none
    · have h5 : ¬ ∃ w, S.HL (s.1, s.2) w := by
        rintro ⟨w, hw, _⟩; exact absurd (h4.symm.trans hw) (by simp)
      rw [ite_eq_right (not_not.2 h4), ite_eq_right h5, ite_eq_left (lk_none h4)]; rfl
    · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h4
      rw [ite_eq_left h4]
      by_cases h5 : S.lk s = s
      · rw [ite_eq_left ⟨t, ht, h5⟩, ite_eq_left h5]; rfl
      · have h6 : ¬ ∃ w, S.HL (s.1, s.2) w := by rintro ⟨w, _, hw⟩; exact h5 hw
        rw [ite_eq_right h6, ite_eq_right h5]; rfl
  rw [h2]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  ring_nf

/-! ## Master and slave sides -/

/-- `s` takes the colours of its partner -/
def Slave (s : Sd Q) : Prop :=
  S.lk s ≠ s ∧ S.Straight s.1 ∧ (¬ S.Straight (S.lk s).1 ∨ ¬ s.Even)

variable {S}

theorem slave_lk {s : Sd Q} (h : S.lk s ≠ s) : S.Slave (S.lk s) ↔ ¬ S.Slave s := by
  obtain ⟨h1, h2⟩ := lk_ne h
  have h3 := S.parity _ _ h1
  unfold Slave
  rw [lk_lk]
  have h4 : s ≠ S.lk s := fun h' => h h'.symm
  tauto

theorem slave_sum (φ : Sd Q → ℤ) (h0 : ∀ s, S.lk s = s → φ s = 0) (h1 : ∀ s, φ (S.lk s) = φ s) :
    ∑ s, φ s = 2 * ∑ s, if S.Slave s then φ s else 0 := by
  have h2 : ∑ s, (if S.Slave (S.lk s) then φ (S.lk s) else 0) = ∑ s, if S.Slave s then φ s else 0 :=
    Fintype.sum_equiv ⟨S.lk, S.lk, lk_lk, lk_lk⟩ _ _ fun _ => rfl
  rw [two_mul]
  nth_rw 1 [← h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : S.lk s = s
  · rw [h, h0 s h]; simp
  · rw [h1]
    by_cases h3 : S.Slave s
    · rw [ite_eq_right fun h' => (slave_lk h).1 h' h3, ite_eq_left h3, zero_add]
    · rw [ite_eq_left ((slave_lk h).2 h3), ite_eq_right h3, add_zero]

/-! ## The colouring -/

section Real
variable (F : Sd Q → Col × Col)

/-- the colours of the linked sides -/
def pre (S : QuadComplex Q) (F : Sd Q → Col × Col) (s : Sd Q) : Col × Col :=
  if S.Slave s then ((F (S.lk s)).2, (F (S.lk s)).1) else F s

variable (hne : ∀ s, (F s).1 ≠ (F s).2) (hhard : ∀ s t, S.HL s t → F t = ((F s).2, (F s).1))
  (hall : ∀ q x, ∃ i, (F (q, i)).1 = x ∨ (F (q, i)).2 = x)
  (hstr : ∀ q, S.Straight q → ∀ i, (F (q, i)).2 = (F (q, i + 1)).1)

include hhard in
theorem pre_glue {s t : Sd Q} (h : S.glue s = some t) : pre S F t = ((pre S F s).2, (pre S F s).1) := by
  by_cases h1 : S.lk s = s
  · have h2 : ¬ S.Slave s := fun h' => h'.1 h1
    have h3 : ¬ S.Slave t := fun h' => h'.1 (HL.symm ⟨h, h1⟩).2
    unfold pre
    rw [ite_eq_right h2, ite_eq_right h3]
    exact hhard s t ⟨h, h1⟩
  · have h2 : S.lk s = t := by
      have := (lk_ne h1).1; rw [h] at this; exact (Option.some.inj this).symm
    have h3 := slave_lk h1
    have h4 : S.lk t = s := by rw [← h2, lk_lk]
    rw [h2] at h3
    unfold pre
    by_cases h5 : S.Slave s
    · rw [ite_eq_left h5, ite_eq_right (fun h' => h3.1 h' h5), h2]
    · rw [ite_eq_right h5, ite_eq_left (h3.2 h5), h4]

include hne in
theorem pre_ne (s : Sd Q) : (pre S F s).1 ≠ (pre S F s).2 := by
  unfold pre
  split_ifs
  · exact (hne _).symm
  · exact hne _

theorem spS_pre (s : Sd Q) :
    spS (pre S F) s = if S.Slave s then neg (spS F (S.lk s)) else spS F s := by
  by_cases h : S.Slave s
  · have h1 := S.parity _ _ (lk_ne h.1).1
    rw [ite_eq_left h]
    unfold spS pre
    rw [ite_eq_left h]
    simp only
    rw [sp_comm]
    by_cases h2 : s.Even
    · rw [ite_eq_left h2, ite_eq_right (h1.1 h2), neg_neg']
    · have h3 : (S.lk s).Even := by by_contra h3; exact h2 (h1.2 h3)
      rw [ite_eq_right h2, ite_eq_left h3]
  · rw [ite_eq_right h]
    unfold spS pre
    rw [ite_eq_right h]

include hall hstr in
/-- (4.2): in a straight quad without breaks opposite sides have opposite signed pairs -/
theorem opp {q : Q} (h : S.Straight q) (i : Fin 4) : spS F (q, i + 2) = neg (spS F (q, i)) := by
  have h1 : Function.Surjective fun i => (F (q, i)).1 := by
    intro x
    obtain ⟨j, hj⟩ := hall q x
    rcases hj with hj | hj
    · exact ⟨j, hj⟩
    · exact ⟨j + 1, by simp only [← hstr q h j]; exact hj⟩
  have h2 : Function.Injective fun i => (F (q, i)).1 :=
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨h1, by decide⟩).1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := fin4_add i
  have h3 : [(F (q, i)).1, (F (q, i + 1)).1, (F (q, i + 2)).1, (F (q, i + 3)).1].Nodup := by
    have h4 : [i, i + 1, i + 2, i + 3].Nodup := by revert i; decide
    exact h4.map h2
  have h5 := quad_opp _ _ _ _ h3
  unfold spS
  rw [hstr q h i, hstr q h (i + 2), a5, h5]
  by_cases h6 : Sd.Even (q, i)
  · rw [ite_eq_left h6, ite_eq_left ((even_add_two q i).2 h6)]
  · rw [ite_eq_right h6, ite_eq_right fun h7 => h6 ((even_add_two q i).1 h7)]

theorem slave_tm_nonneg (g : Sd Q → SP) (s : Sd Q) : 0 ≤ if S.Slave s then S.net.tm g s else 0 := by
  unfold Net.tm
  have := ip_ge (g s) (g (S.net.lk s))
  split_ifs <;> omega

theorem pre_of_not_straight {s : Sd Q} (h : ¬ S.Straight s.1) : pre S F s = F s := by
  unfold pre; rw [ite_eq_right fun h' => h h'.2.1]

include hne hall in
/-- A quad that is not straight keeps its colors. -/
theorem one_quad_free {q : Q} (hq : ¬ S.Straight q) {h : Fin 4 → Col × Col}
    (hh : ∀ j, h j = pre S F (q, j)) :
    (∀ j, S.glue (q, j) ≠ none → h j = pre S F (q, j)) ∧ (∀ j, (h j).1 ≠ (h j).2) ∧
      (∀ x, ∃ j, (h j).1 = x ∨ (h j).2 = x) ∧
      (bq h : ℤ) ≤ (bq fun j => F (q, j)) +
        ∑ j, if S.Slave (q, j) then S.net.tm (spS F) (q, j) else 0 := by
  obtain rfl : h = fun j => F (q, j) :=
    funext fun j => (hh j).trans (pre_of_not_straight F (s := (q, j)) hq)
  refine ⟨fun j _ => hh j, fun j => hne _, hall q, ?_⟩
  have := Finset.sum_nonneg fun j (_ : j ∈ (univ : Finset (Fin 4))) =>
    slave_tm_nonneg (S := S) (spS F) (q, j)
  omega

include hne hall hstr in
/-- A straight quad with the linked sides `i, i + 2`, for given colors `h` with the five properties of
`strip`. -/
theorem one_quad_of {q : Q} {i : Fin 4} (hg : S.glue (q, i) ≠ none ∧ S.glue (q, i + 1) = none ∧
      S.glue (q, i + 2) ≠ none ∧ S.glue (q, i + 3) = none) {h : Fin 4 → Col × Col}
    (e0 : h i = pre S F (q, i)) (e2 : h (i + 2) = pre S F (q, i + 2))
    (h1 : ∀ j, (h j).1 ≠ (h j).2) (h2 : ∀ x, ∃ j, (h j).1 = x ∨ (h j).2 = x)
    (h3 : (bq h : ℤ) = 1 + ip (sp (pre S F (q, i)).1 (pre S F (q, i)).2)
      (sp (pre S F (q, i + 2)).1 (pre S F (q, i + 2)).2)) :
    (∀ j, S.glue (q, j) ≠ none → h j = pre S F (q, j)) ∧ (∀ j, (h j).1 ≠ (h j).2) ∧
      (∀ x, ∃ j, (h j).1 = x ∨ (h j).2 = x) ∧
      (bq h : ℤ) ≤ (bq fun j => F (q, j)) +
        ∑ j, if S.Slave (q, j) then S.net.tm (spS F) (q, j) else 0 := by
  have hq : S.Straight q := ⟨i, hg⟩
  obtain ⟨g0, g1, g2, g3⟩ := hg
  have tm0 : ∀ s, 0 ≤ if S.Slave s then S.net.tm (spS F) s else 0 := slave_tm_nonneg (spS F)
  refine ⟨fun j hj => ?_, h1, h2, ?_⟩
  · rcases fin4_off i j with rfl | rfl | rfl | rfl
    · exact e0
    · exact absurd g1 hj
    · exact e2
    · exact absurd g3 hj
  have h4 : (bq h : ℤ) = 1 + ip (spS (pre S F) (q, i)) (spS (pre S F) (q, i + 2)) := by
    rw [h3]
    unfold spS
    by_cases h6 : Sd.Even (q, i)
    · rw [ite_eq_left h6, ite_eq_left ((even_add_two q i).2 h6)]
    · rw [ite_eq_right h6, ite_eq_right fun h7 => h6 ((even_add_two q i).1 h7), ip_neg_neg]
  have h5 : (if S.Slave (q, i) then S.net.tm (spS F) (q, i) else 0) +
      (if S.Slave (q, i + 2) then S.net.tm (spS F) (q, i + 2) else 0) ≤
      ∑ j, if S.Slave (q, j) then S.net.tm (spS F) (q, j) else 0 := by
    rw [← Finset.sum_pair (f := fun j => if S.Slave (q, j) then S.net.tm (spS F) (q, j) else 0)
      (fin4_two i)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => tm0 _
  have h7 : ∀ s, S.Slave s → S.net.tm (spS F) s = 1 + ip (spS F s) (spS F (S.lk s)) := by
    intro s hs
    unfold Net.tm
    exact ite_eq_right hs.1
  have ax : ∀ s, (spS F s).1 ≠ 0 := fun s => by
    rw [spS_axis]; exact sp_axis_ne _ _ (hne s)
  have h8 : (bq h : ℤ) ≤ (if S.Slave (q, i) then S.net.tm (spS F) (q, i) else 0) +
      (if S.Slave (q, i + 2) then S.net.tm (spS F) (q, i + 2) else 0) := by
    rw [h4, spS_pre, spS_pre]
    by_cases k1 : S.Slave (q, i) <;> by_cases k2 : S.Slave (q, i + 2)
    · rw [ite_eq_left k1, ite_eq_left k2, ite_eq_left k1, ite_eq_left k2, h7 _ k1, h7 _ k2,
        opp F hall hstr hq i]
      exact ip_tri _ _ _ (ax _) (ax _) (ax _)
    · rw [ite_eq_left k1, ite_eq_right k2, ite_eq_left k1, ite_eq_right k2, h7 _ k1,
        opp F hall hstr hq i, ip_neg_neg, ip_comm]
      omega
    · rw [ite_eq_right k1, ite_eq_left k2, ite_eq_right k1, ite_eq_left k2, h7 _ k2,
        opp F hall hstr hq i, ip_neg_both]
      omega
    · rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right k1, ite_eq_right k2,
        opp F hall hstr hq i, ip_self_neg]
      omega
  have h9 : (0 : ℤ) ≤ (bq fun j => F (q, j)) := Int.natCast_nonneg _
  omega

include hne hall hstr in
theorem one_quad (q : Q) : ∃ h : Fin 4 → Col × Col,
    (∀ j, S.glue (q, j) ≠ none → h j = pre S F (q, j)) ∧ (∀ j, (h j).1 ≠ (h j).2) ∧
    (∀ x, ∃ j, (h j).1 = x ∨ (h j).2 = x) ∧
    (bq h : ℤ) ≤ (bq fun j => F (q, j)) +
      ∑ j, if S.Slave (q, j) then S.net.tm (spS F) (q, j) else 0 := by
  by_cases hq : S.Straight q
  swap
  · exact ⟨_, one_quad_free F hne hall hq fun _ => rfl⟩
  obtain ⟨i, hg⟩ := hq
  obtain ⟨h, e0, e2, h1, h2, h3⟩ := strip i (pre S F (q, i)) (pre S F (q, i + 2))
    (pre_ne F hne _) (pre_ne F hne _)
  exact ⟨h, one_quad_of F hne hall hstr hg e0 e2 h1 h2 h3⟩

include hhard in
/-- **Lemma 3** for all links at once, for given colors `h` of the quads with the four properties of
`one_quad`. -/
theorem realise_of (h : Q → Fin 4 → Col × Col)
    (h1 : ∀ q j, S.glue (q, j) ≠ none → h q j = pre S F (q, j)) (h2 : ∀ q j, (h q j).1 ≠ (h q j).2)
    (h3 : ∀ q x, ∃ j, (h q j).1 = x ∨ (h q j).2 = x)
    (h4 : ∀ q, (bq (h q) : ℤ) ≤ (bq fun j => F (q, j)) +
      ∑ j, if S.Slave (q, j) then S.net.tm (spS F) (q, j) else 0) :
    S.IsColouring (fun s => h s.1 s.2) ∧ (2 * breaks (fun s : Sd Q => h s.1 s.2) : ℤ) ≤
      2 * ∑ q, ((bq fun j => F (q, j) : ℕ) : ℤ) + ∑ s, S.net.tm (spS F) s := by
  refine ⟨⟨fun s => h2 _ _, fun s t hst => ?_, fun q x => h3 q x⟩, ?_⟩
  · have k1 : S.glue (s.1, s.2) ≠ none := by
      show S.glue s ≠ none; rw [hst]; exact Option.some_ne_none _
    have k2 : S.glue (t.1, t.2) ≠ none := by
      show S.glue t ≠ none; rw [S.symm _ _ hst]; exact Option.some_ne_none _
    rw [h1 _ _ k1, h1 _ _ k2]
    exact pre_glue F hhard hst
  · have h5 : ∑ s, S.net.tm (spS F) s = 2 * ∑ s, if S.Slave s then S.net.tm (spS F) s else 0 := by
      refine slave_sum _ (fun s hs => ?_) fun s => ?_
      · unfold Net.tm; exact ite_eq_left hs
      · unfold Net.tm
        have e : S.net.lk = S.lk := rfl
        rw [e, lk_lk]
        by_cases hs : S.lk s = s
        · rw [ite_eq_left hs, ite_eq_left hs.symm]
        · rw [ite_eq_right hs, ite_eq_right fun h => hs h.symm, ip_comm]
    rw [h5, breaks_eq, Fintype.sum_prod_type, ← mul_add, ← Finset.sum_add_distrib]
    push_cast
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => h4 q) (by norm_num)

include hne hhard hall hstr in
/-- **Lemma 3** for all links at once. -/
theorem realise : ∃ f, S.IsColouring f ∧ (2 * breaks f : ℤ) ≤
    2 * ∑ q, ((bq fun j => F (q, j) : ℕ) : ℤ) + ∑ s, S.net.tm (spS F) s := by
  choose h h1 h2 h3 h4 using one_quad (S := S) F hne hall hstr
  exact ⟨_, realise_of F hhard h h1 h2 h3 h4⟩

end Real

/-- a painting of the net gives a colouring of the complex -/
theorem of_net {c : Finset Q → ℕ} {g : Sd Q → SP}
    (hP : ∀ K ∈ S.net.X, S.paint.P K (c K) g) :
    ∃ f, S.IsColouring f ∧ (2 * breaks f : ℤ) ≤ S.net.cost c g := by
  have h1 : ∀ K, ∃ f, ∀ q, K = S.region q →
      S.Paints K f ∧ brk K f = c K ∧ ∀ s : Sd Q, s.1 ∈ K → g s = spS f s := by
    intro K
    by_cases hK : ∃ q, K = S.region q
    · obtain ⟨q, rfl⟩ := hK
      obtain ⟨f, hf⟩ := hP (S.region q) (mem_image_of_mem _ (mem_univ _)) ⟨q, rfl⟩
      exact ⟨f, fun _ _ => hf⟩
    · exact ⟨fun _ => 0, fun q hq => absurd ⟨q, hq⟩ hK⟩
  choose f0 hf0 using h1
  let F : Sd Q → Col × Col := fun s => f0 (S.region s.1) s
  have hg : ∀ s, spS F s = g s := fun s => ((hf0 _ s.1 rfl).2.2 s (region_self _)).symm
  obtain ⟨f, h2, h3⟩ := realise (S := S) F
    (fun s => (hf0 _ s.1 rfl).1.ne s (region_self _))
    (fun s t hst => by
      have h4 := (hf0 _ s.1 rfl).1.hard s t hst (region_self _)
      have h5 : S.region t.1 = S.region s.1 := region_hard hst.1 hst.2
      show f0 (S.region t.1) t = _
      rw [h5]; exact h4)
    (fun q x => (hf0 _ q rfl).1.all q (region_self _) x)
    (fun q hq i => (hf0 _ q rfl).1.str q (region_self _) hq i)
  refine ⟨f, h2, h3.trans ?_⟩
  unfold Net.cost
  have h6 : spS F = g := funext hg
  rw [h6, ← S.sum_regions]
  have h7 : ∀ K ∈ S.net.X, ∑ q ∈ K, ((bq fun j => F (q, j) : ℕ) : ℤ) = c K := by
    intro K hK
    have : ∃ r, S.region r = K := by
      have h : K ∈ univ.image S.region := hK
      simpa using h
    obtain ⟨r, rfl⟩ := this
    rw [← (hf0 _ r rfl).2.1, brk_eq]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have : S.region q = S.region r := region_eq hq
    show ((bq fun j => f0 (S.region q) (q, j) : ℕ) : ℤ) = _
    rw [this]
  rw [Finset.sum_congr rfl h7]

end QuadComplex

/-- **Theorem 3 follows from Proposition 8** (with Proposition 7 = `QuadComplex.prop7`). -/
theorem theorem3_of_prop8 (h8 : ∀ (Q : Type) [Fintype Q] (S : QuadComplex Q), S.InC → S.Prop8) :
    Theorem3Statement := by
  intro Q _ S hc hC hp
  have h1 := QuadComplex.noCross hc hp S.Tr S.ords fun K hK =>
    ⟨by obtain ⟨q, h, _⟩ := hK; exact ⟨q, h⟩, S.ords_eq hK⟩
  obtain ⟨q0⟩ := hc.1
  obtain ⟨c, g, h2, h3⟩ := S.paint.main (QuadComplex.prop78 hC (h8 Q S hC)) _ S.net rfl
    ⟨_, mem_image_of_mem _ (mem_univ q0)⟩ (QuadComplex.net_conn hc)
    (fun p hp => QuadComplex.mem_ex.2 hp) h1
  obtain ⟨f, h4, h5⟩ := QuadComplex.of_net h2
  refine ⟨f, h4, ?_⟩
  rw [S.bound_eq hC] at h3
  omega

end RightAngle
