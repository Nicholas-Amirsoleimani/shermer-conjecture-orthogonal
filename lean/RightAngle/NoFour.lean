module

public import RightAngle.Count

/-! # From coloured tracks to good blocks; the case without four-way (section 3) -/

@[expose] public section

open Finset Classical

noncomputable section

namespace RightAngle
namespace Occ
variable {V ι β : Type*} (D : Occ V ι β)

/-- The block `b` is good, said with the colours of the tracks: (alpha) the sum of its colours is
not 0, or (beta) some colour occurs exactly twice, at `p` and `q`, and `Rt p q`. -/
def GoodB (Rt : ι → ι → Prop) (phi : V → Col) (b : β) : Prop :=
  D.S phi b ≠ 0 ∨ ∃ p ∈ D.E, ∃ q ∈ D.E, p ≠ q ∧ D.blk p = b ∧ D.blk q = b ∧
    phi (D.tr p) = phi (D.tr q) ∧
    (∀ r ∈ D.E, D.blk r = b → phi (D.tr r) = phi (D.tr p) → r = p ∨ r = q) ∧ Rt p q

/-- The first choice of what is asked: alpha if the support is not empty, beta if it is. -/
def kind0 (b : β) : Kind := if (D.supp b).Nonempty then .sum else .uni 0

variable {D}

theorem GoodOn.sum_ne {Adj : V → V → Prop} {k : β → Kind} {Z : Finset V} {phi : V → Col}
    (h : D.GoodOn Adj k Z phi) {b : β} (hk : k b = .sum) (hne : (D.supp b).Nonempty)
    (hZ : D.supp b ⊆ Z) : D.S phi b ≠ 0 := by
  have := h.bc b
  rw [hk] at this
  rw [S_eq]
  exact this hne hZ

theorem supp_subset {T : Finset V} (hT : ∀ e ∈ D.E, D.tr e ∈ T) (b : β) : D.supp b ⊆ T := by
  intro t ht
  obtain ⟨e, he, rfl, _⟩ := D.exists_of_mem_supp ht
  exact hT e he

theorem cnt_le {t : V} (b : β) (h : (D.ends t).card ≤ 2) : D.cnt b t ≤ 2 := by
  refine le_trans (card_le_card ?_) h
  intro e he
  simp only [mem_filter] at he
  exact D.mem_ends.2 ⟨he.1, he.2.1⟩

theorem goodB_of_uni {Adj : V → V → Prop} {k : β → Kind} {T : Finset V} {phi : V → Col}
    {Rt : ι → ι → Prop} (h : D.GoodOn Adj k T phi) (hT : ∀ e ∈ D.E, D.tr e ∈ T)
    (h2 : ∀ t, (D.ends t).card ≤ 2)
    (hRt : ∀ p ∈ D.E, ∀ q ∈ D.E, p ≠ q → D.tr p = D.tr q → Rt p q) {b : β} {a : Col}
    (hk : k b = .uni a) (hne : (D.dbl b).Nonempty) (ha : ∀ t ∈ D.supp b, phi t = a) :
    D.GoodB Rt phi b := by
  right
  have hb := h.bc b
  rw [hk] at hb
  have hsub : D.dbl b ⊆ T := by
    intro t ht
    obtain ⟨e, he, rfl, _⟩ := D.exists_of_mem_dbl ht
    exact hT e he
  obtain ⟨c, hca, hc⟩ := hb (by rwa [inter_eq_left.2 hsub])
  rw [inter_eq_left.2 hsub, card_eq_one] at hc
  obtain ⟨t, ht⟩ := hc
  have ht1 : t ∈ D.dbl b ∧ phi t = c := by
    have : t ∈ (D.dbl b).filter fun t => phi t = c := by rw [ht]; simp
    exact mem_filter.1 this
  have h3 := D.mem_dbl.1 ht1.1
  unfold cnt at h3
  obtain ⟨p, q, hpq, h4⟩ := card_eq_two.1 h3
  have hp : p ∈ D.E ∧ D.tr p = t ∧ D.blk p = b := by
    have : p ∈ D.E.filter fun e => D.tr e = t ∧ D.blk e = b := by rw [h4]; simp
    exact mem_filter.1 this
  have hq : q ∈ D.E ∧ D.tr q = t ∧ D.blk q = b := by
    have : q ∈ D.E.filter fun e => D.tr e = t ∧ D.blk e = b := by rw [h4]; simp
    exact mem_filter.1 this
  refine ⟨p, hp.1, q, hq.1, hpq, hp.2.2, hq.2.2, by rw [hp.2.1, hq.2.1], ?_,
    hRt p hp.1 q hq.1 hpq (by rw [hp.2.1, hq.2.1])⟩
  intro r hr hrb hrc
  rw [hp.2.1, ht1.2] at hrc
  have h5 : 0 < D.cnt b (D.tr r) := D.cnt_pos.2 ⟨r, hr, rfl, hrb⟩
  have h6 := cnt_le b (h2 (D.tr r))
  have h7 : D.tr r = t := by
    rcases (by omega : D.cnt b (D.tr r) = 1 ∨ D.cnt b (D.tr r) = 2) with h7 | h7
    · exact absurd ((ha _ (D.mem_supp.2 (by rw [h7]; decide))).symm.trans hrc) (Ne.symm hca)
    · have : D.tr r ∈ (D.dbl b).filter fun t => phi t = c :=
        mem_filter.2 ⟨D.mem_dbl.2 h7, hrc⟩
      rw [ht] at this
      exact mem_singleton.1 this
  have : r ∈ D.E.filter fun e => D.tr e = t ∧ D.blk e = b := mem_filter.2 ⟨hr, h7, hrb⟩
  rw [h4] at this
  simpa using this

/-- If all blocks are treated by the first choice, every block which occurs is good. -/
theorem goodB_of_kind0 {Adj : V → V → Prop} {T : Finset V} {phi : V → Col}
    {Rt : ι → ι → Prop} {k : β → Kind} (h : D.GoodOn Adj k T phi) (hT : ∀ e ∈ D.E, D.tr e ∈ T)
    (h2 : ∀ t, (D.ends t).card ≤ 2)
    (hRt : ∀ p ∈ D.E, ∀ q ∈ D.E, p ≠ q → D.tr p = D.tr q → Rt p q) {b : β}
    (hk : k b = D.kind0 b) (hb : ∃ e ∈ D.E, D.blk e = b) : D.GoodB Rt phi b := by
  unfold kind0 at hk
  by_cases hs : (D.supp b).Nonempty
  · rw [ite_eq_left hs] at hk
    exact Or.inl (h.sum_ne hk hs (supp_subset hT b))
  · rw [ite_eq_right hs] at hk
    rw [not_nonempty_iff_eq_empty] at hs
    refine goodB_of_uni h hT h2 hRt hk ?_ (by simp [hs])
    obtain ⟨e, he, heb⟩ := hb
    refine ⟨D.tr e, D.mem_dbl.2 ?_⟩
    have h5 : 0 < D.cnt b (D.tr e) := D.cnt_pos.2 ⟨e, he, rfl, heb⟩
    have h6 := cnt_le b (h2 (D.tr e))
    have h7 : ¬ Odd (D.cnt b (D.tr e)) := fun h => by
      have := D.mem_supp.2 h
      simp [hs] at this
    rcases (by omega : D.cnt b (D.tr e) = 1 ∨ D.cnt b (D.tr e) = 2) with h8 | h8
    · exact absurd (by rw [h8]; decide) h7
    · exact h8

end Occ

namespace Sys
variable {V ι β : Type*} (S : Sys V ι)

theorem ends_card_le (blk : ι → β) (t : V) : ((S.occ blk).ends t).card ≤ 2 := by
  by_cases ht : t ∈ S.T
  · exact (Nat.le_add_right _ _).trans (S.ends t ht)
  · have : (S.occ blk).ends t = ∅ := by
      unfold Occ.ends
      rw [filter_eq_empty_iff]
      rintro e he rfl
      exact ht (S.tr_mem e he)
    rw [this]; simp

theorem count_le_w (blk : ι → β) (k : β → Kind) (Z : Finset V) (t : V) :
    (Z.filter (S.Adj t)).card + ((S.occ blk).rel k Z t).card ≤ S.w Z t :=
  Nat.add_le_add_left ((S.occ blk).rel_card_le k Z t) _

/-- **The case without four-way**, for the tracks: some colouring is good for all tracks.
The order of the exits is not used. -/
theorem exists_good_of_no_fw (h : ∀ t u, ¬ S.fw t u) (blk : ι → β) (k : β → Kind) :
    ∃ phi, (S.occ blk).GoodOn S.Adj k S.T phi := by
  obtain ⟨phi, h1, _⟩ := (S.occ blk).greedy S.symm S.irrefl (empty_subset S.T)
    ((S.occ blk).goodOn_empty S.Adj k 0) (by
      intro Z _ hZ hne
      obtain ⟨t, ht, h2⟩ := S.exists_w_le hZ (nonempty_of_ne_empty hne) fun t _ u _ => h t u
      exact ⟨t, ht, notMem_empty _, (S.count_le_w blk k Z t).trans h2⟩)
  exact ⟨phi, h1⟩

theorem noFour (h : ∀ t u, ¬ S.fw t u) (blk : ι → β) :
    ∃ phi, (∀ t ∈ S.T, phi t ≠ 0) ∧ (∀ t ∈ S.T, ∀ u ∈ S.T, S.Adj t u → phi t ≠ phi u) ∧
      ∀ Rt : ι → ι → Prop, (∀ p ∈ S.E, ∀ q ∈ S.E, p ≠ q → S.tr p = S.tr q → Rt p q) →
        ∀ b, (∃ e ∈ S.E, blk e = b) → (S.occ blk).GoodB Rt phi b := by
  obtain ⟨phi, h1⟩ := S.exists_good_of_no_fw h blk (S.occ blk).kind0
  exact ⟨phi, h1.ne0, h1.prop, fun Rt hRt b hb =>
    Occ.goodB_of_kind0 h1 S.tr_mem (S.ends_card_le blk) hRt rfl hb⟩

end Sys
end RightAngle
