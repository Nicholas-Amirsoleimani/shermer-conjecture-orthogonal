module

public import RightAngle.NoFour

/-! # The merging lemma (section 4, Lemma 4) and rooted systems

`Cub Adj D U R`: a forest on `U` with entries `D` in blocks without doubles, all of size at
least 2. Every node has the total 3 (neighbours + entries), but the roots (set `R`) have the
total 1. With `R = ∅` this is the situation of Lemma 5, with `R` = roots of the arms the one of 6.5.
A solution uses only the colours `a, b` on the roots, `a` an even number of times. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

namespace Occ
variable {V ι β : Type*} (D : Occ V ι β)

/-- the size of a block -/
def bs (b : β) : ℕ := (D.E.filter fun e => D.blk e = b).card

/-- `phi` solves the system. -/
structure Sol (Adj : V → V → Prop) (U R : Finset V) (a b : Col) (phi : V → Col) : Prop where
  ne0 : ∀ t ∈ U, phi t ≠ 0
  prop : ∀ t ∈ U, ∀ u ∈ U, Adj t u → phi t ≠ phi u
  bl : ∀ e ∈ D.E, D.S phi (D.blk e) ≠ 0
  root : ∀ r ∈ R, phi r = a ∨ phi r = b
  even : Even (R.filter fun r => phi r = a).card

/-- Merge the leaf with the entries `e1, e2` into its neighbour `p`. -/
def merge (e1 e2 : ι) (p : V) : Occ V ι β where
  E := D.E.erase e2
  tr := Function.update D.tr e1 p
  blk := fun e => if D.blk e = D.blk e2 then D.blk e1 else D.blk e

/-- `t` is a leaf with neighbour `p` and the two entries `e1, e2` in different blocks. -/
structure Leaf (Adj : V → V → Prop) (U : Finset V) (t p : V) (e1 e2 : ι) : Prop where
  ht : t ∈ U
  hp : p ∈ U
  hpt : p ≠ t
  adj : Adj t p
  only : ∀ u ∈ U, Adj t u → u = p
  h1 : e1 ∈ D.E
  h2 : e2 ∈ D.E
  h12 : e1 ≠ e2
  t1 : D.tr e1 = t
  t2 : D.tr e2 = t
  ends : ∀ e ∈ D.E, D.tr e = t → e = e1 ∨ e = e2
  blk : D.blk e1 ≠ D.blk e2

namespace Leaf
variable {D} {Adj : V → V → Prop} {U : Finset V} {t p : V} {e1 e2 : ι}
  (L : D.Leaf Adj U t p e1 e2)
include L

theorem swap : D.Leaf Adj U t p e2 e1 :=
  ⟨L.ht, L.hp, L.hpt, L.adj, L.only, L.h2, L.h1, L.h12.symm, L.t2, L.t1,
    fun e he h => (L.ends e he h).symm, L.blk.symm⟩

theorem mem_E {e : ι} : e ∈ (D.merge e1 e2 p).E ↔ e ≠ e2 ∧ e ∈ D.E := mem_erase

theorem e1_mem : e1 ∈ (D.merge e1 e2 p).E := L.mem_E.2 ⟨L.h12, L.h1⟩

theorem tr_e1 : (D.merge e1 e2 p).tr e1 = p := Function.update_self _ _ _

theorem tr_ne {e : ι} (h : e ≠ e1) : (D.merge e1 e2 p).tr e = D.tr e :=
  Function.update_of_ne h _ _

theorem blk_iff {e : ι} : (D.merge e1 e2 p).blk e = D.blk e1 ↔
    D.blk e = D.blk e1 ∨ D.blk e = D.blk e2 := by
  show (if D.blk e = D.blk e2 then D.blk e1 else D.blk e) = _ ↔ _
  split_ifs with h
  · simp [h]
  · simp [h]

theorem blk_other {e : ι} {b : β} (hb : b ≠ D.blk e1) :
    (D.merge e1 e2 p).blk e = b ↔ D.blk e = b ∧ b ≠ D.blk e2 := by
  show (if D.blk e = D.blk e2 then D.blk e1 else D.blk e) = _ ↔ _
  split_ifs with h
  · constructor
    · intro h'; exact absurd h'.symm hb
    · rintro ⟨h1, h2⟩; exact absurd (h1.symm.trans h) h2
  · constructor
    · rintro rfl; exact ⟨rfl, h⟩
    · exact fun h => h.1

/-- Outside `e1, e2` nothing lies on `t`. -/
theorem tr_ne_t {e : ι} (he : e ∈ D.E) (h1 : e ≠ e1) (h2 : e ≠ e2) : D.tr e ≠ t := fun h => by
  rcases L.ends e he h with h | h
  · exact h1 h
  · exact h2 h

theorem S_other {phi : V → Col} {b : β} (hb1 : b ≠ D.blk e1) (hb2 : b ≠ D.blk e2) (c : Col) :
    D.S (Function.update phi t c) b = (D.merge e1 e2 p).S phi b := by
  unfold S
  refine Finset.sum_congr ?_ ?_
  · ext e
    simp only [mem_filter, L.mem_E, L.blk_other hb1]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h1⟩, h2, hb2⟩
      rintro rfl
      exact hb2 h2.symm
    · rintro ⟨⟨_, h1⟩, h2, _⟩
      exact ⟨h1, h2⟩
  · intro e he
    obtain ⟨h1, h2, _⟩ := by simpa only [mem_filter, L.mem_E, L.blk_other hb1] using he
    have h3 : e ≠ e1 := by rintro rfl; exact hb1 h2.symm
    rw [L.tr_ne h3, Function.update_of_ne (L.tr_ne_t h1.2 h3 h1.1)]

theorem mem1 : e1 ∈ D.E.filter fun e => D.blk e = D.blk e1 := mem_filter.2 ⟨L.h1, rfl⟩

theorem mem2 : e2 ∈ D.E.filter fun e => D.blk e = D.blk e2 := mem_filter.2 ⟨L.h2, rfl⟩

theorem S_split (phi : V → Col) (c : Col) : D.S (Function.update phi t c) (D.blk e1) =
    c + ∑ e ∈ (D.E.filter fun e => D.blk e = D.blk e1).erase e1, phi (D.tr e) := by
  unfold S
  rw [← Finset.add_sum_erase _ _ L.mem1, L.t1, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := by simpa only [mem_erase, mem_filter] using he
  rw [Function.update_of_ne]
  refine L.tr_ne_t h2 h1 ?_
  rintro rfl
  exact L.blk h3.symm

theorem merged_filter : ((D.merge e1 e2 p).E.filter fun e => (D.merge e1 e2 p).blk e = D.blk e1) =
    (D.E.filter fun e => D.blk e = D.blk e1) ∪
      (D.E.filter fun e => D.blk e = D.blk e2).erase e2 := by
  ext e
  simp only [mem_filter, L.mem_E, L.blk_iff, mem_union, mem_erase]
  constructor
  · tauto
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨⟨?_, h1⟩, Or.inl h2⟩
      rintro rfl
      exact L.blk h2.symm
    · tauto

theorem merged_disj : Disjoint (D.E.filter fun e => D.blk e = D.blk e1)
    ((D.E.filter fun e => D.blk e = D.blk e2).erase e2) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [mem_filter, mem_erase] at h1 h2
  exact L.blk (h1.2.symm.trans h2.2.2)

theorem S_merged (phi : V → Col) : (D.merge e1 e2 p).S phi (D.blk e1) =
    phi p + ∑ e ∈ (D.E.filter fun e => D.blk e = D.blk e1).erase e1, phi (D.tr e) +
      ∑ e ∈ (D.E.filter fun e => D.blk e = D.blk e2).erase e2, phi (D.tr e) := by
  unfold S
  rw [L.merged_filter, Finset.sum_union L.merged_disj]
  congr 1
  · rw [← Finset.add_sum_erase _ _ L.mem1, L.tr_e1]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [L.tr_ne (ne_of_mem_erase he)]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [L.tr_ne]
    rintro rfl
    exact L.blk (mem_filter.1 (mem_of_mem_erase he)).2

theorem bs_merged : (D.merge e1 e2 p).bs (D.blk e1) + 1 = D.bs (D.blk e1) + D.bs (D.blk e2) := by
  unfold bs
  rw [L.merged_filter, card_union_of_disjoint L.merged_disj, add_assoc,
    card_erase_add_one L.mem2]

theorem bs_other {b : β} (hb1 : b ≠ D.blk e1) (hb2 : b ≠ D.blk e2) :
    (D.merge e1 e2 p).bs b = D.bs b := by
  unfold bs
  congr 1
  ext e
  simp only [mem_filter, L.mem_E, L.blk_other hb1]
  constructor
  · tauto
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, h1⟩, h2, hb2⟩
    rintro rfl
    exact hb2 h2.symm

theorem cnt_merged {q : V} (hq : q ≠ t) : (D.merge e1 e2 p).cnt (D.blk e1) q =
    D.cnt (D.blk e1) q + D.cnt (D.blk e2) q + if q = p then 1 else 0 := by
  have h0 : ∀ e, D.tr e = q → e ≠ e1 ∧ e ≠ e2 := by
    rintro e rfl
    exact ⟨by rintro rfl; exact hq L.t1, by rintro rfl; exact hq L.t2⟩
  have h1 : Disjoint (D.E.filter fun e => D.tr e = q ∧ D.blk e = D.blk e1)
      (D.E.filter fun e => D.tr e = q ∧ D.blk e = D.blk e2) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [mem_filter] at h1 h2
    exact L.blk (h1.2.2.symm.trans h2.2.2)
  unfold cnt
  rw [← card_union_of_disjoint h1]
  split_ifs with h
  · rw [← card_insert_of_notMem (a := e1)]
    · congr 1
      ext e
      simp only [mem_filter, L.mem_E, L.blk_iff, mem_union, mem_insert]
      by_cases he : e = e1
      · subst he
        simp [L.tr_e1, h, L.h12, L.h1]
      · rw [L.tr_ne he]
        have := h0 e
        simp only [he, false_or]
        tauto
    · simp only [mem_union, mem_filter, L.t1, hq.symm, false_and, and_false, or_false,
        not_false_iff]
  · rw [add_zero]
    congr 1
    ext e
    simp only [mem_filter, L.mem_E, L.blk_iff, mem_union]
    by_cases he : e = e1
    · subst he
      simp [L.tr_e1, Ne.symm h, L.t1, hq.symm]
    · rw [L.tr_ne he]
      have := h0 e
      tauto

theorem cnt_other {q : V} {b : β} (hb1 : b ≠ D.blk e1) (hb2 : b ≠ D.blk e2) :
    (D.merge e1 e2 p).cnt b q = D.cnt b q := by
  unfold cnt
  congr 1
  ext e
  simp only [mem_filter, L.mem_E, L.blk_other hb1]
  by_cases he : e = e1
  · subst he
    simp [hb1.symm]
  · rw [L.tr_ne he]
    constructor
    · tauto
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨?_, h1⟩, h2, h3, hb2⟩
      rintro rfl
      exact hb2 h3.symm

/-- **Lemma 4 (one merge).** -/
theorem sol {R : Finset V} {a b : Col} {phi : V → Col} (hsymm : ∀ t u, Adj t u → Adj u t)
    (hR : t ∉ R) (h : (D.merge e1 e2 p).Sol Adj (U.erase t) R a b phi) :
    ∃ c, D.Sol Adj U R a b (Function.update phi t c) := by
  have h1 := h.bl e1 L.e1_mem
  rw [L.blk_iff.2 (Or.inl rfl), L.S_merged] at h1
  obtain ⟨c, h2, h3, h4, h5⟩ := exists_free_of_sum _ _ _ h1
  have hne : ∀ u ∈ U, u ≠ t → u ∈ U.erase t := fun u hu h => mem_erase.2 ⟨h, hu⟩
  have hadj : ∀ u ∈ U, Adj t u → c ≠ phi u := fun u hu htu => by rw [L.only u hu htu]; exact h3
  have hRn : ∀ r ∈ R, r ≠ t := fun r hr h => hR (h ▸ hr)
  refine ⟨c, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu
    by_cases hut : u = t
    · subst hut; rwa [Function.update_self]
    · rw [Function.update_of_ne hut]; exact h.ne0 u (hne u hu hut)
  · intro u hu v hv huv
    by_cases hut : u = t
    · subst hut
      by_cases hvt : v = u
      · subst hvt
        exact absurd (L.only v hv huv) L.hpt.symm
      · rw [Function.update_self, Function.update_of_ne hvt]
        exact hadj v hv huv
    · by_cases hvt : v = t
      · subst hvt
        rw [Function.update_self, Function.update_of_ne hut]
        exact (hadj u hu (hsymm _ _ huv)).symm
      · rw [Function.update_of_ne hut, Function.update_of_ne hvt]
        exact h.prop u (hne u hu hut) v (hne v hv hvt) huv
  · intro e he
    by_cases hb1 : D.blk e = D.blk e1
    · rw [hb1, L.S_split]; exact h4
    · by_cases hb2 : D.blk e = D.blk e2
      · rw [hb2, L.swap.S_split]; exact h5
      · rw [L.S_other hb1 hb2]
        have h6 : e ∈ (D.merge e1 e2 p).E := L.mem_E.2 ⟨by rintro rfl; exact hb2 rfl, he⟩
        have := h.bl e h6
        rwa [(L.blk_other hb1).2 ⟨rfl, hb2⟩] at this
  · intro r hr
    rw [Function.update_of_ne (hRn r hr)]
    exact h.root r hr
  · have : (R.filter fun r => Function.update phi t c r = a) = R.filter fun r => phi r = a :=
      filter_congr fun r hr => by rw [Function.update_of_ne (hRn r hr)]
    rw [this]
    exact h.even

end Leaf
end Occ
end RightAngle
