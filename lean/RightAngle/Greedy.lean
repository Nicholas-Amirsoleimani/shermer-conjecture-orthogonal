module

public import RightAngle.Colour

/-! # Colouring the tracks one after another (section 3, Lemma 1)

`Occ` is a finite set `E` of entries (exits); every entry lies on a track `tr e` and in a block
`blk e`. -/

@[expose] public section

open Finset Classical

noncomputable section

namespace RightAngle

structure Occ (V ι β : Type*) where
  E : Finset ι
  tr : ι → V
  blk : ι → β

/-- What is asked of a block: `sum`: the colours of its support do not add up to 0 (alpha);
`uni a`: among the tracks with both ends in the block some colour other than `a` occurs exactly
once (beta); `skip`: nothing. -/
inductive Kind
  | sum
  | uni (a : Col)
  | skip

namespace Occ
variable {V ι β : Type*} (D : Occ V ι β)

/-- The entries on the track `t`. -/
def ends (t : V) : Finset ι := D.E.filter fun e => D.tr e = t

/-- How often `t` occurs in the block `b`. -/
def cnt (b : β) (t : V) : ℕ := (D.E.filter fun e => D.tr e = t ∧ D.blk e = b).card

/-- The tracks which occur an odd number of times in `b`. -/
def supp (b : β) : Finset V := (D.E.image D.tr).filter fun t => Odd (D.cnt b t)

/-- The tracks which occur twice in `b`. -/
def dbl (b : β) : Finset V := (D.E.image D.tr).filter fun t => D.cnt b t = 2

/-- The sum of the colours in the block `b`. -/
def S (phi : V → Col) (b : β) : Col := ∑ e ∈ D.E.filter (fun e => D.blk e = b), phi (D.tr e)

theorem S_eq (phi : V → Col) (b : β) : D.S phi b = ∑ t ∈ D.supp b, phi t := by
  unfold S supp
  rw [← Finset.sum_fiberwise_of_maps_to (t := D.E.image D.tr) (g := D.tr)
    (fun e he => mem_image_of_mem _ (mem_filter.1 he).1), Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← col_nsmul, Finset.filter_filter]
  rw [Finset.sum_congr rfl (g := fun _ => phi t)]
  · rw [Finset.sum_const]
    congr 1
    unfold cnt
    congr 1
    ext e
    simp only [mem_filter]
    tauto
  · intro e he
    rw [(mem_filter.1 he).2.2]

theorem mem_ends {t : V} {e : ι} : e ∈ D.ends t ↔ e ∈ D.E ∧ D.tr e = t := by
  simp [ends]

theorem cnt_pos {b : β} {t : V} : 0 < D.cnt b t ↔ ∃ e ∈ D.E, D.tr e = t ∧ D.blk e = b := by
  unfold cnt
  rw [Finset.card_pos]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, by simpa using he⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, by simp [he, h]⟩

theorem mem_supp {b : β} {t : V} : t ∈ D.supp b ↔ Odd (D.cnt b t) := by
  unfold supp
  rw [mem_filter, and_iff_right_iff_imp]
  intro h
  obtain ⟨e, he, h1, _⟩ := D.cnt_pos.1 h.pos
  exact mem_image.2 ⟨e, he, h1⟩

theorem mem_dbl {b : β} {t : V} : t ∈ D.dbl b ↔ D.cnt b t = 2 := by
  unfold dbl
  rw [mem_filter, and_iff_right_iff_imp]
  intro h
  obtain ⟨e, he, h1, _⟩ := D.cnt_pos.1 (by omega : 0 < D.cnt b t)
  exact mem_image.2 ⟨e, he, h1⟩

theorem exists_of_mem_supp {b : β} {t : V} (h : t ∈ D.supp b) :
    ∃ e ∈ D.E, D.tr e = t ∧ D.blk e = b := D.cnt_pos.1 (D.mem_supp.1 h).pos

theorem exists_of_mem_dbl {b : β} {t : V} (h : t ∈ D.dbl b) :
    ∃ e ∈ D.E, D.tr e = t ∧ D.blk e = b := D.cnt_pos.1 (by rw [D.mem_dbl.1 h]; norm_num)

/-- The condition of the block `b` on the coloured set `Z`. -/
def BC (k : Kind) (Z : Finset V) (phi : V → Col) (b : β) : Prop :=
  match k with
  | .sum => (D.supp b).Nonempty → D.supp b ⊆ Z → ∑ t ∈ D.supp b, phi t ≠ 0
  | .uni a => (D.dbl b ∩ Z).Nonempty →
      ∃ c, c ≠ a ∧ ((D.dbl b ∩ Z).filter fun t => phi t = c).card = 1
  | .skip => True

/-- `phi` is good for the set `Z` of tracks. -/
structure GoodOn (Adj : V → V → Prop) (k : β → Kind) (Z : Finset V) (phi : V → Col) : Prop where
  ne0 : ∀ t ∈ Z, phi t ≠ 0
  prop : ∀ t ∈ Z, ∀ u ∈ Z, Adj t u → phi t ≠ phi u
  bc : ∀ b, D.BC (k b) Z phi b

/-- Does the block `b` ask something of `t` when `t` is the last track of `Z`? -/
def Asks (k : Kind) (Z : Finset V) (t : V) (b : β) : Prop :=
  match k with
  | .sum => t ∈ D.supp b ∧ D.supp b ⊆ Z
  | .uni _ => t ∈ D.dbl b
  | .skip => False

/-- The blocks which ask something of `t`. -/
def rel (k : β → Kind) (Z : Finset V) (t : V) : Finset β :=
  ((D.ends t).image D.blk).filter fun b => D.Asks (k b) Z t b

theorem rel_card_le (k : β → Kind) (Z : Finset V) (t : V) :
    (D.rel k Z t).card ≤ (D.ends t).card :=
  (card_filter_le _ _).trans card_image_le

theorem mem_rel {k : β → Kind} {Z : Finset V} {t : V} {b : β} :
    b ∈ D.rel k Z t ↔ D.Asks (k b) Z t b := by
  unfold rel
  rw [mem_filter, and_iff_right_iff_imp]
  intro h
  have : t ∈ D.supp b ∨ t ∈ D.dbl b := by
    cases hk : k b with
    | sum => rw [hk] at h; exact Or.inl h.1
    | uni a => rw [hk] at h; exact Or.inr h
    | skip => rw [hk] at h; exact h.elim
  have : ∃ e ∈ D.E, D.tr e = t ∧ D.blk e = b := by
    rcases this with h | h
    · exact D.exists_of_mem_supp h
    · exact D.exists_of_mem_dbl h
  obtain ⟨e, he, h1, h2⟩ := this
  exact mem_image.2 ⟨e, D.mem_ends.2 ⟨he, h1⟩, h2⟩

theorem BC_free {k : Kind} {Z : Finset V} {phi : V → Col} {b : β} {t : V}
    (h : D.BC k (Z.erase t) phi b) (hr : ¬ D.Asks k Z t b) (c : Col) :
    D.BC k Z (Function.update phi t c) b := by
  cases k with
  | sum =>
    intro hne hsub
    have ht : t ∉ D.supp b := fun ht => hr ⟨ht, hsub⟩
    have := h hne (subset_erase.2 ⟨hsub, ht⟩)
    rwa [Finset.sum_congr rfl fun u hu => ?_]
    rw [Function.update_of_ne]
    rintro rfl
    exact ht hu
  | uni a =>
    intro hne
    have ht : t ∉ D.dbl b := hr
    have hEq : D.dbl b ∩ Z = D.dbl b ∩ Z.erase t := by
      ext u
      simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => ht (h ▸ h1), h2⟩
      · rintro ⟨h1, _, h2⟩
        exact ⟨h1, h2⟩
    rw [hEq] at hne
    obtain ⟨c', hc', h1⟩ := h hne
    refine ⟨c', hc', ?_⟩
    rw [hEq, ← h1]
    congr 1
    refine filter_congr fun u hu => ?_
    rw [Function.update_of_ne]
    rintro rfl
    exact ht (mem_inter.1 hu).1
  | skip => trivial

theorem BC_forb {k : Kind} {Z : Finset V} {phi : V → Col} {b : β} {t : V} (htZ : t ∈ Z)
    (h : D.BC k (Z.erase t) phi b) :
    ∃ c0, ∀ c, c ≠ c0 → D.BC k Z (Function.update phi t c) b := by
  by_cases hr : D.Asks k Z t b
  swap
  · exact ⟨0, fun c _ => D.BC_free h hr c⟩
  cases k with
  | sum =>
    refine ⟨∑ u ∈ (D.supp b).erase t, phi u, fun c hc _ _ => ?_⟩
    rw [← Finset.add_sum_erase _ _ hr.1, Function.update_self, col_add_ne_zero]
    rw [Finset.sum_congr rfl fun u hu => ?_]
    · exact hc
    · rw [Function.update_of_ne (ne_of_mem_erase hu)]
  | uni a =>
    have ht : t ∈ D.dbl b := hr
    by_cases hne : (D.dbl b ∩ Z.erase t).Nonempty
    · obtain ⟨c', hc', h1⟩ := h hne
      refine ⟨c', fun c hc _ => ⟨c', hc', ?_⟩⟩
      rw [← h1]
      congr 1
      ext u
      simp only [mem_filter, mem_inter, mem_erase]
      by_cases hu : u = t
      · subst hu
        simp [hc]
      · simp [hu]
    · refine ⟨a, fun c hc _ => ⟨c, hc, ?_⟩⟩
      rw [card_eq_one]
      refine ⟨t, ?_⟩
      ext u
      simp only [mem_filter, mem_inter, mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩
        by_contra hu
        exact hne ⟨u, mem_inter.2 ⟨h1, mem_erase.2 ⟨hu, h2⟩⟩⟩
      · rintro rfl
        exact ⟨⟨ht, htZ⟩, by simp⟩
  | skip => exact hr.elim

/-- **Lemma 1.** With `X` for further forbidden colours. -/
theorem step {Adj : V → V → Prop} (hsymm : ∀ t u, Adj t u → Adj u t) (hirr : ∀ t, ¬ Adj t t)
    {k : β → Kind} {Z : Finset V} {phi : V → Col} {t : V} (htZ : t ∈ Z) (X : Finset Col)
    (h : D.GoodOn Adj k (Z.erase t) phi)
    (hk : (Z.filter (Adj t)).card + (D.rel k Z t).card + X.card ≤ 2) :
    ∃ c, c ∉ X ∧ D.GoodOn Adj k Z (Function.update phi t c) := by
  choose f hf using fun b => D.BC_forb htZ (h.bc b)
  obtain ⟨c, hc⟩ := exists_free
    (insert 0 ((Z.filter (Adj t)).image phi ∪ (D.rel k Z t).image f ∪ X)) (by
      refine (card_insert_le _ _).trans ?_
      have h1 := card_union_le ((Z.filter (Adj t)).image phi ∪ (D.rel k Z t).image f) X
      have h2 := card_union_le ((Z.filter (Adj t)).image phi) ((D.rel k Z t).image f)
      have h3 : ((Z.filter (Adj t)).image phi).card ≤ _ := card_image_le
      have h4 : ((D.rel k Z t).image f).card ≤ _ := card_image_le
      omega)
  simp only [mem_insert, mem_union, not_or, mem_image, not_exists, not_and, mem_filter] at hc
  obtain ⟨hc0, ⟨hc1, hc2⟩, hc3⟩ := hc
  refine ⟨c, hc3, ⟨?_, ?_, ?_⟩⟩
  · intro u hu
    by_cases hut : u = t
    · subst hut; simpa using hc0
    · rw [Function.update_of_ne hut]
      exact h.ne0 u (mem_erase.2 ⟨hut, hu⟩)
  · intro u hu v hv huv
    by_cases hut : u = t
    · subst hut
      have hvu : v ≠ u := by rintro rfl; exact hirr _ huv
      rw [Function.update_self, Function.update_of_ne hvu]
      exact fun h => hc1 v ⟨hv, huv⟩ h.symm
    · by_cases hvt : v = t
      · subst hvt
        rw [Function.update_self, Function.update_of_ne hut]
        exact fun h => hc1 u ⟨hu, hsymm _ _ huv⟩ h
      · rw [Function.update_of_ne hut, Function.update_of_ne hvt]
        exact h.prop u (mem_erase.2 ⟨hut, hu⟩) v (mem_erase.2 ⟨hvt, hv⟩) huv
  · intro b
    by_cases hb : b ∈ D.rel k Z t
    · exact hf b c fun h => hc2 b hb h.symm
    · exact D.BC_free (h.bc b) (fun h => hb (D.mem_rel.2 h)) c

theorem goodOn_empty (Adj : V → V → Prop) (k : β → Kind) (phi : V → Col) :
    D.GoodOn Adj k ∅ phi := by
  refine ⟨by simp, by simp, fun b => ?_⟩
  cases k b with
  | sum => exact fun h1 h2 => absurd (subset_empty.1 h2) h1.ne_empty
  | uni a => simp [BC]
  | skip => trivial

/-- Greedy colouring from a coloured set `U` up to `T`. -/
theorem greedy {Adj : V → V → Prop} (hsymm : ∀ t u, Adj t u → Adj u t) (hirr : ∀ t, ¬ Adj t t)
    {k : β → Kind} {U T : Finset V} {phi : V → Col} (hUT : U ⊆ T) (h : D.GoodOn Adj k U phi)
    (hk : ∀ Z, U ⊆ Z → Z ⊆ T → Z ≠ U → ∃ t ∈ Z, t ∉ U ∧
      (Z.filter (Adj t)).card + (D.rel k Z t).card ≤ 2) :
    ∃ psi, D.GoodOn Adj k T psi ∧ ∀ t ∈ U, psi t = phi t := by
  suffices H : ∀ Z, U ⊆ Z → Z ⊆ T → ∃ psi, D.GoodOn Adj k Z psi ∧ ∀ t ∈ U, psi t = phi t from
    H T hUT Subset.rfl
  intro Z
  induction Z using Finset.strongInduction with
  | H Z ih =>
    intro hUZ hZT
    by_cases hZ : Z = U
    · subst hZ; exact ⟨phi, h, fun _ _ => rfl⟩
    obtain ⟨t, htZ, htU, ht⟩ := hk Z hUZ hZT hZ
    obtain ⟨psi, h1, h2⟩ := ih (Z.erase t) (erase_ssubset htZ)
      (subset_erase.2 ⟨hUZ, htU⟩) ((erase_subset _ _).trans hZT)
    obtain ⟨c, _, h3⟩ := D.step hsymm hirr htZ ∅ h1 (by simpa using ht)
    refine ⟨_, h3, fun u hu => ?_⟩
    rw [Function.update_of_ne, h2 u hu]
    rintro rfl
    exact htU hu

end Occ
end RightAngle
