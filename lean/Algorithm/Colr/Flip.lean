module

public import RightAngle.Extend

/-!
# The flip: the four tracks of a tree region without roots and arms

`S` is a system of tracks with a stuck set `U` of four tracks and all names of section 6.1 (`Conf`).
The base coloring `φ` is good for all blocks but the block `P1 = blk p`.  If `P1` is not good either,
some track `r` that crosses `s` has the color `cA`.  It gets the color `cB`, the tracks which are joined
to `U` without `r` (`Around`) keep their colors, and the rest is colored again.  Then `P1` is good, and
at most one other block `b1` is bad (`RightAngle.Conf.flip`).

* `Around S U r`: the tracks joined to `U` by crossings of tracks other than `r`.
* `kF S blk P1 b1`: what is asked in the second round: nothing in `P1`, in `b1` and in the blocks
  with empty support, else a sum that is not 0.
* `onceS D φ b`: the first color that only one double of `b` has.
* `Fb D b1 φ t`: the colors that `t` must not get, so that this color stays the color of one double only.

The proof has six steps.  (S1) The tracks around `U` have as many crossings as a tree.  So (S2) `r`
crosses only `s` there, and (S3) the new color of `r` is good, if nothing is asked in the block `b1` of its
exit.  (S4) If the tracks of a set outside all have three conditions, they have exactly three, and `r` has
no exit.  So the refill gets through if `r` has an exit (S5), and else if nothing is asked in some block
`b1` (S6): two different stuck sets would have too many conditions together.
-/

@[expose] public section

open Finset Classical RightAngle

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr

variable {V ι β : Type*}

/-- Two tracks cross, and neither of them is `r`. -/
def AdjOff (S : Sys V ι) (r x y : V) : Prop := S.Adj x y ∧ x ≠ r ∧ y ≠ r

/-- The tracks other than `r` which are joined to `U` by crossings of tracks other than `r`. -/
def Around (S : Sys V ι) (U : Finset V) (r : V) : Finset V :=
  S.T.filter fun t => t ≠ r ∧ ∃ u ∈ U, Relation.EqvGen (AdjOff S r) u t

/-- What is asked in the second round. -/
def kF (S : Sys V ι) (blk : ι → β) (P1 b1 b : β) : Kind :=
  if b = P1 ∨ b = b1 ∨ (S.occ blk).supp b = ∅ then .skip else .sum

/-- The first color that exactly one double of the block `b` has. -/
def onceS (D : Occ V ι β) (φ : V → Col) (b : β) : Option Col :=
  ([cA, cB, cZ] : List Col).find? fun c => decide (((D.dbl b).filter fun t => φ t = c).card = 1)

/-- The colors forbidden for `t`: with them `t` would get or lose the color `onceS D φ b` of its block
`b`, where `b ≠ b1` is a block with empty support that contains both ends of `t`. -/
def Fb (D : Occ V ι β) (b1 : β) (φ : V → Col) (t : V) : Finset Col :=
  ({cA, cB, cZ} : Finset Col).filter fun c => ∃ b, b ≠ b1 ∧ D.supp b = ∅ ∧ t ∈ D.dbl b ∧
    ¬ (some c = onceS D φ b ↔ some (φ t) = onceS D φ b)

/-- The refill from `Ks` up to all tracks never gets stuck. -/
def Refill (S : Sys V ι) (blk : ι → β) (P1 b1 : β) (φ : V → Col) (Ks : Finset V) : Prop :=
  ∀ Y, Ks ⊆ Y → Y ⊆ S.T → Y ≠ Ks → ∃ t ∈ Y, t ∉ Ks ∧ (Y.filter (S.Adj t)).card +
    ((S.occ blk).rel (kF S blk P1 b1) Y t).card + (Fb (S.occ blk) b1 φ t).card ≤ 2

namespace Flip
variable {S : Sys V ι} {blk : ι → β} {U : Finset V} {s r : V} {φ : V → Col} {P1 b1 : β}

/-! ### Colors -/

theorem mem_three {c : Col} (h : c ≠ 0) : c ∈ ({cA, cB, cZ} : Finset Col) := by
  revert c; decide

theorem ne_zero_of_mem {c : Col} (h : c ∈ ({cA, cB, cZ} : Finset Col)) : c ≠ 0 := by
  revert c; decide

theorem card_three : ({cA, cB, cZ} : Finset Col).card = 3 := by decide

/-! ### Degrees -/

theorem dg_insert_self (Y : Finset V) (t : V) : S.dg (insert t Y) t = S.dg Y t := by
  unfold Sys.dg
  congr 1
  ext x
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | h, h2⟩
    · exact absurd h2 (S.irrefl _)
    · exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨Or.inr h, h2⟩

theorem dg_insert {Y : Finset V} {t : V} (ht : t ∉ Y) (x : V) :
    S.dg (insert t Y) x = S.dg Y x + if S.Adj x t then 1 else 0 := by
  unfold Sys.dg
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem fun h' => ht (mem_filter.1 h').1]
  · rfl

theorem sum_dg_insert {Y : Finset V} {t : V} (ht : t ∉ Y) :
    ∑ x ∈ insert t Y, S.dg (insert t Y) x = ∑ x ∈ Y, S.dg Y x + 2 * S.dg Y t := by
  have h1 : ∑ x ∈ Y, (if S.Adj x t then 1 else 0) = S.dg Y t := by
    unfold Sys.dg
    rw [card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : S.Adj x t ↔ S.Adj t x := ⟨S.symm _ _, S.symm _ _⟩
    simp only [this]
  have h2 : ∑ x ∈ Y, S.dg (insert t Y) x = ∑ x ∈ Y, S.dg Y x + S.dg Y t := by
    rw [← h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => dg_insert ht x
  rw [Finset.sum_insert ht, dg_insert_self, h2]
  ring

/-- Equal degrees in a set and in a larger one: there is no neighbor in the difference. -/
theorem not_adj_of_dg_le {Y Z : Finset V} (h : Y ⊆ Z) {t x : V} (hd : S.dg Z t ≤ S.dg Y t) (hx : x ∈ Z)
    (hxY : x ∉ Y) : ¬ S.Adj t x := by
  intro hA
  have h1 : Y.filter (S.Adj t) = Z.filter (S.Adj t) :=
    eq_of_subset_of_card_le (filter_subset_filter _ h) hd
  have h2 : x ∈ Z.filter (S.Adj t) := mem_filter.2 ⟨hx, hA⟩
  rw [← h1] at h2
  exact hxY (mem_filter.1 h2).1

/-- Tracks without a crossing with `t` do not count for the degree of `t`. -/
theorem dg_le_of {Y Z : Finset V} {t : V} (h : ∀ x ∈ Y, S.Adj t x → x ∈ Z) : S.dg Y t ≤ S.dg Z t :=
  card_le_card fun x hx => mem_filter.2 ⟨h x (mem_filter.1 hx).1 (mem_filter.1 hx).2, (mem_filter.1 hx).2⟩

/-! ### The tracks around `U` -/

theorem mem_around {t : V} : t ∈ Around S U r ↔
    t ∈ S.T ∧ t ≠ r ∧ ∃ u ∈ U, Relation.EqvGen (AdjOff S r) u t := mem_filter

theorem sub_around (hU : U ⊆ S.T) (hr : r ∉ U) : U ⊆ Around S U r := fun u hu =>
  mem_around.2 ⟨hU hu, fun h => hr (h ▸ hu), u, hu, .refl u⟩

theorem around_sub : Around S U r ⊆ S.T := filter_subset _ _

theorem notMem_around : r ∉ Around S U r := fun h => (mem_around.1 h).2.1 rfl

theorem around_adj {x y : V} (hx : x ∈ Around S U r) (h : S.Adj x y) (hy : y ≠ r) :
    y ∈ Around S U r := by
  obtain ⟨_, h2, u, hu, h3⟩ := mem_around.1 hx
  exact mem_around.2 ⟨S.adj_mem _ _ (S.symm _ _ h), hy, u, hu, h3.trans _ _ _ (.rel _ _ ⟨h, h2, hy⟩)⟩

theorem around_conn {Y : Finset V} (hUY : U ⊆ Y) (hY : Y ⊆ Around S U r) (hne : Y ≠ Around S U r) :
    ∃ y ∈ Y, ∃ t ∈ Around S U r, t ∉ Y ∧ S.Adj y t := by
  by_contra hc
  push Not at hc
  refine hne (Subset.antisymm hY fun t ht => ?_)
  obtain ⟨_, _, u, hu, h⟩ := mem_around.1 ht
  have key : ∀ x y, Relation.EqvGen (AdjOff S r) x y → (x ∈ Y ↔ y ∈ Y) := by
    intro x y h
    induction h with
    | rel x y h =>
      constructor
      · intro hx
        by_contra hy
        exact hc x hx y (around_adj (hY hx) h.1 h.2.2) hy h.1
      · intro hy
        by_contra hx
        exact hc y hy x (around_adj (hY hy) (S.symm _ _ h.1) h.2.1) hx (S.symm _ _ h.1)
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h1 h2 => exact h1.trans h2
  exact (key u t h).1 (hUY hu)

/-- (S1) The tracks around `U` have as many crossings as a tree. -/
theorem around_dense (hT : S.Tight U) (hr : r ∉ U) :
    2 * (Around S U r).card ≤ ∑ t ∈ Around S U r, S.dg (Around S U r) t + 2 := by
  obtain ⟨Y, hY, hmax⟩ := exists_max_image
    ((Around S U r).powerset.filter fun Y => U ⊆ Y ∧ 2 * Y.card ≤ ∑ t ∈ Y, S.dg Y t + 2) card
    ⟨U, mem_filter.2 ⟨mem_powerset.2 (sub_around hT.sub hr), Subset.rfl, hT.sum_dg.ge⟩⟩
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hY
  rw [mem_powerset] at h1
  by_cases hYA : Y = Around S U r
  · rwa [hYA] at h3
  exfalso
  obtain ⟨y, hy, t, ht, htY, hyt⟩ := around_conn h2 h1 hYA
  have h4 := sum_dg_insert (S := S) htY
  have h5 : 0 < S.dg Y t := card_pos.2 ⟨y, mem_filter.2 ⟨hy, S.symm _ _ hyt⟩⟩
  have h6 := card_insert_of_notMem htY
  have h7 := hmax (insert t Y) (mem_filter.2 ⟨mem_powerset.2 (insert_subset ht h1),
    h2.trans (subset_insert _ _), by omega⟩)
  omega

/-! ### The track `r` -/

/-- What is used of `U`, `s` and `r`. -/
structure RData (S : Sys V ι) (U : Finset V) (s r : V) : Prop where
  tight : S.Tight U
  w3 : ∀ t ∈ U, S.w U t = 3
  hs : s ∈ U
  hr : r ∈ S.T
  hrU : r ∉ U
  adj : S.Adj s r
  cl : S.cl r s
  fwU : ∀ t u, S.fw t u → t ∈ U

namespace RData
variable (H : RData S U s r)
include H

theorem sub : U ⊆ Around S U r := sub_around H.tight.sub H.hrU

theorem s_mem : s ∈ Around S U r := H.sub H.hs

theorem insert_sub : insert r (Around S U r) ⊆ S.T := insert_subset H.hr around_sub

/-- (S2) Around `U` the track `r` crosses only `s`. -/
theorem only {t : V} (ht : t ∈ Around S U r) (h : S.Adj r t) : t = s := by
  have h1 := around_dense H.tight H.hrU
  have h2 := sum_dg_insert (S := S) (notMem_around (S := S) (U := U) (r := r))
  have h3 := S.sum_dg_le H.insert_sub (insert_nonempty _ _)
  rw [card_insert_of_notMem notMem_around] at h3
  have h4 : S.dg (Around S U r) r ≤ 1 := by omega
  exact card_le_one.1 h4 t (mem_filter.2 ⟨ht, h⟩) s (mem_filter.2 ⟨H.s_mem, S.symm _ _ H.adj⟩)

theorem o_le : S.o r ≤ 1 := by
  have h1 := S.ends r H.hr
  have h2 : 0 < (S.T.filter (S.cl r)).card :=
    card_pos.2 ⟨s, mem_filter.2 ⟨H.tight.sub H.hs, H.cl⟩⟩
  unfold Sys.o
  omega

/-- A track outside crosses no track around `U`. -/
theorem not_adj {t x : V} (ht : t ∈ S.T \ insert r (Around S U r)) (hx : x ∈ Around S U r) :
    ¬ S.Adj t x := by
  intro h
  rw [mem_sdiff, mem_insert, not_or] at ht
  exact ht.2.2 (around_adj hx (S.symm _ _ h) ht.2.1)

/-- (S4) Outside, a set whose tracks all have 3 conditions (with `r`) has not more, and `r` has no exit. -/
theorem full {Z : Finset V} (hZ : Z ⊆ S.T \ insert r (Around S U r)) (hne : Z.Nonempty)
    (h3 : ∀ t ∈ Z, 3 ≤ S.dg (insert r Z) t + S.o t) :
    S.dg Z r = 1 ∧ S.o r = 0 ∧ ∀ t ∈ Z, S.dg (insert r Z) t + S.o t = 3 := by
  have hZT : Z ⊆ S.T := hZ.trans sdiff_subset
  have hrZ : r ∉ Z := fun h => (mem_sdiff.1 (hZ h)).2 (mem_insert_self _ _)
  have hUZ : ∀ t ∈ U, t ∉ Z := fun t ht h =>
    (mem_sdiff.1 (hZ h)).2 (mem_insert_of_mem (H.sub ht))
  have hdis : Disjoint U (insert r Z) := by
    rw [Finset.disjoint_left]
    intro t ht h
    rcases mem_insert.1 h with rfl | h
    · exact H.hrU ht
    · exact hUZ t ht h
  have k1 := S.sum_w_le' (U := U ∪ insert r Z)
    (union_subset H.tight.sub (insert_subset H.hr hZT)) (H.tight.ne.mono subset_union_left)
  rw [Finset.sum_union hdis, card_union_of_disjoint hdis, Finset.sum_insert hrZ,
    card_insert_of_notMem hrZ] at k1
  have k2 : ∑ t ∈ U, 3 < ∑ t ∈ U, S.w (U ∪ insert r Z) t := by
    refine Finset.sum_lt_sum (fun t ht => ?_) ⟨s, H.hs, ?_⟩
    · rw [← H.w3 t ht]
      exact Nat.add_le_add_right (S.dg_mono subset_union_left t) _
    · rw [← H.w3 s H.hs]
      refine Nat.add_lt_add_right (lt_of_lt_of_le ?_ (S.dg_mono (U := insert r U) ?_ s)) _
      · rw [dg_insert H.hrU]
        simp [H.adj]
      · exact insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left
  have k3 : S.dg Z r + 1 ≤ S.dg (U ∪ insert r Z) r := by
    have h1 := dg_insert (S := S) (hUZ s H.hs) r
    have h2 : S.dg (insert s Z) r ≤ S.dg (U ∪ insert r Z) r := S.dg_mono
      (insert_subset (mem_union_left _ H.hs) ((subset_insert _ _).trans subset_union_right)) r
    simp only [S.symm _ _ H.adj, ite_true] at h1
    omega
  have k4 : ∑ t ∈ Z, (S.dg (insert r Z) t + S.o t) ≤ ∑ t ∈ Z, S.w (U ∪ insert r Z) t :=
    Finset.sum_le_sum fun t _ => Nat.add_le_add_right (S.dg_mono subset_union_right t) _
  have k5 : ∑ t ∈ Z, 3 ≤ ∑ t ∈ Z, (S.dg (insert r Z) t + S.o t) := Finset.sum_le_sum h3
  have k6 : S.w (U ∪ insert r Z) r = S.dg (U ∪ insert r Z) r + S.o r := rfl
  rw [Finset.sum_const, smul_eq_mul] at k2 k5
  have k7 : S.dg Z r ≠ 0 := by
    intro h0
    obtain ⟨t, ht, h1⟩ := S.exists_w_le hZT hne fun t ht u _ h => hUZ t (H.fwU t u h) ht
    have h2 := h3 t ht
    have h4 : ¬ S.Adj t r := fun h => by
      have : t ∈ Z.filter (S.Adj r) := mem_filter.2 ⟨ht, S.symm _ _ h⟩
      rw [card_eq_zero.1 h0] at this
      simp at this
    rw [dg_insert hrZ] at h2
    simp only [h4, ite_false] at h2
    unfold Sys.w at h1
    omega
  refine ⟨by omega, by omega, fun t ht => ?_⟩
  by_contra hc
  have : ∑ t ∈ Z, 3 < ∑ t ∈ Z, (S.dg (insert r Z) t + S.o t) :=
    Finset.sum_lt_sum h3 ⟨t, ht, lt_of_le_of_ne (h3 t ht) (Ne.symm hc)⟩
  rw [Finset.sum_const, smul_eq_mul] at this
  omega

end RData

/-! ### Blocks with empty support -/

/-- If both ends of `t` lie in `b`, all its ends do. -/
theorem blk_of_dbl {D : Occ V ι β} {t : V} {b : β} (h2 : (D.ends t).card ≤ 2) (h : t ∈ D.dbl b) {e : ι}
    (he : e ∈ D.E) (ht : D.tr e = t) : D.blk e = b := by
  have h1 : (D.E.filter fun e => D.tr e = t ∧ D.blk e = b) = D.ends t := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (h2.trans (D.mem_dbl.1 h).ge)
    exact D.mem_ends.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.1⟩
  have h3 : e ∈ D.E.filter fun e => D.tr e = t ∧ D.blk e = b := by
    rw [h1]; exact D.mem_ends.2 ⟨he, ht⟩
  exact (mem_filter.1 h3).2.2

/-- A double has two ends. -/
theorem two_le_o {t : V} {b : β} (h : t ∈ (S.occ blk).dbl b) : 2 ≤ S.o t := by
  rw [← (S.occ blk).mem_dbl.1 h]
  exact card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.1⟩

/-- The conditions of the blocks and the forbidden colors together are not more than the ends. -/
theorem rel_add_fb {t : V} (ht : φ t ≠ 0) (W : Finset V) :
    ((S.occ blk).rel (kF S blk P1 b1) W t).card + (Fb (S.occ blk) b1 φ t).card ≤ S.o t := by
  rcases (Fb (S.occ blk) b1 φ t).eq_empty_or_nonempty with h | ⟨c, hc⟩
  · rw [h, card_empty, add_zero]
    exact (S.occ blk).rel_card_le _ W t
  · obtain ⟨b, _, h2, h3, _⟩ := (mem_filter.1 hc).2
    have h6 : (S.occ blk).rel (kF S blk P1 b1) W t = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hx' := (S.occ blk).mem_rel.1 hx
      unfold kF at hx'
      split_ifs at hx' with h
      · exact hx'
      · obtain ⟨e, he, h7, h8⟩ := (S.occ blk).exists_of_mem_supp hx'.1
        have h9 := blk_of_dbl (S.ends_card_le blk t) h3 he h7
        exact h (Or.inr (Or.inr (by rw [← h8, h9, h2])))
    have h7 : Fb (S.occ blk) b1 φ t ⊆ ({cA, cB, cZ} : Finset Col).erase (φ t) := by
      intro x hx
      obtain ⟨h8, b', _, _, _, h9⟩ := mem_filter.1 hx
      refine mem_erase.2 ⟨?_, h8⟩
      rintro rfl
      exact h9 Iff.rfl
    have h8 := card_le_card h7
    rw [card_erase_of_mem (mem_three ht), card_three] at h8
    have h9 := two_le_o h3
    rw [h6, card_empty]
    omega

/-- If the conditions of `t` are as many as its ends, no end lies in `b1`. -/
theorem blk_ne {t : V} {W : Finset V}
    (h : S.o t ≤ ((S.occ blk).rel (kF S blk P1 b1) W t).card + (Fb (S.occ blk) b1 φ t).card) {e : ι}
    (he : e ∈ S.E) (ht : S.tr e = t) : blk e ≠ b1 := by
  rintro rfl
  rcases (Fb (S.occ blk) (blk e) φ t).eq_empty_or_nonempty with h1 | ⟨c, hc⟩
  · rw [h1, card_empty, add_zero] at h
    have h2 := (Occ.asks_all (D := S.occ blk) h he ht).1
    have h3 : kF S blk P1 (blk e) (blk e) = .skip := by
      unfold kF
      simp
    have h4 : kF S blk P1 (blk e) (blk e) = .sum := h2
    rw [h3] at h4
    cases h4
  · obtain ⟨b, h1, _, h3, _⟩ := (mem_filter.1 hc).2
    exact h1 (blk_of_dbl (S.ends_card_le blk t) h3 he ht).symm

/-! ### The refill -/

namespace RData
variable (H : RData S U s r)
include H

/-- What a stuck refill gives. -/
theorem fail (hφ : ∀ t ∈ S.T, φ t ≠ 0)
    (h : ¬ Refill S blk P1 b1 φ (insert r (Around S U r))) :
    ∃ Z ⊆ S.T \ insert r (Around S U r), Z.Nonempty ∧ (∀ t ∈ Z, 3 ≤ S.dg (insert r Z) t + S.o t) ∧
      ∃ Y, ∀ t ∈ Z, 3 ≤ S.dg (insert r Z) t +
        (((S.occ blk).rel (kF S blk P1 b1) Y t).card + (Fb (S.occ blk) b1 φ t).card) := by
  unfold Refill at h
  push Not at h
  obtain ⟨Y, h1, h2, h3, h4⟩ := h
  have h5 : ∀ t ∈ Y \ insert r (Around S U r), 3 ≤ S.dg (insert r (Y \ insert r (Around S U r))) t +
      (((S.occ blk).rel (kF S blk P1 b1) Y t).card + (Fb (S.occ blk) b1 φ t).card) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_sdiff.1 ht
    have h6 := h4 t ht1 ht2
    have h7 : S.dg Y t ≤ S.dg (insert r (Y \ insert r (Around S U r))) t := by
      refine dg_le_of fun x hx hA => ?_
      by_cases hxr : x = r
      · exact hxr ▸ mem_insert_self _ _
      refine mem_insert_of_mem (mem_sdiff.2 ⟨hx, fun h => ?_⟩)
      rcases mem_insert.1 h with h | h
      · exact hxr h
      · exact H.not_adj (mem_sdiff.2 ⟨h2 ht1, ht2⟩) h hA
    unfold Sys.dg at h7 ⊢
    omega
  refine ⟨Y \ insert r (Around S U r), sdiff_subset_sdiff h2 Subset.rfl, ?_, fun t ht => ?_, Y, h5⟩
  · rw [sdiff_nonempty]
    exact fun h => h3 (Subset.antisymm h h1)
  · exact (h5 t ht).trans (Nat.add_le_add_left
      (rel_add_fb (hφ t (h2 (mem_sdiff.1 ht).1)) Y) _)

/-- (S5) If `r` has an exit, its block can be given up. -/
theorem refill_of_exit (hφ : ∀ t ∈ S.T, φ t ≠ 0) (ho : S.o r ≠ 0) :
    Refill S blk P1 b1 φ (insert r (Around S U r)) := by
  by_contra h
  obtain ⟨Z, h1, h2, h3, _⟩ := H.fail hφ h
  exact ho (H.full h1 h2 h3).2.1

/-- (S6) If `r` has no exit, some block (or none, that is `P1`) can be given up. -/
theorem refill_of_no_exit (hφ : ∀ t ∈ S.T, φ t ≠ 0) (hP : ∃ e ∈ S.E, blk e = P1) :
    ∃ b1, (∃ e ∈ S.E, blk e = b1) ∧ Refill S blk P1 b1 φ (insert r (Around S U r)) := by
  by_cases h : Refill S blk P1 P1 φ (insert r (Around S U r))
  · exact ⟨P1, hP, h⟩
  obtain ⟨Z0, a1, a2, a3, _⟩ := H.fail hφ h
  -- some track of `Z0` has an exit
  have a4 : ∃ f ∈ Z0, S.o f ≠ 0 := by
    by_contra hc
    push Not at hc
    refine S.no_cycle (a1.trans sdiff_subset) a2 fun t ht => ?_
    have h1 := a3 t ht
    rw [hc t ht, dg_insert fun h => (mem_sdiff.1 (a1 h)).2 (mem_insert_self _ _)] at h1
    split_ifs at h1 <;> omega
  obtain ⟨f, hf, hfo⟩ := a4
  obtain ⟨e, he⟩ := card_ne_zero.1 hfo
  obtain ⟨heE, hef⟩ := mem_filter.1 he
  refine ⟨blk e, ⟨e, heE, rfl⟩, ?_⟩
  by_contra h'
  obtain ⟨Z, b1, b2, b3, Y, b4⟩ := H.fail hφ h'
  obtain ⟨c1, c2, c3⟩ := H.full b1 b2 b3
  have hfZ : f ∉ Z := fun hfZ => by
    have h1 := b4 f hfZ
    have h2 := c3 f hfZ
    exact blk_ne (blk := blk) (P1 := P1) (b1 := blk e) (φ := φ) (W := Y) (by omega) heE hef rfl
  -- the union of the two stuck sets
  have hr1 : ∀ {X : Finset V}, X ⊆ S.T \ insert r (Around S U r) → r ∉ X := fun hX h =>
    (mem_sdiff.1 (hX h)).2 (mem_insert_self _ _)
  have d0 : Z ∪ Z0 ⊆ S.T \ insert r (Around S U r) := union_subset b1 a1
  obtain ⟨d1, _, d3⟩ := H.full d0 (b2.mono subset_union_left) (by
    intro t ht
    rcases mem_union.1 ht with ht | ht
    · exact (b3 t ht).trans (Nat.add_le_add_right
        (S.dg_mono (insert_subset_insert _ subset_union_left) t) _)
    · exact (a3 t ht).trans (Nat.add_le_add_right
        (S.dg_mono (insert_subset_insert _ subset_union_right) t) _))
  have hfW : f ∈ Z0 \ Z := mem_sdiff.2 ⟨hf, hfZ⟩
  obtain ⟨t, ht, h1⟩ := S.exists_w_le (U := Z0 \ Z) (sdiff_subset.trans (a1.trans sdiff_subset))
    ⟨f, hfW⟩ fun t ht u _ h => (mem_sdiff.1 (a1 (mem_sdiff.1 ht).1)).2
      (mem_insert_of_mem (H.sub (H.fwU t u h)))
  obtain ⟨ht0, htZ⟩ := mem_sdiff.1 ht
  have h2 := d3 t (mem_union_right _ ht0)
  have h3 : S.dg (insert r (Z ∪ Z0)) t ≤ S.dg (Z0 \ Z) t := by
    refine dg_le_of fun x hx hA => ?_
    rcases mem_insert.1 hx with rfl | hx
    · exact absurd (S.symm _ _ hA) (not_adj_of_dg_le (S := S) (Y := Z) subset_union_left
        (by omega) (mem_union_right _ ht0) htZ)
    · have hxZ : x ∉ Z := fun hxZ => by
        have e1 := c3 x hxZ
        have e2 := d3 x (mem_union_left _ hxZ)
        refine not_adj_of_dg_le (S := S) (Y := insert r Z) (Z := insert r (Z ∪ Z0))
          (insert_subset_insert _ subset_union_left) (t := x) (x := t) (by omega)
          (mem_insert_of_mem (mem_union_right _ ht0)) (fun h => ?_) (S.symm _ _ hA)
        rcases mem_insert.1 h with rfl | h
        · exact hr1 a1 ht0
        · exact htZ h
      rcases mem_union.1 hx with hx | hx
      · exact absurd hx hxZ
      · exact mem_sdiff.2 ⟨hx, hxZ⟩
  unfold Sys.w at h1
  omega

end RData

/-! ### The end: from the refilled colors to good blocks -/

/-- (S3) After the change of `r` the colors are good on `r` and the tracks around `U`. -/
theorem RData.start (H : RData S U s r) (hφ : (S.occ blk).GoodOn S.Adj (fun b =>
      if b = P1 then .skip else (S.occ blk).kind0 b) S.T φ) (hs : φ s = cZ)
    (hb : ∀ e ∈ S.E, S.tr e = r → blk e = b1) :
    (S.occ blk).GoodOn S.Adj (kF S blk P1 b1) (insert r (Around S U r)) (Function.update φ r cB) := by
  have hA : ∀ {t}, t ∈ Around S U r → t ≠ r := fun h => (mem_around.1 h).2.1
  have hnr : ∀ {t}, t ∈ Around S U r → S.Adj r t → φ t ≠ cB := fun ht h => by
    rw [H.only ht h, hs]; exact cBZ.symm
  refine ⟨fun t ht => ?_, fun t ht u hu htu => ?_, fun b => ?_⟩
  · rcases mem_insert.1 ht with rfl | ht
    · rw [Function.update_self]; exact cB0
    · rw [Function.update_of_ne (hA ht)]; exact hφ.ne0 t (around_sub ht)
  · rcases mem_insert.1 ht with rfl | ht <;> rcases mem_insert.1 hu with rfl | hu
    · exact absurd htu (S.irrefl _)
    · rw [Function.update_self, Function.update_of_ne (hA hu)]
      exact (hnr hu htu).symm
    · rw [Function.update_self, Function.update_of_ne (hA ht)]
      exact hnr ht (S.symm _ _ htu)
    · rw [Function.update_of_ne (hA ht), Function.update_of_ne (hA hu)]
      exact hφ.prop t (around_sub ht) u (around_sub hu) htu
  · unfold kF
    split_ifs with h
    · trivial
    · intro hne _
      push Not at h
      have h1 : r ∉ (S.occ blk).supp b := fun hr => by
        obtain ⟨e, he, h2, h3⟩ := (S.occ blk).exists_of_mem_supp hr
        exact h.2.1 (h3.symm.trans (hb e he h2))
      have h2 := hφ.sum_ne (b := b) (by simp [h.1, Occ.kind0, hne]) hne (Occ.supp_subset S.tr_mem b)
      rw [Occ.S_eq] at h2
      have h3 : ∑ t ∈ (S.occ blk).supp b, Function.update φ r cB t = ∑ t ∈ (S.occ blk).supp b, φ t :=
        Finset.sum_congr rfl fun u hu =>
          Function.update_of_ne (ne_of_mem_of_not_mem hu h1) _ _
      rwa [h3]

/-- `onceS` finds a color if there is one, and what it finds is one. -/
theorem onceS_spec {D : Occ V ι β} {b : β} {c : Col} (hc : c ≠ 0)
    (h : ((D.dbl b).filter fun t => φ t = c).card = 1) :
    ∃ a, onceS D φ b = some a ∧ a ≠ 0 ∧ ((D.dbl b).filter fun t => φ t = a).card = 1 := by
  have h1 : (onceS D φ b).isSome := by
    unfold onceS
    rw [List.find?_isSome]
    exact ⟨c, by have := mem_three hc; simpa using this, by simpa using h⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1
  refine ⟨a, ha, ?_, ?_⟩
  · have h2 := List.mem_of_find?_eq_some ha
    exact ne_zero_of_mem (by simpa using h2)
  · have h2 := List.find?_some ha
    simpa using h2

/-- After the refill, everything but `P1` and `b1` is good in the first way that was asked. -/
theorem RData.finish (H : RData S U s r) (hφ : (S.occ blk).GoodOn S.Adj (fun b =>
      if b = P1 then .skip else (S.occ blk).kind0 b) S.T φ) {ψ : V → Col}
    (hψ : (S.occ blk).GoodOn S.Adj (kF S blk P1 b1) S.T ψ)
    (h1 : ∀ t ∈ insert r (Around S U r), ψ t = Function.update φ r cB t)
    (h2 : ∀ t ∈ S.T, t ∉ insert r (Around S U r) → ψ t ∉ Fb (S.occ blk) b1 φ t) :
    (S.occ blk).GoodOn S.Adj (fun b => if b = P1 ∨ b = b1 then .skip else (S.occ blk).kind0 b)
      S.T ψ := by
  refine ⟨hψ.ne0, hψ.prop, fun b => ?_⟩
  by_cases hb : b = P1 ∨ b = b1
  · simp only [hb, ite_true]
    trivial
  simp only [hb, ite_false]
  push Not at hb
  unfold Occ.kind0
  split_ifs with hs
  · have h3 := hψ.bc b
    have h4 : kF S blk P1 b1 b = .sum := by
      unfold kF
      simp [hb.1, hb.2, hs.ne_empty]
    rwa [h4] at h3
  · intro hne
    have h3 := hφ.bc b
    simp only [hb.1, ite_false, Occ.kind0, hs] at h3
    have h4 : (S.occ blk).dbl b ∩ S.T = (S.occ blk).dbl b := by
      refine inter_eq_left.2 fun t ht => ?_
      obtain ⟨e, he, h5, _⟩ := (S.occ blk).exists_of_mem_dbl ht
      exact h5 ▸ S.tr_mem e he
    obtain ⟨c, hc, h5⟩ := h3 hne
    rw [h4] at h5 ⊢
    obtain ⟨a, ha, ha0, h6⟩ := onceS_spec hc h5
    refine ⟨a, ha0, ?_⟩
    rw [← h6]
    congr 1
    refine filter_congr fun t ht => ?_
    have htT : t ∈ S.T := by rw [← h4] at ht; exact (mem_inter.1 ht).2
    by_cases htK : t ∈ insert r (Around S U r)
    · have htr : t ≠ r := by
        rintro rfl
        have := H.o_le
        have := two_le_o ht
        omega
      rw [h1 t htK, Function.update_of_ne htr]
    · by_contra hc
      refine h2 t htT htK (mem_filter.2 ⟨mem_three (hψ.ne0 t htT), b, hb.2,
        not_nonempty_iff_eq_empty.1 hs, ht, ?_⟩)
      rw [ha, Option.some.injEq, Option.some.injEq]
      exact hc

end Flip

/-! ### The statements for `Conf` -/

section Conf
variable {S : Sys V ι} {blk : ι → β} {U : Finset V} {s s' t1 t2 : V} {p p' : ι} {sp : Spine S blk s}

/-- The refill from the four tracks up to all tracks never gets stuck, whatever is asked. -/
theorem _root_.RightAngle.Conf.refill_U (C : Conf S blk U s s' t1 t2 p p' sp) (k : β → Kind)
    (Y : Finset V) (hUY : U ⊆ Y) (hY : Y ⊆ S.T) (hne : Y ≠ U) :
    ∃ t ∈ Y, t ∉ U ∧ (Y.filter (S.Adj t)).card + ((S.occ blk).rel k Y t).card ≤ 2 := by
  obtain ⟨t, h1, h2, h3⟩ := C.st.tight.exists_w_le hUY hY hne
  exact ⟨t, h1, h2, (S.count_le_w blk k Y t).trans h3⟩

/-- Without doubles the block `P1` consists of `p` and `p'`. -/
theorem _root_.RightAngle.Conf.only (C : Conf S blk U s s' t1 t2 p p' sp)
    (h0 : (S.occ blk).dbl (blk p) = ∅) :
    p ≠ p' ∧ ∀ x ∈ S.E, blk x = blk p ↔ x = p ∨ x = p' := by
  refine ⟨fun h => C.n1 ?_, fun x hx => ⟨fun h =>
    C.honly x hx (C.supp_P1 (Sys.tr_mem_supp h0 hx h)) h, ?_⟩⟩
  · rw [← C.hpt', ← C.hpt, h]
  · rintro (rfl | rfl)
    · rfl
    · exact C.hb.symm

/-- **`P1` with a double**: the coloring with `uni cA` in `P1` is good for all blocks. -/
theorem _root_.RightAngle.Conf.good_dbl (C : Conf S blk U s s' t1 t2 p p' sp)
    (h : ((S.occ blk).dbl (blk p)).Nonempty) {φ : V → Col}
    (hφ : (S.occ blk).GoodOn S.Adj (Conf.kind1 S blk p (.uni cA)) S.T φ)
    (hU : ∀ t ∈ U, φ t = Conf.phi0 s t2 t) {Rt : ι → ι → Prop}
    (hRt : ∀ p ∈ S.E, ∀ q ∈ S.E, p ≠ q → S.tr p = S.tr q → Rt p q) (b : β) (hb : ∃ e ∈ S.E, blk e = b) :
    (S.occ blk).GoodB Rt φ b := by
  by_cases hbp : b = blk p
  · subst hbp
    exact Occ.goodB_of_uni hφ S.tr_mem (S.ends_card_le blk) hRt (a := cA) (by simp [Conf.kind1]) h
      (C.phi_supp_P1 hU)
  · exact Occ.goodB_of_kind0 hφ S.tr_mem (S.ends_card_le blk) hRt (by simp [Conf.kind1, hbp]) hb

/-- **The base coloring** is good for all blocks but `P1`. -/
theorem _root_.RightAngle.Conf.good_base (_ : Conf S blk U s s' t1 t2 p p' sp) {x : Kind} {φ : V → Col}
    (hφ : (S.occ blk).GoodOn S.Adj (Conf.kind1 S blk p x) S.T φ) {Rt : ι → ι → Prop}
    (hRt : ∀ p ∈ S.E, ∀ q ∈ S.E, p ≠ q → S.tr p = S.tr q → Rt p q) (b : β) (hb : ∃ e ∈ S.E, blk e = b)
    (hbp : b ≠ blk p) : (S.occ blk).GoodB Rt φ b :=
  Occ.goodB_of_kind0 hφ S.tr_mem (S.ends_card_le blk) hRt (by simp [Conf.kind1, hbp]) hb

/-- **The flip.**  `P1` has no double, `φ` is the base coloring, and an odd number of the tracks that
cross `s` between `t1` and `s'` have the color `cA`.  Then there are such a track `r` and a block `b1`
with: the colors `φ` with `cB` for `r` are good on `r` and the tracks around `U`; the refill from there
never gets stuck; and every result `ψ` of the refill is good for all blocks but perhaps `b1`, and for
`P1` in any case (also if `b1 = P1`). -/
theorem _root_.RightAngle.Conf.flip (C : Conf S blk U s s' t1 t2 p p' sp)
    (h0 : (S.occ blk).dbl (blk p) = ∅) {φ : V → Col}
    (hφ : (S.occ blk).GoodOn S.Adj (Conf.kind1 S blk p .skip) S.T φ)
    (hU : ∀ t ∈ U, φ t = Conf.phi0 s t2 t)
    (hodd : ¬ Even ((Conf.R S sp s' t1).filter fun r => φ r = cA).card) :
    ∃ r ∈ S.T, r ∉ U ∧ S.Adj s r ∧ φ r = cA ∧ U ⊆ Around S U r ∧ ∃ b1, (∃ e ∈ S.E, blk e = b1) ∧
      (S.occ blk).GoodOn S.Adj (kF S blk (blk p) b1) (insert r (Around S U r)) (Function.update φ r cB) ∧
      (∀ Y, insert r (Around S U r) ⊆ Y → Y ⊆ S.T → Y ≠ insert r (Around S U r) →
        ∃ t ∈ Y, t ∉ insert r (Around S U r) ∧ (Y.filter (S.Adj t)).card +
          ((S.occ blk).rel (kF S blk (blk p) b1) Y t).card + (Fb (S.occ blk) b1 φ t).card ≤ 2) ∧
      ∀ ψ, (S.occ blk).GoodOn S.Adj (kF S blk (blk p) b1) S.T ψ →
        (∀ t ∈ insert r (Around S U r), ψ t = Function.update φ r cB t) →
        (∀ t ∈ S.T, t ∉ insert r (Around S U r) → ψ t ∉ Fb (S.occ blk) b1 φ t) →
        ∀ Rt : ι → ι → Prop, (∀ p ∈ S.E, ∀ q ∈ S.E, p ≠ q → S.tr p = S.tr q → Rt p q) →
          sp.SignRule ψ Rt → ∀ b, (∃ e ∈ S.E, blk e = b) → b = blk p ∨ b ≠ b1 →
            (S.occ blk).GoodB Rt ψ b := by
  -- the track `r`
  obtain ⟨r, hr⟩ : ((Conf.R S sp s' t1).filter fun r => φ r = cA).Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h => ?_
    rw [h] at hodd
    exact hodd (by simp)
  obtain ⟨hrR, hrA⟩ := mem_filter.1 hr
  obtain ⟨hrT, hsr, _⟩ := C.mem_R.1 hrR
  have hrU := C.R_not_U hrR
  have H : Flip.RData S U s r := by
    refine ⟨C.st.tight, C.st.w3, C.ms, hrT, hrU, hsr, ?_, fun t u h => ?_⟩
    · rcases S.adj_cl s r hsr with h | h | h
      · exact absurd (C.st.tight.cl_mem C.ms h) hrU
      · exact h
      · rcases S.fw_unique _ _ _ _ C.fw h with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact absurd (h1 ▸ C.ms') hrU
        · exact absurd h1 (Sys.adj_ne C.hss)
    · rcases S.fw_unique _ _ _ _ C.fw h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1 ▸ C.ms
      · exact h1 ▸ C.ms'
  have hφ' : (S.occ blk).GoodOn S.Adj (fun b => if b = blk p then .skip else (S.occ blk).kind0 b)
      S.T φ := hφ
  have hs : φ s = cZ := by rw [hU s C.ms]; exact C.phi_s
  -- the block `b1`
  obtain ⟨b1, hb1, hbr, hfill⟩ : ∃ b1, (∃ e ∈ S.E, blk e = b1) ∧
      (∀ e ∈ S.E, S.tr e = r → blk e = b1) ∧
      Refill S blk (blk p) b1 φ (insert r (Around S U r)) := by
    by_cases ho : S.o r = 0
    · obtain ⟨b1, h1, h2⟩ := H.refill_of_no_exit (blk := blk) hφ.ne0 ⟨p, C.hp, rfl⟩
      refine ⟨b1, h1, fun e he her => ?_, h2⟩
      have : e ∈ S.E.filter fun e => S.tr e = r := mem_filter.2 ⟨he, her⟩
      rw [card_eq_zero.1 ho] at this
      simp at this
    · obtain ⟨e, he⟩ := card_ne_zero.1 ho
      refine ⟨blk e, ⟨e, (mem_filter.1 he).1, rfl⟩, fun x hx hxr => ?_, H.refill_of_exit hφ.ne0 ho⟩
      rw [card_le_one.1 H.o_le x (mem_filter.2 ⟨hx, hxr⟩) e he]
  refine ⟨r, hrT, hrU, hsr, hrA, H.sub, b1, hb1, H.start hφ' hs hbr, hfill,
    fun ψ hψ h1 h2 Rt hRt hSR b hb hbb => ?_⟩
  by_cases hbp : b = blk p
  · subst hbp
    refine C.good_P1 h0 (fun t ht => ?_) ?_ hSR
    · rw [h1 t (mem_insert_of_mem (H.sub ht)), Function.update_of_ne (ne_of_mem_of_not_mem ht hrU),
        hU t ht]
    · have h3 : ((Conf.R S sp s' t1).filter fun x => ψ x = cA) =
          ((Conf.R S sp s' t1).filter fun x => φ x = cA).erase r := by
        ext x
        simp only [mem_filter, mem_erase]
        by_cases hxr : x = r
        · subst hxr
          rw [h1 x (mem_insert_self _ _), Function.update_self]
          simp [cAB.symm]
        · constructor
          · rintro ⟨h4, h5⟩
            rw [h1 x (mem_insert_of_mem (Flip.around_adj H.s_mem (C.mem_R.1 h4).2.1 hxr)),
              Function.update_of_ne hxr] at h5
            exact ⟨hxr, h4, h5⟩
          · rintro ⟨_, h4, h5⟩
            rw [h1 x (mem_insert_of_mem (Flip.around_adj H.s_mem (C.mem_R.1 h4).2.1 hxr)),
              Function.update_of_ne hxr]
            exact ⟨h4, h5⟩
      rw [h3, card_erase_of_mem hr]
      rw [Nat.not_even_iff_odd] at hodd
      obtain ⟨m, hm⟩ := hodd
      rw [hm]
      exact ⟨m, by omega⟩
  · have hb1' : b ≠ b1 := hbb.resolve_left hbp
    exact Occ.goodB_of_kind0 (H.finish hφ' hψ h1 h2) S.tr_mem (S.ends_card_le blk) hRt
      (by simp [hbp, hb1']) hb

end Conf

/-! ### For the use with lists -/

section Lists
variable {D : Occ V ι β} {φ : V → Col} {b1 : β}

/-- The forbidden colors of a track with both ends in the block `b`. -/
theorem Fb_eq {t : V} {b : β} (h2 : (D.ends t).card ≤ 2) (hb : b ≠ b1) (hs : D.supp b = ∅)
    (ht : t ∈ D.dbl b) : Fb D b1 φ t = ({cA, cB, cZ} : Finset Col).filter fun c =>
      ¬ (some c = onceS D φ b ↔ some (φ t) = onceS D φ b) := by
  unfold Fb
  refine filter_congr fun c _ => ⟨?_, fun h => ⟨b, hb, hs, ht, h⟩⟩
  rintro ⟨b', _, _, h3, h4⟩
  obtain ⟨e, he, h5, h6⟩ := D.exists_of_mem_dbl ht
  have h7 : b' = b := (Flip.blk_of_dbl h2 h3 he h5).symm.trans h6
  rwa [h7] at h4

/-- No forbidden colors for the other tracks. -/
theorem Fb_empty {t : V} (h : ∀ b, b ≠ b1 → D.supp b = ∅ → t ∉ D.dbl b) : Fb D b1 φ t = ∅ := by
  unfold Fb
  rw [filter_eq_empty_iff]
  rintro c _ ⟨b, h1, h2, h3, _⟩
  exact h b h1 h2 h3

/-- A list of colors (`guard`) and a set of colors (`Fb`): the same members, the same number. -/
theorem three_filter (p : Col → Prop) [DecidablePred p] :
    (∀ c, c ∈ (([cA, cB, cZ] : List Col).filter fun c => decide (p c)) ↔
      c ∈ ({cA, cB, cZ} : Finset Col).filter p) ∧
    (([cA, cB, cZ] : List Col).filter fun c => decide (p c)).length =
      (({cA, cB, cZ} : Finset Col).filter p).card := by
  have h1 : ∀ c, c ∈ (([cA, cB, cZ] : List Col).filter fun c => decide (p c)) ↔
      c ∈ ({cA, cB, cZ} : Finset Col).filter p := fun c => by simp
  refine ⟨h1, ?_⟩
  have h2 : ([cA, cB, cZ] : List Col).Nodup := by decide
  rw [← List.toFinset_card_of_nodup (h2.filter _)]
  congr 1
  ext c
  rw [List.mem_toFinset, h1]

end Lists

end Algorithm.Colr
