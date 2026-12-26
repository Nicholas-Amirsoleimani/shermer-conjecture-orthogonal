module

public import RightAngle.RingSeal

/-! # A sealed set has four tracks

`sys4`: with the edge `c2 rr` replaced by one more pair, a sealed set satisfies the hypotheses of
the four-node lemma; so it is solved, or it has four tracks and a colouring with `c1` and `c2` in one
prescribed axis (`RingK4.lean`). -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
namespace Occ
variable {V ι β : Type*} {D : Occ V ι β}

theorem inj_of_rel {k : β → Kind} {Z : Finset V} {t : V}
    (h : (D.ends t).card ≤ (D.rel k Z t).card) {e e' : ι} (he : e ∈ D.E) (he' : e' ∈ D.E)
    (h1 : D.tr e = t) (h2 : D.tr e' = t) (h3 : D.blk e = D.blk e') : e = e' := by
  have h4 : ((D.ends t).image D.blk).card = (D.ends t).card :=
    le_antisymm card_image_le (h.trans (card_le_card (filter_subset _ _)))
  exact card_image_iff.1 h4 (mem_coe.2 (D.mem_ends.2 ⟨he, h1⟩)) (mem_coe.2 (D.mem_ends.2 ⟨he', h2⟩)) h3

end Occ

namespace Ring
open Body (Trk)
variable {Q β : Type*} [Fintype Q] (R : Ring Q) (blk : Sd Q → β)

/-- the edges of the tree of `X i` -/
def Hh (i : Fin 3) (t u : Trk Q) : Prop :=
  (R.L i).Adj t u ∨ (t = R.c1 i ∧ u = R.c2 i) ∨ (t = R.c2 i ∧ u = R.c1 i)

/-- the exits of `X` and one more pair -/
def D4 (i : Fin 3) (X : Finset (Sd Q)) : Occ (Trk Q) (Sd Q) (Option β) :=
  ⟨insert (R.B.lk (R.a i)) (insert (op (R.a i).nx) (R.E X)), (R.L i).tr,
    fun s => if s = R.B.lk (R.a i) ∨ s = op (R.a i).nx then none else some (blk s)⟩

variable {R blk}

theorem lka_ex (i : Fin 3) : R.B.lk (R.a i) ∉ R.ex := fun h => by
  have h1 : R.B.lk (R.B.lk (R.a i)) = R.B.lk (R.a i) := (R.hex _ h).1
  rw [R.B.inv] at h1
  exact R.la i h1.symm

theorem sth_ex (i : Fin 3) : op (R.a i).nx ∉ R.ex := (R.so i).2

theorem mem_D4 {i : Fin 3} {X : Finset (Sd Q)} {s : Sd Q} : s ∈ (R.D4 blk i X).E ↔
    s = R.B.lk (R.a i) ∨ s = op (R.a i).nx ∨ (s ∈ X ∧ s ∈ R.ex) := by
  unfold D4; rw [mem_insert, mem_insert, R.mem_E]

theorem blk_ex {i : Fin 3} {X : Finset (Sd Q)} {s : Sd Q} (h : s ∈ R.ex) :
    (R.D4 blk i X).blk s = some (blk s) := by
  refine ite_eq_right ?_
  rintro (rfl | rfl)
  · exact lka_ex i h
  · exact sth_ex i h

theorem blk_none {i : Fin 3} {X : Finset (Sd Q)} {s : Sd Q}
    (h : s = R.B.lk (R.a i) ∨ s = op (R.a i).nx) : (R.D4 blk i X).blk s = none := ite_eq_left h

theorem blk_some {i : Fin 3} {X : Finset (Sd Q)} {s : Sd Q} {b : β}
    (h : s ∈ (R.D4 blk i X).E) (h1 : (R.D4 blk i X).blk s = some b) :
    s ∈ X ∧ s ∈ R.ex ∧ blk s = b := by
  have h2 : ¬ (s = R.B.lk (R.a i) ∨ s = op (R.a i).nx) := fun h2 => by
    rw [blk_none h2] at h1; exact absurd h1 (by simp)
  rcases mem_D4.1 h with h3 | h3 | h3
  · exact absurd (Or.inl h3) h2
  · exact absurd (Or.inr h3) h2
  · rw [blk_ex h3.2] at h1
    exact ⟨h3.1, h3.2, Option.some.inj h1⟩

theorem tr_sth (i : Fin 3) : (R.L i).tr (op (R.a i).nx) = R.rr i := Body.tr_op _

/-- what the count of a sealed set gives -/
structure Sealed (R : Ring Q) (blk : Sd Q → β) (i : Fin 3) (X : Finset (Sd Q)) : Prop where
  fl : R.Fl blk i X
  num : (cr X X).card + 2 = (R.E X).card + (R.Z X).card
  xt : (R.xt X X).card = 0
  df : R.df blk i X X = 0
  kk : ∀ t ∈ (R.L i).tks X, R.kk blk i X t = 3
  out : ∃ j, R.a j ∉ X

theorem sealed_of {X : Fin 3 → Finset (Sd Q)} (h : ∀ i, R.Fl blk i (X i)) (i : Fin 3) :
    R.Sealed blk i (X i) := by
  obtain ⟨h1, h2, h3, h4⟩ := sealed_num h i
  exact ⟨h i, h1, h2, h3, h4, exists_out h i⟩

namespace Sealed
variable {i : Fin 3} {X : Finset (Sd Q)} (S : R.Sealed blk i X)
include S

theorem rl_eq {t : Trk Q} (ht : t ∈ (R.L i).tks X) :
    (R.rl blk i X t).card = ((R.D blk i).ends t).card := by
  refine le_antisymm ((R.D blk i).rel_card_le _ _ t) ?_
  by_cases h : ((R.D blk i).ends t).Nonempty
  · obtain ⟨e, he⟩ := h
    obtain ⟨h1, h2⟩ := (R.D blk i).mem_ends.1 he
    have h3 : (R.L i).tr e = t := h2
    have h4 := (served S.fl.sat S.df (S.fl.sat.mem_tks.1 (h3 ▸ ht)) h1).1
    rwa [h3] at h4
  · rw [not_nonempty_iff_eq_empty] at h
    rw [h]; exact Nat.zero_le _

theorem c1U : R.c1 i ∈ (R.L i).tks X := S.fl.sat.mem_tks.2 S.fl.mem3.1
theorem c2U : R.c2 i ∈ (R.L i).tks X := S.fl.sat.mem_tks.2 S.fl.mem3.2.1
theorem rU : R.rr i ∈ (R.L i).tks X := S.fl.sat.mem_tks.2 S.fl.mem3.2.2

theorem rr_c1 : R.rr i ≠ R.c1 i := by
  intro h
  have h1 := R.sat_L i (R.armS i)
  have h2 : R.rr i ∈ (R.L i).tks (R.arm i) := h1.mem_tks.2 (R.armn i)
  rw [h] at h2
  exact R.arma i i (h1.mem_tks.1 h2)

/-- the counts of the tracks, the exits and the closed sides -/
theorem nums : ∑ t ∈ (R.L i).tks X, (((R.L i).tks X).filter (R.AdjP i t)).card + (R.E X).card =
      3 * ((R.L i).tks X).card ∧
    (R.E X).card + (R.Z X).card + 2 ≤ 2 * ((R.L i).tks X).card ∧
    (R.E X).card ≤ (R.Z X).card + 2 := by
  have h1 : ∑ t ∈ (R.L i).tks X, R.kk blk i X t = 3 * ((R.L i).tks X).card := by
    rw [Finset.sum_congr rfl S.kk, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 := rel_sum' (blk := blk) i S.fl.sat X
  rw [S.df] at h2
  unfold Ring.kk at h1
  rw [Finset.sum_add_distrib] at h1
  have h4 := Body.ends_le (B := R.L i) X
  rw [en_L, bn_true S.fl.mem3.1, bn_true S.fl.mem3.2.1] at h4
  have h6 := S.fl.zb0
  have h7 := S.num
  refine ⟨by omega, by omega, by omega⟩

/-- the further edges are no crossings -/
theorem noboth {t u : Trk Q} (ht : t ∈ (R.L i).tks X) (hu : u ∈ (R.L i).tks X)
    (h1 : (R.L i).Adj t u) (h2 : R.Ext i t u) : False := by
  obtain ⟨n1, n2, n3⟩ := S.nums
  have h3 := Body.sum_dg S.fl.sat S.fl.sat
  have h4 := pr_le (R := R) i S.fl.sat S.fl.sat
  have b1 := bn_le (R.a i ∈ X ∧ R.B.lk (R.a i) ∈ X)
  have b2 := bn_le (R.B.lk (R.a i) ∈ X ∧ R.a i ∈ X)
  have b3 := bn_le (R.B.lk (R.a i) ∈ X ∧ (R.a i).nx ∈ X)
  have b4 := bn_le ((R.a i).nx ∈ X ∧ R.B.lk (R.a i) ∈ X)
  have h5 : ∑ t ∈ (R.L i).tks X, (((R.L i).tks X).filter (R.Ext i t)).card ≤ (Pr R i X X).card := by
    have h2 : ∑ t ∈ (R.L i).tks X, (((R.L i).tks X).filter (R.Ext i t)).card =
        (((R.L i).tks X ×ˢ (R.L i).tks X).filter fun p => R.Ext i p.1 p.2).card := by
      rw [card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun t _ => by rw [card_filter]
    rw [h2]
    refine card_le_card ?_
    rintro ⟨t, u⟩ h
    obtain ⟨h3, h4⟩ := mem_filter.1 h
    rw [mem_product] at h3
    refine mem_filter.2 ⟨?_, h3⟩
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    exact h4
  have h6 : ∑ t ∈ (R.L i).tks X, (((R.L i).tks X).filter (R.AdjP i t)).card <
      ∑ t ∈ (R.L i).tks X, ((((R.L i).tks X).filter ((R.L i).Adj t)).card +
        (((R.L i).tks X).filter (R.Ext i t)).card) := by
    have key : ∀ t, ((R.L i).tks X).filter (R.AdjP i t) =
        ((R.L i).tks X).filter ((R.L i).Adj t) ∪ ((R.L i).tks X).filter (R.Ext i t) := by
      intro t; ext u
      simp only [mem_filter, mem_union]
      unfold AdjP; tauto
    refine Finset.sum_lt_sum (fun t _ => by rw [key]; exact card_union_le _ _) ⟨t, ht, ?_⟩
    rw [key, ← card_union_add_card_inter]
    have : 0 < (((R.L i).tks X).filter ((R.L i).Adj t) ∩
        ((R.L i).tks X).filter (R.Ext i t)).card :=
      card_pos.2 ⟨u, mem_inter.2 ⟨mem_filter.2 ⟨hu, h1⟩, mem_filter.2 ⟨hu, h2⟩⟩⟩
    omega
  rw [Finset.sum_add_distrib] at h6
  have h7 := S.num
  omega

theorem hh_symm (t u : Trk Q) (h : R.Hh i t u) : R.Hh i u t := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right; tauto

theorem hh_irrefl (t : Trk Q) : ¬ R.Hh i t t := by
  rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
  · exact (R.tree i).irrefl t h
  · exact S.fl.loop h
  · exact S.fl.loop h.symm

theorem hh_c2r : ¬ R.Hh i (R.c2 i) (R.rr i) := by
  rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
  · exact S.noboth S.c2U S.rU h (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact S.fl.loop h.symm
  · exact S.rr_c1 h

/-- the degree -/
theorem tot {t : Trk Q} (ht : t ∈ (R.L i).tks X) :
    (((R.L i).tks X).filter (R.Hh i t)).card + ((R.D4 blk i X).ends t).card = 3 := by
  have h1 := S.kk t ht
  unfold Ring.kk at h1
  rw [S.rl_eq ht] at h1
  have e1 : (((R.L i).tks X).filter (R.AdjP i t)).card =
      (((R.L i).tks X).filter (R.Hh i t)).card + (bn (t = R.c2 i) + bn (t = R.rr i)) := by
    by_cases t1 : t = R.c2 i
    · have t2 : t ≠ R.rr i := by rw [t1]; exact (rr_ne i).symm
      rw [bn_true t1, bn_false t2]
      have : ((R.L i).tks X).filter (R.AdjP i t) =
          insert (R.rr i) (((R.L i).tks X).filter (R.Hh i t)) := by
        ext u
        simp only [mem_insert, mem_filter]
        unfold AdjP Ext Hh
        subst t1
        constructor
        · rintro ⟨h1, h2⟩; tauto
        · rintro (rfl | h1)
          · exact ⟨S.rU, by tauto⟩
          · tauto
      rw [this, card_insert_of_notMem]
      rw [mem_filter, t1]; exact fun h => S.hh_c2r h.2
    · by_cases t2 : t = R.rr i
      · rw [bn_false t1, bn_true t2]
        have : ((R.L i).tks X).filter (R.AdjP i t) =
            insert (R.c2 i) (((R.L i).tks X).filter (R.Hh i t)) := by
          ext u
          simp only [mem_insert, mem_filter]
          unfold AdjP Ext Hh
          subst t2
          constructor
          · rintro ⟨h1, h2⟩; tauto
          · rintro (rfl | h1)
            · exact ⟨S.c2U, by tauto⟩
            · tauto
        rw [this, card_insert_of_notMem]
        rw [mem_filter, t2]; exact fun h => S.hh_c2r (S.hh_symm _ _ h.2)
      · rw [bn_false t1, bn_false t2]
        congr 1
        refine filter_congr fun u _ => ?_
        unfold AdjP Ext Hh; tauto
  have e2 : ((R.D4 blk i X).ends t).card =
      ((R.D blk i).ends t).card + (bn (t = R.c2 i) + bn (t = R.rr i)) := by
    have k1 : ∀ s, s ∈ (R.D4 blk i X).ends t ↔ (s = R.B.lk (R.a i) ∨ s = op (R.a i).nx ∨
        (s ∈ X ∧ s ∈ R.ex)) ∧ (R.L i).tr s = t := fun s => by
      rw [Occ.mem_ends, mem_D4]; rfl
    have k2 : ∀ s, s ∈ (R.D blk i).ends t ↔ s ∈ R.ex ∧ (R.L i).tr s = t := fun s => by
      rw [Occ.mem_ends]; rfl
    have k3 : (R.L i).tr (R.B.lk (R.a i)) = R.c2 i := rfl
    have k4 := tr_sth (R := R) i
    have k5 : ∀ s, (R.L i).tr s = t → s ∈ X := fun s hs => S.fl.sat.mem_tks.1 (hs ▸ ht)
    by_cases t1 : t = R.c2 i
    · have t2 : t ≠ R.rr i := by rw [t1]; exact (rr_ne i).symm
      rw [bn_true t1, bn_false t2]
      have : (R.D4 blk i X).ends t = insert (R.B.lk (R.a i)) ((R.D blk i).ends t) := by
        ext s
        rw [mem_insert, k1, k2]
        constructor
        · rintro ⟨h1 | h1 | h1, h2⟩
          · exact Or.inl h1
          · rw [h1, k4] at h2; exact absurd h2.symm t2
          · exact Or.inr ⟨h1.2, h2⟩
        · rintro (h1 | h1)
          · exact ⟨Or.inl h1, by rw [h1, k3, t1]⟩
          · exact ⟨Or.inr (Or.inr ⟨k5 s h1.2, h1.1⟩), h1.2⟩
      rw [this, card_insert_of_notMem]
      rw [k2]; exact fun h => lka_ex i h.1
    · by_cases t2 : t = R.rr i
      · rw [bn_false t1, bn_true t2]
        have : (R.D4 blk i X).ends t = insert (op (R.a i).nx) ((R.D blk i).ends t) := by
          ext s
          rw [mem_insert, k1, k2]
          constructor
          · rintro ⟨h1 | h1 | h1, h2⟩
            · rw [h1, k3] at h2; exact absurd h2.symm t1
            · exact Or.inl h1
            · exact Or.inr ⟨h1.2, h2⟩
          · rintro (h1 | h1)
            · exact ⟨Or.inr (Or.inl h1), by rw [h1, k4, t2]⟩
            · exact ⟨Or.inr (Or.inr ⟨k5 s h1.2, h1.1⟩), h1.2⟩
        rw [this, card_insert_of_notMem]
        rw [k2]; exact fun h => sth_ex i h.1
      · rw [bn_false t1, bn_false t2]
        congr 1
        ext s
        rw [k1, k2]
        constructor
        · rintro ⟨h1 | h1 | h1, h2⟩
          · rw [h1, k3] at h2; exact absurd h2.symm t1
          · rw [h1, k4] at h2; exact absurd h2.symm t2
          · exact ⟨h1.2, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr (Or.inr ⟨k5 s h2, h1⟩), h2⟩
  omega

/-- the edges form a forest -/
theorem forest {Y : Finset (Sd Q)} (hY : (R.L i).Sat Y) (hYX : Y ⊆ X) (hne : Y.Nonempty) :
    ∑ t ∈ (R.L i).tks Y, (((R.L i).tks Y).filter (R.Hh i t)).card + 2 ≤
      2 * ((R.L i).tks Y).card := by
  have h1 : ∑ t ∈ (R.L i).tks Y, (((R.L i).tks Y).filter (R.Hh i t)).card ≤
      (cr Y Y).card + 2 * bn (R.a i ∈ Y ∧ R.B.lk (R.a i) ∈ Y) := by
    have e1 : ∀ t ∈ (R.L i).tks Y, (((R.L i).tks Y).filter (R.Hh i t)).card ≤
        (((R.L i).tks Y).filter ((R.L i).Adj t)).card +
          (((R.L i).tks Y).filter fun u => (t = R.c1 i ∧ u = R.c2 i) ∨
            (t = R.c2 i ∧ u = R.c1 i)).card := by
      intro t _
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro u hu
      obtain ⟨h1, h2 | h2⟩ := mem_filter.1 hu
      · exact mem_union_left _ (mem_filter.2 ⟨h1, h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h1, h2⟩)
    refine (Finset.sum_le_sum e1).trans ?_
    rw [Finset.sum_add_distrib]
    refine Nat.add_le_add (Body.sum_dg hY hY) ?_
    have h2 : ∑ t ∈ (R.L i).tks Y, (((R.L i).tks Y).filter fun u => (t = R.c1 i ∧ u = R.c2 i) ∨
          (t = R.c2 i ∧ u = R.c1 i)).card =
        (((R.L i).tks Y ×ˢ (R.L i).tks Y).filter fun p => (p.1 = R.c1 i ∧ p.2 = R.c2 i) ∨
          (p.1 = R.c2 i ∧ p.2 = R.c1 i)).card := by
      rw [card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun t _ => by rw [card_filter]
    rw [h2]
    by_cases hb : R.a i ∈ Y ∧ R.B.lk (R.a i) ∈ Y
    · rw [bn_true hb]
      refine (card_le_card (t := {(R.c1 i, R.c2 i), (R.c2 i, R.c1 i)}) ?_).trans card_le_two
      rintro ⟨t, u⟩ h
      have := (mem_filter.1 h).2
      simp only [mem_insert, mem_singleton, Prod.mk.injEq]
      exact this
    · rw [bn_false hb]
      refine le_of_eq ?_
      rw [Nat.mul_zero, card_eq_zero, eq_empty_iff_forall_notMem]
      rintro ⟨t, u⟩ h
      obtain ⟨h3, h4⟩ := mem_filter.1 h
      rw [mem_product] at h3
      apply hb
      rcases h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · have k1 : R.c1 i ∈ (R.L i).tks Y := h5 ▸ h3.1
        have k2 : R.c2 i ∈ (R.L i).tks Y := h6 ▸ h3.2
        exact ⟨hY.mem_tks.1 k1, hY.mem_tks.1 k2⟩
      · have k1 : R.c1 i ∈ (R.L i).tks Y := h6 ▸ h3.2
        have k2 : R.c2 i ∈ (R.L i).tks Y := h5 ▸ h3.1
        exact ⟨hY.mem_tks.1 k1, hY.mem_tks.1 k2⟩
  have h4 := Body.ends_le (B := R.L i) Y
  rw [en_L] at h4
  have h5 := R.sp i hY hne
  by_cases hb : R.a i ∈ Y ∧ R.B.lk (R.a i) ∈ Y
  · obtain ⟨j, hj⟩ := S.out
    have h6 := R.sp0 j (R.sat_of_L i hY ⟨fun _ => hb.2, fun _ => hb.1⟩) hne fun h => hj (hYX h)
    rw [bn_true hb] at h1
    rw [bn_true hb.1, bn_true hb.2] at h4
    omega
  · rw [bn_false hb] at h1
    omega

end Sealed
end Ring
end RightAngle
