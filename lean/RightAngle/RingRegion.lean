module

public import RightAngle.RingDone
public import RightAngle.Whole

/-! # A region of kind (R) is a ring region; Proposition R; Theorem 3 -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

theorem Ring.mem_fil {Q β : Type*} [Fintype Q] {R : Ring Q} {blk : Sd Q → β} {b : β} {x : Sd Q} :
    x ∈ (R.ex.filter fun e => blk e = b) ↔ x ∈ R.ex ∧ blk x = b := mem_filter

namespace QuadComplex
variable {Q : Type*} [Fintype Q] {S : QuadComplex Q} {q : Q}

/-! ## The body of a region -/

variable (S) in
def hk (K : Finset Q) (s : Sd Q) : Sd Q :=
  if h : s.1 ∈ K ∧ ∃ t, S.HL s t then h.2.choose else s

theorem hk_eq {K : Finset Q} {s t : Sd Q} (hs : s.1 ∈ K) (h : S.HL s t) : S.hk K s = t := by
  have h1 : s.1 ∈ K ∧ ∃ t, S.HL s t := ⟨hs, t, h⟩
  have h2 : S.hk K s = h1.2.choose := dite_eq_left h1
  rw [h2]; exact h1.2.choose_spec.inj h

theorem hk_ne {K : Finset Q} {s : Sd Q} (h : S.hk K s ≠ s) : s.1 ∈ K ∧ S.HL s (S.hk K s) := by
  by_cases h1 : s.1 ∈ K ∧ ∃ t, S.HL s t
  · refine ⟨h1.1, ?_⟩
    obtain ⟨t, ht⟩ := h1.2
    rw [hk_eq h1.1 ht]; exact ht
  · exact absurd (dite_eq_right h1) h

variable (S q) in
/-- the region with its hard links -/
def rb : Body Q where
  K := S.region q
  lk := S.hk (S.region q)
  inv s := by
    by_cases h : S.hk (S.region q) s = s
    · rw [h, h]
    · obtain ⟨h1, h2⟩ := hk_ne h
      exact hk_eq (region_out _ _ h2 h1) h2.symm
  mem s h := (hk_ne h).1

theorem rb_lk {s t : Sd Q} (hs : s.1 ∈ S.region q) (h : S.HL s t) : (S.rb q).lk s = t := hk_eq hs h
theorem rb_ne {s : Sd Q} (h : (S.rb q).lk s ≠ s) : s.1 ∈ S.region q ∧ S.HL s ((S.rb q).lk s) :=
  hk_ne h
theorem rb_lk' {s t : Sd Q} (hs : s.1 ∈ S.region q) (h : S.HL s t) : (S.rb q).lk s ≠ s := by
  rw [rb_lk hs h]; exact (S.glue_ne h.1).symm

theorem region_ns (hq : ¬ S.Straight q) : ∀ x ∈ S.region q, ¬ S.Straight x := by
  intro x hx
  rcases Relation.ReflTransGen.cases_tail (mem_region.1 hx) with h | ⟨y, _, h⟩
  · rw [h]; exact hq
  · exact h.2.2

theorem region_HL (hq : ¬ S.Straight q) {u w : Sd Q} (h1 : S.glue u = some w)
    (h2 : u.1 ∈ S.region q) (h3 : w.1 ∈ S.region q) : S.HL u w :=
  ⟨h1, lk_hard h1 (not_or.2 ⟨region_ns hq _ h2, region_ns hq _ h3⟩)⟩

theorem card_LL (Z : Finset Q) (hZ : Z ⊆ S.region q) :
    (LL Prod.fst (S.rb q).lk Z).card = S.hs Z := by
  unfold hs
  congr 1
  ext u
  rw [mem_LL, mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨mem_univ _, h2, _, (rb_ne h1).2, h3⟩
  · rintro ⟨_, h2, w, h3, h4⟩
    refine ⟨rb_lk' (hZ h2) h3, h2, ?_⟩
    rw [rb_lk (hZ h2) h3]; exact h4

/-! ## T-quads -/

variable (S) in
/-- a step by a hard link that avoids `p` -/
def Av (p x y : Q) : Prop := (∃ u w, S.HL u w ∧ u.1 = x ∧ w.1 = y) ∧ x ≠ p ∧ y ≠ p

theorem Av.symm {p x y : Q} (h : S.Av p x y) : S.Av p y x := by
  obtain ⟨⟨u, w, h1, h2, h3⟩, h4, h5⟩ := h
  exact ⟨⟨w, u, h1.symm, h3, h2⟩, h5, h4⟩

variable (S q) in
/-- `a` is the ring side of a T-quad: the ring goes on from `a` to `op a`; the side `op a.nx` is
closed, `a.nx` is open. -/
structure TQ (a : Sd Q) : Prop where
  aK : a.1 ∈ S.region q
  ring : ∃ s t, S.HL a s ∧ S.HL (op a) t ∧ s.1 ≠ a.1 ∧ t.1 ≠ a.1 ∧
    Relation.ReflTransGen (S.Av a.1) s.1 t.1
  shut : S.glue (op a.nx) = none

theorem exists_tq (hq : ¬ S.Straight q) (h4 : ∀ x ∈ S.region q, ¬ S.FourWay x) {p : Q}
    (hp : p ∈ S.region q) (h : S.PassedStraight (S.region q) p) : ∃ a, a.1 = p ∧ S.TQ q a := by
  obtain ⟨i, s, t, h1, h2, h3, h5, h6, h7, h8⟩ := h
  have hw : Relation.ReflTransGen (S.Av p) s.1 t.1 := by
    refine Relation.ReflTransGen.mono ?_ _ _ h8
    rintro x y ⟨⟨u, w, k1, rfl, rfl⟩, k2, k3, k4, k5⟩
    exact ⟨⟨u, w, region_HL hq k1 k2 k4, rfl, rfl⟩, k3, k5⟩
  have e1 := region_HL hq h1 hp h3
  have e2 := region_HL hq h2 hp h6
  have f1 : ∀ i : Fin 4, i + 1 + 2 = i + 3 ∧ i + 2 + 1 + 2 = i + 1 ∧ i + 2 + 2 = i := by decide
  by_cases c : S.glue (p, i + 3) = none
  · refine ⟨(p, i), rfl, hp, ⟨s, t, e1, e2, h5, h7, hw⟩, ?_⟩
    show S.glue (p, i + 1 + 2) = none
    rw [(f1 i).1]; exact c
  · by_cases c' : S.glue (p, i + 1) = none
    · refine ⟨(p, i + 2), rfl, hp, ⟨t, s, e2, ?_, h7, h5, rtg_symm (fun _ _ => Av.symm) hw⟩, ?_⟩
      · show S.HL (p, i + 2 + 2) s
        rw [(f1 i).2.2]; exact e1
      · show S.glue (p, i + 2 + 1 + 2) = none
        rw [(f1 i).2.1]; exact c'
    · exfalso
      refine h4 p hp fun j => ?_
      have : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by decide
      rcases this i j with rfl | rfl | rfl | rfl
      · rw [h1]; simp
      · exact c'
      · rw [h2]; simp
      · exact c

namespace TQ
variable {a : Sd Q} (T : S.TQ q a)
include T

/-- **The region cut at `a` is connected.** -/
theorem conn (hq : ¬ S.Straight q) : Cn Prod.fst ((S.rb q).cut a).lk (S.region q) := by
  obtain ⟨s, t, h1, h2, h3, h4, h5⟩ := T.ring
  have hla : (S.rb q).lk a = s := rb_lk T.aK h1
  have hcut : ∀ u w, S.HL u w → u.1 ∈ S.region q → u ≠ a → u ≠ s → ((S.rb q).cut a).lk u = w := by
    intro u w hu hK e1 e2
    show (if u = a ∨ u = (S.rb q).lk a then u else (S.rb q).lk u) = w
    rw [hla, ite_eq_right (not_or.2 ⟨e1, e2⟩), rb_lk hK hu]
  have ht : t.1 ∈ S.region q := region_out _ _ h2 T.aK
  have hsK : s.1 ∈ S.region q := region_out _ _ h1 T.aK
  intro Z hZ hne hZK
  -- a link step off `a` from `Z` to its complement is what we want
  have step : ∀ x y : Q, x ∈ Z → y ∉ Z → Relation.ReflTransGen (S.Av a.1) x y →
      ∃ p : Sd Q, p.1 ∈ Z ∧ (((S.rb q).cut a).lk p).1 ∈ S.region q ∧
        (((S.rb q).cut a).lk p).1 ∉ Z := by
    intro x y hx hy hxy
    obtain ⟨x', y', ⟨⟨u, w, k1, rfl, rfl⟩, k2, k3⟩, _, k4, k5⟩ :=
      cross_step (Z := (· ∈ Z)) hxy hx hy
    have e1 : u ≠ a := by rintro rfl; exact k2 rfl
    have e2 : u ≠ s := by
      rintro rfl
      exact k3 (congrArg Prod.fst (k1.inj h1.symm))
    refine ⟨u, k4, ?_, ?_⟩ <;> rw [hcut u w k1 (hZ k4) e1 e2]
    · exact region_out _ _ k1 (hZ k4)
    · exact k5
  have o1 : op a ≠ a := op_ne a
  have o2 : op a ≠ s := by rintro rfl; exact h3 rfl
  have o3 : t ≠ a := by rintro rfl; exact h4 rfl
  have o4 : t ≠ s := by
    rintro rfl
    exact o1 (h2.symm.inj h1.symm)
  obtain ⟨u, w, k1, k2, k3, k4⟩ := region_cc (S := S) q Z hZ hne hZK
  by_cases e1 : u = a
  · subst e1
    have : w = s := k1.inj h1
    subst this
    by_cases c : t.1 ∈ Z
    · exact step _ _ c k4 (rtg_symm (fun _ _ => Av.symm) h5)
    · refine ⟨op u, k2, ?_, ?_⟩ <;> rw [hcut _ _ h2 T.aK o1 o2]
      · exact ht
      · exact c
  by_cases e2 : u = s
  · subst e2
    have : w = a := k1.inj h1.symm
    subst this
    by_cases c : t.1 ∈ Z
    · refine ⟨t, c, ?_, ?_⟩ <;> rw [hcut _ _ h2.symm ht o3 o4]
      · exact T.aK
      · exact k4
    · exact step _ _ k2 c h5
  refine ⟨u, k2, ?_, ?_⟩ <;> rw [hcut _ _ k1 (hZ k2) e1 e2]
  · exact k3
  · exact k4

theorem tree (hq : ¬ S.Straight q) (hin : S.inner (S.region q) = (S.region q).card) :
    ((S.rb q).cut a).Tree := by
  obtain ⟨s, t, h1, h2, h3, h4, h5⟩ := T.ring
  have hla : (S.rb q).lk a = s := rb_lk T.aK h1
  refine (T.conn hq).sparse ((S.rb q).cut a).inv ?_
  have e1 := hs_region (S := S) hq
  rw [← card_LL _ Subset.rfl, hin] at e1
  have hsK : s.1 ∈ S.region q := region_out _ _ h1 T.aK
  have m1 : a ∈ LL Prod.fst (S.rb q).lk (S.region q) :=
    mem_LL.2 ⟨rb_lk' T.aK h1, T.aK, by rw [hla]; exact hsK⟩
  have m2 : s ∈ LL Prod.fst (S.rb q).lk (S.region q) :=
    mem_LL.2 ⟨rb_lk' hsK h1.symm, hsK, by rw [rb_lk hsK h1.symm]; exact T.aK⟩
  have hne : s ≠ a := (S.glue_ne h1.1).symm
  have e2 : (LL Prod.fst ((S.rb q).cut a).lk (S.region q)).card ≤
      (((LL Prod.fst (S.rb q).lk (S.region q)).erase a).erase s).card := by
    refine card_le_card fun u hu => ?_
    obtain ⟨k1, k2, k3⟩ := mem_LL.1 hu
    have k0 : ((S.rb q).cut a).lk u = if u = a ∨ u = (S.rb q).lk a then u else (S.rb q).lk u := rfl
    by_cases c : u = a ∨ u = (S.rb q).lk a
    · rw [k0, ite_eq_left c] at k1; exact absurd rfl k1
    · rw [k0, ite_eq_right c] at k1 k3
      rw [hla] at c
      push Not at c
      exact mem_erase.2 ⟨c.2, mem_erase.2 ⟨c.1, mem_LL.2 ⟨k1, k2, k3⟩⟩⟩
  have e3 := card_erase_add_one m1
  have e4 := card_erase_add_one (mem_erase.2 ⟨hne, m2⟩)
  omega

end TQ

/-! ## The arm at the third side -/

variable (S) in
/-- the quads behind the third side of the T-quad of `a` -/
def An (a : Sd Q) : Finset Q :=
  univ.filter fun x => ∃ t, S.HL a.nx t ∧ Relation.ReflTransGen (S.Av a.1) t.1 x

theorem mem_An {a : Sd Q} {x : Q} :
    x ∈ S.An a ↔ ∃ t, S.HL a.nx t ∧ Relation.ReflTransGen (S.Av a.1) t.1 x := by simp [An]

namespace TQ
variable {a : Sd Q} (T : S.TQ q a)
include T

theorem An_sub : S.An a ⊆ S.region q := by
  intro x hx
  obtain ⟨t, h1, h2⟩ := mem_An.1 hx
  have h3 : t.1 ∈ S.region q := region_out _ _ h1 T.aK
  clear hx
  induction h2 with
  | refl => exact h3
  | @tail b c _ h4 ih =>
    obtain ⟨⟨u, w, k1, rfl, rfl⟩, _, _⟩ := h4
    exact region_out _ _ k1 ih

theorem not_self {t : Sd Q} (h : S.HL a.nx t) : t.1 ≠ a.1 := by
  intro ht
  obtain ⟨s, t', h1, h2, h3, h4, _⟩ := T.ring
  rcases same_dir ht with (rfl | rfl) | (rfl | rfl)
  · exact h3 (congrArg Prod.fst (h.symm.inj h1)).symm
  · exact h4 (congrArg Prod.fst (h.symm.inj h2)).symm
  · exact S.glue_ne h.1 rfl
  · have h5 := h.symm.1
    rw [T.shut] at h5
    exact absurd h5 (by simp)

theorem An_ne {x : Q} (hx : x ∈ S.An a) : x ≠ a.1 := by
  obtain ⟨t, h1, h2⟩ := mem_An.1 hx
  rcases Relation.ReflTransGen.cases_tail h2 with h | ⟨y, _, h⟩
  · rw [h]; exact T.not_self h1
  · exact h.2.2

theorem An_step {x y : Q} (hx : x ∈ S.An a) (h : S.Av a.1 x y) : y ∈ S.An a := by
  obtain ⟨t, h1, h2⟩ := mem_An.1 hx
  exact mem_An.2 ⟨t, h1, h2.tail h⟩

/-- the arm is connected -/
theorem An_card (hne : (S.An a).Nonempty) : 2 * (S.An a).card ≤ S.hs (S.An a) + 2 := by
  rw [← card_LL _ T.An_sub]
  refine Cn.le (S.rb q).inv ?_ hne
  rintro Z hZ ⟨z, hz⟩ hZn
  obtain ⟨y, hy, hyZ⟩ : ∃ y ∈ S.An a, y ∉ Z := by
    by_contra hc
    push Not at hc
    exact hZn (subset_antisymm hZ hc)
  obtain ⟨t, h1, h2⟩ := mem_An.1 (hZ hz)
  obtain ⟨t', h1', h2'⟩ := mem_An.1 hy
  obtain rfl := h1.inj h1'
  have h3 := (rtg_symm (fun _ _ => Av.symm) h2).trans h2'
  obtain ⟨x', y', h4, _, h6, h7⟩ := cross_step (Z := (· ∈ Z)) h3 hz hyZ
  have h8 := T.An_step (hZ h6) h4
  obtain ⟨⟨u, w, k1, rfl, rfl⟩, _, _⟩ := h4
  have h9 := rb_lk (T.An_sub (hZ h6)) k1
  exact ⟨u, h6, by rw [h9]; exact h8, by rw [h9]; exact h7⟩

/-- the ring does not run through the arm -/
theorem ring_out (hq : ¬ S.Straight q) (hin : S.inner (S.region q) = (S.region q).card)
    {u w : Sd Q} (h : S.HL u w) (hu : u = a ∨ u = op a) : w.1 ∉ S.An a := by
  obtain ⟨s, t, h1, h2, h3, h4, h5⟩ := T.ring
  -- it is enough to see that `t` lies outside
  suffices ht : t.1 ∉ S.An a by
    rcases hu with rfl | rfl
    · obtain rfl := h.inj h1
      intro hw
      apply ht
      obtain ⟨n, k1, k2⟩ := mem_An.1 hw
      exact mem_An.2 ⟨n, k1, k2.trans h5⟩
    · obtain rfl := h.inj h2; exact ht
  intro ht
  obtain ⟨n, k1, k2⟩ := mem_An.1 ht
  have hn : n.1 ∈ S.An a := mem_An.2 ⟨n, k1, .refl⟩
  have haN : a.1 ∉ S.An a := fun h => T.An_ne h rfl
  have e1 := T.An_card ⟨_, hn⟩
  rw [← card_LL _ T.An_sub] at e1
  have hsub : insert a.1 (S.An a) ⊆ S.region q := insert_subset T.aK T.An_sub
  have e2 := T.tree hq hin _ hsub (insert_nonempty _ _)
  rw [card_insert_of_notMem haN] at e2
  have hla : (S.rb q).lk a = s := rb_lk T.aK h1
  have hcut : ∀ u w, S.HL u w → u.1 ∈ S.region q → u ≠ a → u ≠ s → ((S.rb q).cut a).lk u = w := by
    intro u w hu hK e1 e2
    show (if u = a ∨ u = (S.rb q).lk a then u else (S.rb q).lk u) = w
    rw [hla, ite_eq_right (not_or.2 ⟨e1, e2⟩), rb_lk hK hu]
  -- the four sides at `op a` and `a.nx`
  have n1 : op a ≠ a.nx := by
    have : ∀ i : Fin 4, i + 2 ≠ i + 1 := by decide
    exact fun h => this a.2 (congrArg Prod.snd h)
  have n2 : a.nx ≠ a := by
    have : ∀ i : Fin 4, i + 1 ≠ i := by decide
    exact fun h => this a.2 (congrArg Prod.snd h)
  have hnK : n.1 ∈ S.region q := T.An_sub hn
  have htK : t.1 ∈ S.region q := T.An_sub ht
  have hn1 : n.1 ≠ a.1 := T.An_ne hn
  have nt : n ≠ t := by rintro rfl; exact n1 (h2.symm.inj k1.symm)
  let F : Finset (Sd Q) := {op a, a.nx, n, t}
  have hF : F.card = 4 := by
    have m1 : op a ∉ ({a.nx, n, t} : Finset (Sd Q)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨n1, fun h => hn1 (congrArg Prod.fst h).symm, fun h => h4 (congrArg Prod.fst h).symm⟩
    have m2 : a.nx ∉ ({n, t} : Finset (Sd Q)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hn1 (congrArg Prod.fst h).symm, fun h => h4 (congrArg Prod.fst h).symm⟩
    show ({op a, a.nx, n, t} : Finset (Sd Q)).card = 4
    rw [card_insert_of_notMem m1, card_insert_of_notMem m2, card_pair nt]
  have o3 : ∀ x : Sd Q, x.1 ≠ a.1 → x ≠ a := fun x h h' => h (congrArg Prod.fst h')
  have os : ∀ x : Sd Q, x.1 = a.1 → x ≠ s := fun x h h' => h3 ((congrArg Prod.fst h').symm.trans h)
  have ns : n ≠ s := by rintro rfl; exact n2 (k1.symm.inj h1.symm)
  have ts : t ≠ s := by rintro rfl; exact op_ne a (h2.symm.inj h1.symm)
  have c1 := hcut _ _ h2 T.aK (op_ne a) (os _ rfl)
  have c2 := hcut _ _ k1 T.aK n2 (os _ rfl)
  have c3 := hcut _ _ k1.symm hnK (o3 _ hn1) ns
  have c4 := hcut _ _ h2.symm htK (o3 _ h4) ts
  have sub : F ∪ (LL Prod.fst (S.rb q).lk (S.An a)) ⊆
      LL Prod.fst ((S.rb q).cut a).lk (insert a.1 (S.An a)) := by
    have ha := mem_insert_self a.1 (S.An a)
    have hin : ∀ {x}, x ∈ S.An a → x ∈ insert a.1 (S.An a) := fun h => mem_insert_of_mem h
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · simp only [F, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_LL.2 ⟨by rw [c1]; exact (S.glue_ne h2.1).symm, ha, by rw [c1]; exact hin ht⟩
      · exact mem_LL.2 ⟨by rw [c2]; exact (S.glue_ne k1.1).symm, ha, by rw [c2]; exact hin hn⟩
      · exact mem_LL.2 ⟨by rw [c3]; exact S.glue_ne k1.1, hin hn, by rw [c3]; exact ha⟩
      · exact mem_LL.2 ⟨by rw [c4]; exact S.glue_ne h2.1, hin ht, by rw [c4]; exact ha⟩
    · obtain ⟨m1, m2, m3⟩ := mem_LL.1 hx
      obtain ⟨m4, m5⟩ := rb_ne m1
      have m6 := hcut _ _ m5 m4 (o3 _ (T.An_ne m2)) (by
        rintro rfl
        rw [rb_lk m4 h1.symm] at m3
        exact haN m3)
      exact mem_LL.2 ⟨by rw [m6]; exact m1, hin m2, by rw [m6]; exact hin m3⟩
  have disj : Disjoint F (LL Prod.fst (S.rb q).lk (S.An a)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨m1, m2, m3⟩ := mem_LL.1 hx'
    simp only [F, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact haN m2
    · exact haN m2
    · rw [rb_lk hnK k1.symm] at m3; exact haN m3
    · rw [rb_lk htK h2.symm] at m3; exact haN m3
  have e3 := card_le_card sub
  rw [card_union_of_disjoint disj, hF] at e3
  omega

/-- a link that leaves the arm ends at the third side -/
theorem An_out (hq : ¬ S.Straight q) (hin : S.inner (S.region q) = (S.region q).card)
    {u w : Sd Q} (h : S.HL u w) (hu : u.1 ∈ S.An a) (hw : w.1 ∉ S.An a) : w = a.nx := by
  have h1 : w.1 = a.1 := by
    by_contra h1
    exact hw (T.An_step hu ⟨⟨u, w, h, rfl, rfl⟩, T.An_ne hu, h1⟩)
  rcases same_dir h1 with (h2 | h2) | (h2 | h2)
  · exact absurd hu (T.ring_out hq hin h.symm (Or.inl h2))
  · exact absurd hu (T.ring_out hq hin h.symm (Or.inr h2))
  · exact h2
  · have h3 := h.symm.1
    rw [h2, T.shut] at h3
    exact absurd h3 (by simp)

/-- **No other T-quad lies in the arm.** -/
theorem other_out (hq : ¬ S.Straight q) (hin : S.inner (S.region q) = (S.region q).card)
    {b : Sd Q} (T' : S.TQ q b) : b.1 ∉ S.An a := by
  intro hb
  have haN : a.1 ∉ S.An a := fun h => T.An_ne h rfl
  have e1 := T.tree hq hin _ T.An_sub ⟨_, hb⟩
  have e2 := T'.tree hq hin (S.region q \ S.An a) sdiff_subset
    ⟨a.1, mem_sdiff.2 ⟨T.aK, haN⟩⟩
  have e3 := hs_region (S := S) hq
  rw [← card_LL _ Subset.rfl, hin] at e3
  have e4 := card_sdiff_add_card_eq_card T.An_sub
  -- a cut at a quad outside `Z` does not touch the links in `Z`
  have cutq : ∀ (c : Sd Q) (Z : Finset Q), c.1 ∉ Z →
      LL Prod.fst (S.rb q).lk Z ⊆ LL Prod.fst ((S.rb q).cut c).lk Z := by
    intro c Z hc u hu
    obtain ⟨m1, m2, m3⟩ := mem_LL.1 hu
    have k0 : ((S.rb q).cut c).lk u = (S.rb q).lk u := by
      show (if u = c ∨ u = (S.rb q).lk c then u else (S.rb q).lk u) = _
      refine ite_eq_right ?_
      rintro (rfl | rfl)
      · exact hc m2
      · rw [(S.rb q).inv] at m3; exact hc m3
    exact mem_LL.2 ⟨by rw [k0]; exact m1, m2, by rw [k0]; exact m3⟩
  have e5 := card_le_card (cutq a (S.An a) haN)
  have e6 := card_le_card (cutq b (S.region q \ S.An a) fun h => (mem_sdiff.1 h).2 hb)
  have e7 : (LL Prod.fst (S.rb q).lk (S.region q)).card ≤
      (LL Prod.fst (S.rb q).lk (S.An a)).card +
        ((LL Prod.fst (S.rb q).lk (S.region q \ S.An a)).card +
          ({a.nx, (S.rb q).lk a.nx} : Finset (Sd Q)).card) := by
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    intro u hu
    obtain ⟨m1, m2, m3⟩ := mem_LL.1 hu
    obtain ⟨_, m4⟩ := rb_ne m1
    rw [mem_union, mem_union, mem_insert, mem_singleton]
    by_cases c1 : u.1 ∈ S.An a <;> by_cases c2 : ((S.rb q).lk u).1 ∈ S.An a
    · exact Or.inl (mem_LL.2 ⟨m1, c1, c2⟩)
    · have := T.An_out hq hin m4 c1 c2
      exact Or.inr (Or.inr (Or.inr (by rw [← this, (S.rb q).inv])))
    · exact Or.inr (Or.inr (Or.inl (T.An_out hq hin m4.symm c2 c1)))
    · exact Or.inr (Or.inl (mem_LL.2 ⟨m1, mem_sdiff.2 ⟨m2, c1⟩, mem_sdiff.2 ⟨m3, c2⟩⟩))
  have e8 : ({a.nx, (S.rb q).lk a.nx} : Finset (Sd Q)).card ≤ 2 := card_le_two
  have e9 := card_le_card T.An_sub
  omega

end TQ

variable (S) in
/-- the sides of the arm, with the third side -/
def Ar (a : Sd Q) : Finset (Sd Q) := univ.filter fun s => s.1 ∈ S.An a ∨ s = a.nx ∨ s = op a.nx

theorem mem_Ar {a s : Sd Q} : s ∈ S.Ar a ↔ s.1 ∈ S.An a ∨ s = a.nx ∨ s = op a.nx := by simp [Ar]

/-- a step by a link of the body that avoids the quad `p` -/
def _root_.RightAngle.Body.StepOff (B : Body Q) (p x y : Q) : Prop :=
  ∃ u : Sd Q, u.1 = x ∧ (B.lk u).1 = y ∧ x ≠ p ∧ y ≠ p

/-- the arm read from the links of the body: the third side, and the quads joined to its partner by links
that avoid the quad of `a` -/
theorem mem_Ar_iff {a s : Sd Q} (ha : a.1 ∈ S.region q) : s ∈ S.Ar a ↔ s = a.nx ∨ s = op a.nx ∨
    ((S.rb q).lk a.nx ≠ a.nx ∧
      Relation.EqvGen ((S.rb q).StepOff a.1) ((S.rb q).lk a.nx).1 s.1) := by
  have k1 : ∀ t : Sd Q, t.1 ∈ S.region q → ∀ x, Relation.ReflTransGen (S.Av a.1) t.1 x →
      x ∈ S.region q ∧ Relation.EqvGen ((S.rb q).StepOff a.1) t.1 x := by
    intro t ht x hx
    induction hx with
    | refl => exact ⟨ht, .refl _⟩
    | @tail b c _ h5 ih =>
      obtain ⟨⟨u, w, k1, rfl, rfl⟩, k2, k3⟩ := h5
      have k4 := rb_lk ih.1 k1
      exact ⟨region_out _ _ k1 ih.1, ih.2.trans _ _ _ (.rel _ _ ⟨u, rfl, by rw [k4], k2, k3⟩)⟩
  have k2 : ∀ x y, Relation.EqvGen ((S.rb q).StepOff a.1) x y → Relation.ReflTransGen (S.Av a.1) x y := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨u, rfl, rfl, k2, k3⟩ := h
      by_cases k1 : (S.rb q).lk u = u
      · rw [k1]
      · exact .single ⟨⟨u, _, (rb_ne k1).2, rfl, rfl⟩, k2, k3⟩
    | refl x => exact .refl
    | symm x y _ ih => exact rtg_symm (fun _ _ => Av.symm) ih
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have key : s.1 ∈ S.An a ↔ ((S.rb q).lk a.nx ≠ a.nx ∧
      Relation.EqvGen ((S.rb q).StepOff a.1) ((S.rb q).lk a.nx).1 s.1) := by
    rw [mem_An]
    constructor
    · rintro ⟨t, h1, h2⟩
      have h3 : (S.rb q).lk a.nx = t := rb_lk ha h1
      rw [h3]
      exact ⟨(S.glue_ne h1.1).symm, (k1 t (region_out _ _ h1 ha) _ h2).2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, (rb_ne h1).2, k2 _ _ h2⟩
  rw [mem_Ar, key]; tauto

/-! ## The ring of a region of kind (R) -/

theorem exists_ring (hq : ¬ S.Straight q) (hR : S.KindR (S.region q)) :
    ∃ R : Ring Q, Rep S (S.region q) R ∧ R.B = S.rb q ∧ ∀ i, R.arm i = S.Ar (R.a i) := by
  obtain ⟨hin, h4, h3⟩ := hR
  obtain ⟨p1, m1, p2, m2, p3, m3, n1, n2, n3⟩ := Finset.two_lt_card.1 (Nat.lt_of_succ_le h3)
  have get : ∀ p ∈ (S.region q).filter (S.PassedStraight (S.region q)), ∃ a, a.1 = p ∧ S.TQ q a :=
    fun p hp => exists_tq hq h4 (mem_filter.1 hp).1 (mem_filter.1 hp).2
  obtain ⟨a1, e1, T1⟩ := get p1 m1
  obtain ⟨a2, e2, T2⟩ := get p2 m2
  obtain ⟨a3, e3, T3⟩ := get p3 m3
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → Sd Q, a = ![a1, a2, a3] := ⟨_, rfl⟩
  have T : ∀ i, S.TQ q (a i) := by
    intro i; rw [ha]; fin_cases i
    · exact T1
    · exact T2
    · exact T3
  have inj : ∀ i j, (a i).1 = (a j).1 → i = j := by
    have q1 : (a 0).1 = p1 := by rw [ha]; exact e1
    have q2 : (a 1).1 = p2 := by rw [ha]; exact e2
    have q3 : (a 2).1 = p3 := by rw [ha]; exact e3
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (q1.symm.trans (hij.trans q2)) n1
    · exact absurd (q1.symm.trans (hij.trans q3)) n2
    · exact absurd (q1.symm.trans (hij.symm.trans q2)) n1
    · rfl
    · exact absurd (q2.symm.trans (hij.trans q3)) n3
    · exact absurd (q1.symm.trans (hij.symm.trans q3)) n2
    · exact absurd (q2.symm.trans (hij.symm.trans q3)) n3
    · rfl
  have none_lk : ∀ s, S.glue s = none → (S.rb q).lk s = s := by
    intro s hs
    by_contra h
    have := (rb_ne h).2.1
    rw [hs] at this
    exact absurd this (by simp)
  let ex : Finset (Sd Q) := univ.filter fun s => S.lk s ≠ s ∧ s.1 ∈ S.region q
  have mex : ∀ s, s ∈ ex ↔ S.lk s ≠ s ∧ s.1 ∈ S.region q := fun s => by simp [ex]
  have none_ex : ∀ s, S.glue s = none → s ∉ ex := fun s hs h => ((mex s).1 h).1 (lk_none hs)
  let R : Ring Q :=
    { B := S.rb q
      ex := ex
      hex := fun e he => by
        obtain ⟨k1, k2⟩ := (mex e).1 he
        refine ⟨?_, k2⟩
        by_contra h
        exact k1 (rb_ne h).2.2
      cs := fun x hx => by
        have := h4 x hx
        unfold FourWay at this
        push Not at this
        obtain ⟨i, hi⟩ := this
        exact ⟨(x, i), rfl, none_lk _ hi, none_ex _ hi⟩
      a := a
      arm := fun i => S.Ar (a i)
      inj := inj
      la := fun i => by
        obtain ⟨s, t, k1, _⟩ := (T i).ring
        exact rb_lk' (T i).aK k1
      lw := fun i => by
        obtain ⟨s, t, _, k2, _⟩ := (T i).ring
        exact rb_lk' (T i).aK k2
      so := fun i => ⟨none_lk _ (T i).shut, none_ex _ (T i).shut⟩
      tree := fun i => (T i).tree hq hin
      armS := fun i s hs => by
        have hT := T i
        have hop : op s ∈ S.Ar (a i) := by
          rcases mem_Ar.1 hs with h | h | h
          · exact mem_Ar.2 (Or.inl h)
          · exact mem_Ar.2 (Or.inr (Or.inr (by rw [h])))
          · exact mem_Ar.2 (Or.inr (Or.inl (by rw [h, op_op])))
        have hK : s.1 ∈ S.region q := by
          rcases mem_Ar.1 hs with h | h | h
          · exact hT.An_sub h
          · rw [h]; exact hT.aK
          · rw [h]; exact hT.aK
        refine ⟨hK, hop, ?_⟩
        by_cases h : (S.rb q).lk s = s
        · rw [h]; exact hs
        · obtain ⟨_, k2⟩ := rb_ne h
          rcases mem_Ar.1 hs with h1 | h1 | h1
          · by_cases h2 : ((S.rb q).lk s).1 ∈ S.An (a i)
            · exact mem_Ar.2 (Or.inl h2)
            · exact mem_Ar.2 (Or.inr (Or.inl (hT.An_out hq hin k2 h1 h2)))
          · rw [h1] at k2 ⊢
            exact mem_Ar.2 (Or.inl (mem_An.2 ⟨_, k2, .refl⟩))
          · rw [h1] at h
            exact absurd (none_lk _ hT.shut) h
      armn := fun i => mem_Ar.2 (Or.inr (Or.inl rfl))
      arma := fun i j h => by
        rcases mem_Ar.1 h with h | h | h
        · exact (T i).other_out hq hin (T j) h
        · have hij : j = i := inj j i (by rw [h]; rfl)
          rw [hij] at h
          have : ∀ k : Fin 4, k ≠ k + 1 := by decide
          exact this (a i).2 (congrArg Prod.snd h)
        · have hij : j = i := inj j i (by rw [h]; rfl)
          rw [hij] at h
          have : ∀ k : Fin 4, k ≠ k + 1 + 2 := by decide
          exact this (a i).2 (congrArg Prod.snd h)
      armQ := fun i s hs hs' => by
        rcases mem_Ar.1 hs with h | h | h
        · exact absurd ((mem_Ar (s := s.nx)).2 (Or.inl h)) hs'
        · rw [h]; rfl
        · rw [h]; rfl }
  exact ⟨R, ⟨rfl, fun s t h hs => rb_lk hs h, fun s h => S.parity _ _ (rb_ne h).2.1, mex,
    region_ns hq, fun i => (T i).conn hq⟩, rfl, fun _ => rfl⟩

/-- A painting as wanted has no bad block. -/
theorem fit_bad {β : Type*} {blk : Sd Q → β} {R : Ring Q} (H : Rep S (S.region q) R)
    {f : Sd Q → Col × Col} (h : R.Fit S (S.region q) blk f) :
    bad S.nd S.ex (spS f) (S.region q) blk = 0 := by
  refine bad_zero fun p hp hp' => ?_
  have he : ∀ x, x ∈ R.ex ↔ x ∈ S.ex ∧ S.nd x = S.region q := fun x => by
    rw [H.ex, mem_ex, nd_iff]
  have h1 := h.2.2 (blk p) ⟨p, (he p).2 ⟨hp, hp'⟩, rfl⟩
  convert h1 using 1
  ext x
  refine Iff.trans ?_ Ring.mem_fil.symm
  rw [mem_blockOf, he]; tauto

/-- **Proposition R** (Proposition 8). -/
theorem prop8 (S : QuadComplex Q) : S.Prop8 := by
  intro q hq hR blk
  obtain ⟨R, H, _⟩ := exists_ring hq hR
  obtain ⟨f, hf⟩ := Ring.goal (blk := blk) H
  refine ⟨brk (S.region q) f, spS f, ⟨f, hf.1, rfl, fun _ _ => rfl⟩, ?_⟩
  have h2 := hf.2.1
  rw [fit_bad H hf]; omega

end QuadComplex

/-- **Theorem 3.** A connected complex of the class C in the plane has a colouring with at most
`h(S)` breaks. -/
theorem theorem3 : Theorem3Statement := theorem3_of_prop8 fun _ _ S _ => S.prop8

end RightAngle
