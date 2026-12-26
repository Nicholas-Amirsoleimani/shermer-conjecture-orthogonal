module

public import RightAngle.Ring
public import RightAngle.Stuck

/-! # Sets of tracks that cannot be coloured

Level `i`; `c1, c2` = the two halves of the ring track cut at `a i`, `rr` = the track of the third
side. `AdjP`: crossings, and `c1 c2`, `c2 rr`. `Fl0 i X`: every track of `X` has three conditions; this
is all that the counts need. `Fl i X`: moreover a block links the arm part of `X` to the rest. `FlMin i X`:
the tracks of `X` are a smallest set that cannot be coloured. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

theorem same_dir {Q : Type*} {s t : Sd Q} (h : t.1 = s.1) :
    (t = s ∨ t = op s) ∨ (t = s.nx ∨ t = op s.nx) := by
  have key : ∀ i j : Fin 4, (j = i ∨ j = i + 2) ∨ (j = i + 1 ∨ j = i + 1 + 2) := by decide
  obtain ⟨q, j⟩ := t
  obtain ⟨q', i⟩ := s
  simp only at h
  subst h
  rcases key i j with (rfl | rfl) | (rfl | rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem card_four {α : Type*} (p q r s : α) (P : α → Prop) (F : Finset α)
    (hF : ∀ x ∈ F, (x = p ∨ x = q ∨ x = r ∨ x = s) ∧ P x) :
    F.card ≤ bn (P p) + bn (P q) + bn (P r) + bn (P s) := by
  have key : ∀ (F : Finset α) (p : α),
      ((insert p F).filter P).card ≤ bn (P p) + (F.filter P).card := by
    intro F p
    rw [filter_insert]
    by_cases h : P p
    · rw [ite_eq_left h, Ring.bn_true h, add_comm]; exact card_insert_le _ _
    · rw [ite_eq_right h]; exact Nat.le_add_left _ _
  have e1 := key {q, r, s} p
  have e2 := key {r, s} q
  have e3 := key {s} r
  have e4 := key ∅ s
  rw [filter_empty, card_empty, insert_empty_eq] at e4
  have e5 : F.card ≤ (({p, q, r, s} : Finset α).filter P).card := card_le_card fun x hx => by
    simpa only [mem_filter, mem_insert, mem_singleton] using hF x hx
  omega

namespace Ring
open Body (Trk)
variable {Q β : Type*} [Fintype Q] (R : Ring Q) (blk : Sd Q → β)

/-- the exits as entries at level `i` -/
def D (i : Fin 3) : Occ (Trk Q) (Sd Q) β := ⟨R.ex, (R.L i).tr, blk⟩

def c1 (i : Fin 3) : Trk Q := (R.L i).tr (R.a i)
def c2 (i : Fin 3) : Trk Q := (R.L i).tr (R.B.lk (R.a i))
def rr (i : Fin 3) : Trk Q := (R.L i).tr (R.a i).nx

/-- the two further edges -/
def Ext (i : Fin 3) (t u : Trk Q) : Prop :=
  (t = R.c1 i ∧ u = R.c2 i) ∨ (t = R.c2 i ∧ u = R.c1 i) ∨ (t = R.c2 i ∧ u = R.rr i) ∨
    (t = R.rr i ∧ u = R.c2 i)

def AdjP (i : Fin 3) (t u : Trk Q) : Prop := (R.L i).Adj t u ∨ R.Ext i t u

/-- what is asked of a block: nothing if its size is odd -/
def kd (i : Fin 3) (b : β) : Kind := if Even ((R.D blk i).bs b) then (R.D blk i).kind0 b else .skip

/-- the blocks that ask something of `t` in `W` -/
def rl (i : Fin 3) (W : Finset (Sd Q)) (t : Trk Q) : Finset β :=
  (R.D blk i).rel (R.kd blk i) ((R.L i).tks W) t

def kk (i : Fin 3) (W : Finset (Sd Q)) (t : Trk Q) : ℕ :=
  (((R.L i).tks W).filter (R.AdjP i t)).card + (R.rl blk i W t).card

/-- the exits in `X` that are not served in `W` -/
def uns (i : Fin 3) (X W : Finset (Sd Q)) : Finset (Sd Q) :=
  (R.E X).filter fun e => blk e ∉ R.rl blk i W ((R.L i).tr e)

/-- the number of ends in `X` that ask nothing in `W` (a double counts as one) -/
def df (i : Fin 3) (X W : Finset (Sd Q)) : ℕ :=
  (R.E X).card - ∑ t ∈ (R.L i).tks X, (R.rl blk i W t).card

variable {R blk}

theorem mem_uns {i : Fin 3} {X W : Finset (Sd Q)} {e : Sd Q} : e ∈ R.uns blk i X W ↔
    (e ∈ X ∧ e ∈ R.ex) ∧ blk e ∉ R.rl blk i W ((R.L i).tr e) := by
  unfold uns; rw [mem_filter, R.mem_E]

theorem rel_sum (i : Fin 3) {X : Finset (Sd Q)} (hX : (R.L i).Sat X) (W : Finset (Sd Q)) :
    ∑ t ∈ (R.L i).tks X, (R.rl blk i W t).card + (R.uns blk i X W).card ≤ (R.E X).card := by
  have h1 := card_filter_add_card_filter_not (s := R.E X)
    (fun e => blk e ∈ R.rl blk i W ((R.L i).tr e))
  have h2 : ∑ t ∈ (R.L i).tks X, (R.rl blk i W t).card ≤
      ((R.E X).filter fun e => blk e ∈ R.rl blk i W ((R.L i).tr e)).card := by
    rw [card_eq_sum_card_fiberwise (f := (R.L i).tr) (t := (R.L i).tks X)]
    · refine Finset.sum_le_sum fun t ht => ?_
      refine (card_le_card (t := (((R.E X).filter fun e => blk e ∈ R.rl blk i W ((R.L i).tr e)).filter
        fun e => (R.L i).tr e = t).image blk) ?_).trans card_image_le
      intro b hb
      obtain ⟨e, he, rfl⟩ := mem_image.1 (mem_filter.1 hb).1
      obtain ⟨h3, h4⟩ := (R.D blk i).mem_ends.1 he
      have h5 : (R.L i).tr e = t := h4
      refine mem_image.2 ⟨e, mem_filter.2 ⟨mem_filter.2 ⟨R.mem_E.2 ⟨?_, h3⟩, ?_⟩, h5⟩, rfl⟩
      · exact hX.mem_tks.1 (h5 ▸ ht)
      · rw [h5]; exact hb
    · intro e he
      exact mem_image_of_mem _ (R.mem_E.1 (mem_filter.1 he).1).1
  have h3 : (R.uns blk i X W).card =
      ((R.E X).filter fun e => ¬ blk e ∈ R.rl blk i W ((R.L i).tr e)).card := rfl
  omega

theorem uns_le (i : Fin 3) {X : Finset (Sd Q)} (hX : (R.L i).Sat X) (W : Finset (Sd Q)) :
    (R.uns blk i X W).card ≤ R.df blk i X W := by
  have := rel_sum (blk := blk) i hX W
  unfold df; omega

theorem rel_sum' (i : Fin 3) {X : Finset (Sd Q)} (hX : (R.L i).Sat X) (W : Finset (Sd Q)) :
    ∑ t ∈ (R.L i).tks X, (R.rl blk i W t).card + R.df blk i X W = (R.E X).card := by
  have := rel_sum (blk := blk) i hX W
  unfold df; omega

/-- If nothing is lost, every exit in `X` is asked for by a block that wants its sum not 0. -/
theorem served {i : Fin 3} {X W : Finset (Sd Q)} (hX : (R.L i).Sat X) (h : R.df blk i X W = 0)
    {e : Sd Q} (he : e ∈ X) (hex : e ∈ R.ex) : ((R.D blk i).ends ((R.L i).tr e)).card ≤
      (R.rl blk i W ((R.L i).tr e)).card ∧ R.kd blk i (blk e) = .sum ∧
      (R.L i).tr e ∈ (R.D blk i).supp (blk e) ∧ (R.D blk i).supp (blk e) ⊆ (R.L i).tks W := by
  have h1 := rel_sum' (blk := blk) i hX W
  rw [h, add_zero] at h1
  have h2 : (R.E X).card = ∑ t ∈ (R.L i).tks X, ((R.D blk i).ends t).card := by
    rw [card_eq_sum_card_fiberwise (f := (R.L i).tr) (t := (R.L i).tks X)]
    · refine Finset.sum_congr rfl fun t ht => ?_
      congr 1
      ext x
      rw [mem_filter, R.mem_E, (R.D blk i).mem_ends]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩
        have h4 : (R.L i).tr x = t := h3
        exact ⟨⟨hX.mem_tks.1 (h4 ▸ ht), h2⟩, h3⟩
    · intro x hx; exact mem_image_of_mem _ (R.mem_E.1 hx).1
  have h3 : ((R.D blk i).ends ((R.L i).tr e)).card ≤ (R.rl blk i W ((R.L i).tr e)).card := by
    by_contra hc
    have h4 : ∑ t ∈ (R.L i).tks X, (R.rl blk i W t).card <
        ∑ t ∈ (R.L i).tks X, ((R.D blk i).ends t).card :=
      Finset.sum_lt_sum (fun t _ => (R.D blk i).rel_card_le _ _ t)
        ⟨_, mem_image_of_mem _ he, not_le.1 hc⟩
    omega
  exact ⟨h3, Occ.asks_all h3 hex rfl⟩

/-- the further edges as pairs -/
def Pr (R : Ring Q) (i : Fin 3) (X W : Finset (Sd Q)) : Finset (Trk Q × Trk Q) :=
  ({(R.c1 i, R.c2 i), (R.c2 i, R.c1 i), (R.c2 i, R.rr i), (R.rr i, R.c2 i)} :
    Finset (Trk Q × Trk Q)).filter fun p => p.1 ∈ (R.L i).tks X ∧ p.2 ∈ (R.L i).tks W

theorem sum_dgP (i : Fin 3) {X W : Finset (Sd Q)} (hX : (R.L i).Sat X) (hW : (R.L i).Sat W) :
    ∑ t ∈ (R.L i).tks X, (((R.L i).tks W).filter (R.AdjP i t)).card ≤
      (cr X W).card + (Pr R i X W).card := by
  have h1 : ∀ t ∈ (R.L i).tks X, (((R.L i).tks W).filter (R.AdjP i t)).card ≤
      (((R.L i).tks W).filter ((R.L i).Adj t)).card + (((R.L i).tks W).filter (R.Ext i t)).card := by
    intro t _
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro u hu
    obtain ⟨h1, h2 | h2⟩ := mem_filter.1 hu
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h2⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h1, h2⟩)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib]
  refine Nat.add_le_add (Body.sum_dg hX hW) ?_
  have h2 : ∑ t ∈ (R.L i).tks X, (((R.L i).tks W).filter (R.Ext i t)).card =
      (((R.L i).tks X ×ˢ (R.L i).tks W).filter fun p => R.Ext i p.1 p.2).card := by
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

theorem pr_le (i : Fin 3) {X W : Finset (Sd Q)} (hX : (R.L i).Sat X) (hW : (R.L i).Sat W) :
    (Pr R i X W).card ≤ bn (R.a i ∈ X ∧ R.B.lk (R.a i) ∈ W) + bn (R.B.lk (R.a i) ∈ X ∧ R.a i ∈ W) +
      bn (R.B.lk (R.a i) ∈ X ∧ (R.a i).nx ∈ W) + bn ((R.a i).nx ∈ X ∧ R.B.lk (R.a i) ∈ W) := by
  have h := card_four (R.c1 i, R.c2 i) (R.c2 i, R.c1 i) (R.c2 i, R.rr i) (R.rr i, R.c2 i)
    (fun p : Trk Q × Trk Q => p.1 ∈ (R.L i).tks X ∧ p.2 ∈ (R.L i).tks W) (Pr R i X W)
    (fun x hx => by
      unfold Pr at hx
      simpa only [mem_filter, mem_insert, mem_singleton] using hx)
  have e1 : R.c1 i ∈ (R.L i).tks X ↔ R.a i ∈ X := hX.mem_tks
  have e2 : R.c2 i ∈ (R.L i).tks X ↔ R.B.lk (R.a i) ∈ X := hX.mem_tks
  have e3 : R.rr i ∈ (R.L i).tks X ↔ (R.a i).nx ∈ X := hX.mem_tks
  have f1 : R.c1 i ∈ (R.L i).tks W ↔ R.a i ∈ W := hW.mem_tks
  have f2 : R.c2 i ∈ (R.L i).tks W ↔ R.B.lk (R.a i) ∈ W := hW.mem_tks
  have f3 : R.rr i ∈ (R.L i).tks W ↔ (R.a i).nx ∈ W := hW.mem_tks
  simp only [e1, e2, e3, f1, f2, f3] at h
  exact h

theorem sum_three (i : Fin 3) {X W : Finset (Sd Q)}
    (hk : ∀ t ∈ (R.L i).tks X, 3 ≤ R.kk blk i W t) :
    3 * ((R.L i).tks X).card ≤ ∑ t ∈ (R.L i).tks X, R.kk blk i W t := by
  have h2 := Finset.sum_le_sum hk
  rw [Finset.sum_const, smul_eq_mul] at h2
  omega

theorem sum_kk (i : Fin 3) {X W : Finset (Sd Q)} (hX : (R.L i).Sat X) (hW : (R.L i).Sat W) :
    ∑ t ∈ (R.L i).tks X, R.kk blk i W t + R.df blk i X W ≤
      (cr X W).card + (Pr R i X W).card + (R.E X).card := by
  have h1 := sum_dgP (R := R) i hX hW
  have h2 := rel_sum' (blk := blk) i hX W
  unfold kk
  rw [Finset.sum_add_distrib]
  omega

/-- **(GL)**, the master inequality. -/
theorem gl (i : Fin 3) {X W : Finset (Sd Q)} (hX : R.B.Sat X) (hW : (R.L i).Sat W) (hXW : X ⊆ W)
    (hne : X.Nonempty) (ha : R.a i ∉ X) (hn : (R.a i).nx ∉ X)
    (hk : ∀ t ∈ (R.L i).tks X, 3 ≤ R.kk blk i W t) :
    (R.xt X W).card + R.df blk i X W + 1 ≤ (R.bd X W).card := by
  have hXi := R.sat_L i hX
  have ha' : R.B.lk (R.a i) ∉ X := fun h => ha (hX.lk_iff.1 h)
  have h1 := sum_three i hk
  have h2 := sum_kk (blk := blk) i hXi hW
  have h3 := pr_le (R := R) i hXi hW
  rw [bn_false (fun h => ha h.1), bn_false (fun h => ha' h.1), bn_false (fun h => ha' h.1),
    bn_false (fun h => hn h.1)] at h3
  have h4 := Body.ends_le (B := R.L i) X
  rw [en_L, bn_false ha, bn_false ha'] at h4
  have h5 := R.sp0 i hX hne ha
  have h6 := R.zb hX.ops hW.ops hXW fun s hs => (hX s hs).1
  have h7 := cr_split hXW
  omega

/-! ## Sets of tracks with three conditions each -/

variable (R blk)

/-- every track of `X` has three conditions in `X` at level `i` -/
structure Fl0 (i : Fin 3) (X : Finset (Sd Q)) : Prop where
  sat : (R.L i).Sat X
  k3 : ∀ t ∈ (R.L i).tks X, 3 ≤ R.kk blk i X t
  ne : X.Nonempty

/-- moreover some even block has an exit in the arm part of `X` and one in the rest -/
structure Fl (i : Fin 3) (X : Finset (Sd Q)) : Prop extends R.Fl0 blk i X where
  loop : R.c1 i ≠ R.c2 i
  link : ∃ o ∈ X, ∃ o' ∈ X, o ∈ R.ex ∧ o' ∈ R.ex ∧ o ∈ R.arm i ∧ o' ∉ R.arm i ∧
    blk o = blk o' ∧ Even ((R.D blk i).bs (blk o))

/-- the tracks of `X` are a smallest set that cannot be coloured at level `i` -/
structure FlMin (i : Fin 3) (X : Finset (Sd Q)) : Prop where
  sat : (R.L i).Sat X
  k3 : ∀ t ∈ (R.L i).tks X, 3 ≤ R.kk blk i X t
  no : ¬ ∃ φ, (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks X) φ
  low : ∀ U ⊆ (R.L i).tks X, U ≠ (R.L i).tks X →
    ∃ φ, (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) U φ
  loop : R.c1 i ≠ R.c2 i

/-- all sides -/
def all : Finset (Sd Q) := univ.filter fun s => s.1 ∈ R.B.K

variable {R blk}

theorem sat_all (i : Fin 3) : (R.L i).Sat R.all := by
  intro s hs
  have h1 : s.1 ∈ R.B.K := (mem_filter.1 hs).2
  exact ⟨h1, mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, (R.L i).lk_K h1⟩⟩

theorem a_K (i : Fin 3) : (R.a i).1 ∈ R.B.K := R.B.mem _ (R.la i)
theorem lka_arm (i j : Fin 3) : R.B.lk (R.a j) ∉ R.arm i := fun h =>
  R.arma i j ((R.armS i).lk_iff.1 h)

theorem nx_arm {i j : Fin 3} (h : i ≠ j) : (R.a i).nx ∉ R.arm j := by
  intro h1
  refine h (R.inj i j (R.armQ j (R.a i).nx h1 ?_))
  rw [nx_nx]; exact fun h2 => R.arma j i ((R.armS j).op_iff.1 h2)

theorem rr_ne (i : Fin 3) : R.rr i ≠ R.c2 i := by
  intro h
  have h1 := R.sat_L i (R.armS i)
  have h2 : R.rr i ∈ (R.L i).tks (R.arm i) := h1.mem_tks.2 (R.armn i)
  rw [h] at h2
  exact lka_arm i i (h1.mem_tks.1 h2)

theorem adjP_symm {i : Fin 3} (t u : Trk Q) (h : R.AdjP i t u) : R.AdjP i u t := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right; unfold Ext at h ⊢; tauto

theorem adjP_irrefl {i : Fin 3} (h : R.c1 i ≠ R.c2 i) (t : Trk Q) : ¬ R.AdjP i t t := by
  rintro (h1 | h1)
  · exact (R.tree i).irrefl t h1
  · have := rr_ne (R := R) i
    rcases h1 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact h h2
    · exact h h2.symm
    · exact this h2.symm
    · exact this h2

/-- a set of tracks with three conditions each, as a set of sides -/
theorem exists_fl0 {i : Fin 3} {W : Finset (Sd Q)} (hW : (R.L i).Sat W) {U : Finset (Trk Q)}
    (hU : U ⊆ (R.L i).tks W) (hne : U.Nonempty) (hk : ∀ t ∈ U, 3 ≤ (U.filter (R.AdjP i t)).card +
      ((R.D blk i).rel (R.kd blk i) U t).card) : ∃ X ⊆ W, (R.L i).tks X = U ∧ R.Fl0 blk i X := by
  obtain ⟨X, h1, h2, rfl⟩ := Body.exists_sides hW hU
  obtain ⟨t, ht⟩ := hne
  obtain ⟨s, hs, _⟩ := mem_image.1 ht
  exact ⟨X, h1, rfl, h2, hk, s, hs⟩

theorem exists_fl {i : Fin 3} (hne : R.c1 i ≠ R.c2 i)
    (hno : ¬ ∃ φ, (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks R.all) φ) :
    ∃ X, R.FlMin blk i X := by
  obtain ⟨U, hU, hmin⟩ := exists_min_image
    (((R.L i).tks R.all).powerset.filter fun U =>
      ¬ ∃ φ, (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) U φ) card
    ⟨_, mem_filter.2 ⟨mem_powerset_self _, hno⟩⟩
  obtain ⟨hUT, hUn⟩ := mem_filter.1 hU
  rw [mem_powerset] at hUT
  obtain ⟨X, hXa, hX, rfl⟩ := Body.exists_sides (sat_all (R := R) i) hUT
  have hlow : ∀ V ⊆ (R.L i).tks X, V ≠ (R.L i).tks X →
      ∃ φ, (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) V φ := by
    intro V hV hVne
    by_contra hc
    have h1 := hmin V (mem_filter.2 ⟨mem_powerset.2 (hV.trans hUT), hc⟩)
    exact hVne (eq_of_subset_of_card_le hV h1)
  refine ⟨X, hX, fun t ht => ?_, hUn, hlow, hne⟩
  by_contra hc
  obtain ⟨φ, h3⟩ := hlow (((R.L i).tks X).erase t) (erase_subset _ _)
    (fun h => by rw [← h] at ht; exact notMem_erase _ _ ht)
  obtain ⟨c, _, h4⟩ := (R.D blk i).step adjP_symm (adjP_irrefl hne) ht ∅ h3 (by
    rw [card_empty, add_zero]
    unfold kk rl at hc
    omega)
  exact hUn ⟨_, h4⟩

/-- a smallest set that cannot be coloured is not empty -/
theorem FlMin.toFl0 {i : Fin 3} {X : Finset (Sd Q)} (h : R.FlMin blk i X) : R.Fl0 blk i X := by
  refine ⟨h.sat, h.k3, ?_⟩
  by_contra hc
  rw [not_nonempty_iff_eq_empty] at hc
  subst hc
  exact h.no ⟨0, (R.D blk i).goodOn_empty _ _ _⟩

namespace Fl0
variable {i : Fin 3} {X : Finset (Sd Q)} (h : R.Fl0 blk i X)
include h

theorem zb0 : (cr X X).card + 2 * (R.xt X X).card ≤ 2 * (R.Z X).card := by
  have h1 := R.zb h.sat.ops h.sat.ops Subset.rfl fun s hs => (h.sat s hs).1
  have h2 : (R.bd X X).card = 0 := R.bd_empty fun s _ h1 h2 => absurd h1 h2
  omega

/-- `c1, c2, rr` belong to `X` -/
theorem mem3 : R.a i ∈ X ∧ R.B.lk (R.a i) ∈ X ∧ (R.a i).nx ∈ X := by
  have h1 := sum_three i h.k3
  have h2 := sum_kk (blk := blk) i h.sat h.sat
  have h3 := pr_le (R := R) i h.sat h.sat
  have h4 := Body.ends_le (B := R.L i) X
  rw [en_L] at h4
  have h5 := R.sp i h.sat h.ne
  have h6 := h.zb0
  by_cases k1 : R.a i ∈ X <;> by_cases k2 : R.B.lk (R.a i) ∈ X <;> by_cases k3 : (R.a i).nx ∈ X <;>
    simp only [k1, k2, k3, true_and, and_true, false_and, and_false, bn_true trivial,
      bn_false not_false] at h3 h4 h5 ⊢
  · omega
  · omega
  · omega
  · exfalso
    -- `rr` and `c2` without `c1`: two parts without crossing
    have g1 := R.sat_L i (R.armS i)
    have g2 := R.sp i (h.sat.inter g1) ⟨_, mem_inter.2 ⟨k3, R.armn i⟩⟩
    have g3 := R.sp i (h.sat.sdiff g1) ⟨_, mem_sdiff.2 ⟨k2, lka_arm i i⟩⟩
    rw [bn_false (fun h1 => k1 (mem_inter.1 h1).1),
      bn_false (fun h1 => lka_arm i i (mem_inter.1 h1).2)] at g2
    rw [bn_false (fun h1 => k1 (mem_sdiff.1 h1).1), bn_true (mem_sdiff.2 ⟨k2, lka_arm i i⟩)] at g3
    have g4 : (cr X X).card ≤ (cr (X ∩ R.arm i) (X ∩ R.arm i)).card +
        (cr (X \ R.arm i) (X \ R.arm i)).card := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro s hs
      obtain ⟨e1, e2, e3⟩ := mem_cr.1 hs
      have dirs : ∀ s ∈ X, s.nx ∈ X → s ∈ R.arm i → s.nx ∈ R.arm i := by
        intro s e2 e3 e4
        by_contra e5
        have e6 := R.armQ i s e4 e5
        rcases same_dir (s := R.a i) (t := s) e6 with (rfl | rfl) | (rfl | rfl)
        · exact k1 e2
        · exact k1 (h.sat.op_iff.1 e2)
        · rw [nx_nx] at e3; exact k1 (h.sat.op_iff.1 e3)
        · rw [← op_nx, nx_nx, op_op] at e3; exact k1 e3
      by_cases e4 : s ∈ R.arm i
      · exact mem_union_left _ (mem_cr.2 ⟨e1, mem_inter.2 ⟨e2, e4⟩,
          mem_inter.2 ⟨e3, dirs s e2 e3 e4⟩⟩)
      · refine mem_union_right _ (mem_cr.2 ⟨e1, mem_sdiff.2 ⟨e2, e4⟩,
          mem_sdiff.2 ⟨e3, fun e5 => e4 ?_⟩⟩)
        have := dirs s.nx e3 (by rw [nx_nx]; exact h.sat.op_iff.2 e2) e5
        rw [nx_nx] at this
        exact (R.armS i).op_iff.1 this
    have g5 : (R.E X).card = (R.E (X ∩ R.arm i)).card + (R.E (X \ R.arm i)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext s; simp only [mem_E, mem_union, mem_inter, mem_sdiff]; tauto
      · rw [Finset.disjoint_left]; intro s; simp only [mem_E, mem_inter, mem_sdiff]; tauto
    have g6 : (R.Z X).card = (R.Z (X ∩ R.arm i)).card + (R.Z (X \ R.arm i)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext s; simp only [mem_Z, mem_union, mem_inter, mem_sdiff]; tauto
      · rw [Finset.disjoint_left]; intro s; simp only [mem_Z, mem_inter, mem_sdiff]; tauto
    omega
  · omega
  · omega
  · omega

theorem satB : R.B.Sat X := R.sat_of_L i h.sat ⟨fun _ => h.mem3.2.1, fun _ => h.mem3.1⟩

/-- The whole count for `X`. -/
theorem num {t : Trk Q} (ht : t ∈ (R.L i).tks X) :
    (R.E X).card + (R.Z X).card + 2 * (R.xt X X).card + 2 * R.df blk i X X +
      2 * R.kk blk i X t ≤ (cr X X).card + 8 := by
  obtain ⟨k1, k2, k3⟩ := h.mem3
  have h2 := sum_kk (blk := blk) i h.sat h.sat
  have h3 := pr_le (R := R) i h.sat h.sat
  rw [bn_true ⟨k1, k2⟩, bn_true ⟨k2, k1⟩, bn_true ⟨k2, k3⟩, bn_true ⟨k3, k2⟩] at h3
  have h4 := Body.ends_le (B := R.L i) X
  rw [en_L, bn_true k1, bn_true k2] at h4
  have h6 := h.zb0
  have h7 : 3 * (((R.L i).tks X).erase t).card ≤ ∑ u ∈ ((R.L i).tks X).erase t, R.kk blk i X u := by
    have := Finset.sum_le_sum fun u (hu : u ∈ ((R.L i).tks X).erase t) => h.k3 u (mem_of_mem_erase hu)
    rw [Finset.sum_const, smul_eq_mul] at this
    omega
  have h8 := Finset.add_sum_erase _ (R.kk blk i X) ht
  have h9 := card_erase_add_one ht
  omega

theorem num0 : (R.E X).card + (R.Z X).card + 2 * (R.xt X X).card + 2 * R.df blk i X X ≤
    (cr X X).card + 2 := by
  obtain ⟨s, hs⟩ := h.ne
  have h1 := h.num (h.sat.mem_tks.2 hs)
  have h2 := h.k3 _ (h.sat.mem_tks.2 hs)
  omega

/-- In the arm part nothing is lost. -/
theorem arm_df : R.df blk i (X ∩ R.arm i) X = 0 := by
  obtain ⟨k1, k2, k3⟩ := h.mem3
  have hA : R.B.Sat (X ∩ R.arm i) := h.satB.inter (R.armS i)
  have hAi := R.sat_L i hA
  have n1 : R.a i ∉ X ∩ R.arm i := fun h1 => R.arma i i (mem_inter.1 h1).2
  have n2 : R.B.lk (R.a i) ∉ X ∩ R.arm i := fun h1 => lka_arm i i (mem_inter.1 h1).2
  have hsub : X ∩ R.arm i ⊆ X := inter_subset_left
  have h1 := sum_three (blk := blk) (W := X) i (X := X ∩ R.arm i) fun t ht => h.k3 t (by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    exact mem_image_of_mem _ (hsub hs))
  have h2 := sum_kk (blk := blk) i hAi h.sat
  have h3 := pr_le (R := R) i hAi h.sat
  rw [bn_false (fun h => n1 h.1), bn_false (fun h => n2 h.1), bn_false (fun h => n2 h.1)] at h3
  have h3' := bn_le ((R.a i).nx ∈ X ∩ R.arm i ∧ R.B.lk (R.a i) ∈ X)
  have h4 := Body.ends_le (B := R.L i) (X ∩ R.arm i)
  rw [en_L, bn_false n1, bn_false n2] at h4
  have h5 := R.sp0 i hA ⟨_, mem_inter.2 ⟨k3, R.armn i⟩⟩ n1
  have h6 := R.zb hA.ops h.sat.ops hsub fun s hs => (hA s hs).1
  have h7 := cr_split hsub
  have h8 : (R.bd (X ∩ R.arm i) X).card = 0 := R.bd_empty fun s hs hs1 hs2 => by
    have h9 := R.armQ i s (mem_inter.1 hs).2 fun h9 => hs2 (mem_inter.2 ⟨hs1, h9⟩)
    exact ⟨op (R.a i).nx, h9.symm, R.so i, hA.op_iff.2 (mem_inter.2 ⟨k3, R.armn i⟩)⟩
  omega

/-- `X` has no side in the arm of another `a j`. -/
theorem no_arm {j : Fin 3} (hij : i ≠ j) : ∀ s ∈ X, s ∉ R.arm j := by
  intro s hs hsa
  have hsub : X ∩ R.arm j ⊆ X := inter_subset_left
  have hA : R.B.Sat (X ∩ R.arm j) := h.satB.inter (R.armS j)
  have h1 := gl (blk := blk) i hA h.sat hsub ⟨s, mem_inter.2 ⟨hs, hsa⟩⟩
    (fun h1 => R.arma j i (mem_inter.1 h1).2) (fun h1 => nx_arm hij (mem_inter.1 h1).2)
    (fun t ht => h.k3 t (by
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
      exact mem_image_of_mem _ (hsub hs)))
  have h8 : (R.bd (X ∩ R.arm j) X).card = 0 := R.bd_empty fun s hs hs1 hs2 => by
    have h9 := R.armQ j s (mem_inter.1 hs).2 fun h9 => hs2 (mem_inter.2 ⟨hs1, h9⟩)
    refine ⟨op (R.a j).nx, h9.symm, R.so j, hA.op_iff.2 (mem_inter.2 ⟨?_, R.armn j⟩)⟩
    rcases same_dir (s := R.a j) (t := s) h9 with (rfl | rfl) | (rfl | rfl)
    · exact absurd (mem_inter.1 hs).2 (R.arma j j)
    · exact absurd ((R.armS j).op_iff.1 (mem_inter.1 hs).2) (R.arma j j)
    · exact (mem_inter.1 hs).1
    · exact h.sat.op_iff.1 (mem_inter.1 hs).1
  omega

end Fl0

/-! ## The two parts of a set can be coloured track by track -/

/-- In a set of tracks of the arm some track has at most two conditions. -/
theorem arm_hk (i : Fin 3) {X : Finset (Sd Q)} (hX : (R.L i).Sat X) (U : Finset (Trk Q))
    (_ : ∅ ⊆ U) (hU : U ⊆ (R.L i).tks (X ∩ R.arm i)) (hne : U ≠ ∅) :
    ∃ t ∈ U, t ∉ (∅ : Finset (Trk Q)) ∧
      (U.filter (R.AdjP i t)).card + ((R.D blk i).rel (R.kd blk i) U t).card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨Y, h1, _, h2⟩ := exists_fl0 (blk := blk) (hX.inter (R.sat_L i (R.armS i))) hU
    (ne_empty_iff_nonempty.1 hne) fun t ht => Nat.succ_le_of_lt (hc t ht (notMem_empty _))
  exact R.arma i i (mem_inter.1 (h1 h2.mem3.1)).2

/-- In a set of tracks outside the arm some track has at most two conditions. -/
theorem rest_hk (i : Fin 3) {X : Finset (Sd Q)} (hX : (R.L i).Sat X) (U : Finset (Trk Q))
    (_ : ∅ ⊆ U) (hU : U ⊆ (R.L i).tks (X \ R.arm i)) (hne : U ≠ ∅) :
    ∃ t ∈ U, t ∉ (∅ : Finset (Trk Q)) ∧
      (U.filter (R.AdjP i t)).card + ((R.D blk i).rel (R.kd blk i) U t).card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨Y, h1, _, h2⟩ := exists_fl0 (blk := blk) (hX.sdiff (R.sat_L i (R.armS i))) hU
    (ne_empty_iff_nonempty.1 hne) fun t ht => Nat.succ_le_of_lt (hc t ht (notMem_empty _))
  exact (mem_sdiff.1 (h1 h2.mem3.2.2)).2 (R.armn i)

/-- the tracks of the arm part -/
theorem mem_tks_arm {i : Fin 3} {X : Finset (Sd Q)} (hX : (R.L i).Sat X) {t : Trk Q} :
    t ∈ (R.L i).tks (X ∩ R.arm i) ↔ t ∈ (R.L i).tks X ∧ t ∈ (R.L i).tks (R.arm i) := by
  have hA := R.sat_L i (R.armS i)
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := mem_image.1 h
    exact ⟨mem_image_of_mem _ (mem_inter.1 hs).1, mem_image_of_mem _ (mem_inter.1 hs).2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 h1
    exact mem_image_of_mem _ (mem_inter.2 ⟨hs, hA.mem_tks.1 h2⟩)

/-- the tracks of the rest -/
theorem mem_tks_rest {i : Fin 3} {X : Finset (Sd Q)} (hX : (R.L i).Sat X) {t : Trk Q} :
    t ∈ (R.L i).tks (X \ R.arm i) ↔ t ∈ (R.L i).tks X ∧ t ∉ (R.L i).tks (R.arm i) := by
  have hA := R.sat_L i (R.armS i)
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := mem_image.1 h
    exact ⟨mem_image_of_mem _ (mem_sdiff.1 hs).1, fun h => (mem_sdiff.1 hs).2 (hA.mem_tks.1 h)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 h1
    exact mem_image_of_mem _ (mem_sdiff.2 ⟨hs, fun h => h2 (mem_image_of_mem _ h)⟩)

end Ring
end RightAngle
