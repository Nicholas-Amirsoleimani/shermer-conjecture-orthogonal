module

public import RightAngle.RingFour

/-! # The four-node lemma for a sealed set, and its colouring -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

theorem two_out {α : Type*} {U : Finset α} {a b c t u : α} (hU : U.card = 4) (ha : a ∈ U)
    (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : t ∈ U) (hu : u ∈ U)
    (h1 : t ≠ a) (h2 : t ≠ b) (h3 : t ≠ c) (h4 : u ≠ a) (h5 : u ≠ b) (h6 : u ≠ c) : t = u := by
  by_contra hne
  have h7 : ({t, u, a, b, c} : Finset α) ⊆ U := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h8 := card_le_card h7
  rw [card_insert_of_notMem (by simp [hne, h1, h2, h3]), card_insert_of_notMem (by simp [h4, h5, h6]),
    card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
    card_singleton] at h8
  omega

namespace Occ
variable {V ι β : Type*} {D : Occ V ι β}

theorem two_filter {b : β} {x y : ι} (h : ∀ z, (z ∈ D.E ∧ D.blk z = b) ↔ (z = x ∨ z = y)) :
    D.E.filter (fun z => D.blk z = b) = {x, y} := by
  ext z; simp only [mem_filter, mem_insert, mem_singleton]; exact h z

theorem S_two {b : β} {x y : ι} (hne : x ≠ y)
    (h : ∀ z, (z ∈ D.E ∧ D.blk z = b) ↔ (z = x ∨ z = y)) (φ : V → Col) :
    D.S φ b = φ (D.tr x) + φ (D.tr y) := by
  unfold S; rw [two_filter h, Finset.sum_pair hne]

theorem bs_two {b : β} {x y : ι} (hne : x ≠ y)
    (h : ∀ z, (z ∈ D.E ∧ D.blk z = b) ↔ (z = x ∨ z = y)) : D.bs b = 2 := by
  unfold bs; rw [two_filter h, card_pair hne]

/-- a block whose entries lie on the tracks of `T`, one on each -/
theorem S_bij {b : β} {T : Finset V} (h1 : ∀ x ∈ D.E, D.blk x = b → D.tr x ∈ T)
    (h2 : ∀ x ∈ D.E, D.blk x = b → ∀ y ∈ D.E, D.blk y = b → D.tr x = D.tr y → x = y)
    (h3 : ∀ t ∈ T, ∃ x ∈ D.E, D.blk x = b ∧ D.tr x = t) :
    (∀ φ : V → Col, D.S φ b = ∑ t ∈ T, φ t) ∧ D.bs b = T.card := by
  have k1 : ∀ x ∈ D.E.filter (fun z => D.blk z = b), D.tr x ∈ T := fun x hx =>
    h1 x (mem_filter.1 hx).1 (mem_filter.1 hx).2
  have k2 : Set.InjOn D.tr (↑(D.E.filter fun z => D.blk z = b) : Set ι) := fun x hx y hy =>
    h2 x (mem_filter.1 hx).1 (mem_filter.1 hx).2 y (mem_filter.1 hy).1 (mem_filter.1 hy).2
  have k3 : Set.SurjOn D.tr (↑(D.E.filter fun z => D.blk z = b) : Set ι) (↑T : Set V) := by
    intro t ht
    obtain ⟨x, e1, e2, e3⟩ := h3 t ht
    exact ⟨x, mem_filter.2 ⟨e1, e2⟩, e3⟩
  refine ⟨fun φ => ?_, ?_⟩
  · unfold S; exact Finset.sum_nbij D.tr k1 k2 k3 fun _ _ => rfl
  · unfold bs; exact Finset.card_nbij D.tr k1 k2 k3

end Occ

namespace Ring
open Body (Trk)
variable {Q β : Type*} [Fintype Q] {R : Ring Q} {blk : Sd Q → β}

variable (R) in
/-- the colouring of four tracks: `d` on `c1` and `c2`, `e` on `rr`, `f` on the fourth -/
def phi4 (i : Fin 3) (d e f : Col) (t : Trk Q) : Col :=
  if t = R.c1 i ∨ t = R.c2 i then d else if t = R.rr i then e else f

theorem phi4_c1 (i : Fin 3) (d e f : Col) : R.phi4 i d e f (R.c1 i) = d := ite_eq_left (Or.inl rfl)
theorem phi4_c2 (i : Fin 3) (d e f : Col) : R.phi4 i d e f (R.c2 i) = d := ite_eq_left (Or.inr rfl)

namespace Sealed
variable {i : Fin 3} {X : Finset (Sd Q)} (S : R.Sealed blk i X)
include S

theorem srv {e : Sd Q} (he : e ∈ X) (hex : e ∈ R.ex) : R.kd blk i (blk e) = .sum ∧
    (R.L i).tr e ∈ (R.D blk i).supp (blk e) ∧ (R.D blk i).supp (blk e) ⊆ (R.L i).tks X :=
  (served S.fl.sat S.df he hex).2

theorem inj {e e' : Sd Q} (he : e ∈ X) (hex : e ∈ R.ex) (hex' : e' ∈ R.ex)
    (h : (R.L i).tr e = (R.L i).tr e') (hb : blk e = blk e') : e = e' :=
  Occ.inj_of_rel (D := R.D blk i) (served S.fl.sat S.df he hex).1 hex hex' rfl h.symm hb

theorem bij {e : Sd Q} (he : e ∈ X) (hex : e ∈ R.ex) :
    (∀ φ : Trk Q → Col, (R.D4 blk i X).S φ (some (blk e)) =
      ∑ t ∈ (R.D blk i).supp (blk e), φ t) ∧
    (R.D4 blk i X).bs (some (blk e)) = ((R.D blk i).supp (blk e)).card := by
  refine Occ.S_bij ?_ ?_ ?_
  · intro x h1 h2
    obtain ⟨h3, h4, h5⟩ := blk_some h1 h2
    rw [← h5]; exact (S.srv h3 h4).2.1
  · intro x h1 h2 y k1 k2 hxy
    obtain ⟨h3, h4, h5⟩ := blk_some h1 h2
    obtain ⟨k3, k4, k5⟩ := blk_some k1 k2
    exact S.inj h3 h4 k4 hxy (h5.trans k5.symm)
  · intro t ht
    obtain ⟨x, h1, h2, h3⟩ := (R.D blk i).exists_of_mem_supp ht
    have h4 : (R.L i).tr x = t := h2
    have h5 : x ∈ X := S.fl.sat.mem_tks.1 (h4 ▸ (S.srv he hex).2.2 ht)
    refine ⟨x, mem_D4.2 (Or.inr (Or.inr ⟨h5, h1⟩)), ?_, h4⟩
    rw [blk_ex h1]; exact congrArg some h3

theorem sum_eq {e : Sd Q} (he : e ∈ X) (hex : e ∈ R.ex) (φ : Trk Q → Col) :
    (R.D4 blk i X).S φ (some (blk e)) = ∑ t ∈ (R.D blk i).supp (blk e), φ t := (S.bij he hex).1 φ

theorem card_eq {e : Sd Q} (he : e ∈ X) (hex : e ∈ R.ex) :
    (R.D4 blk i X).bs (some (blk e)) = ((R.D blk i).supp (blk e)).card := (S.bij he hex).2

theorem even_supp {e : Sd Q} (he : e ∈ X) (hex : e ∈ R.ex) :
    Even ((R.D blk i).supp (blk e)).card :=
  (R.D blk i).supp_even (kd_even (by rw [(S.srv he hex).1]; simp))

theorem ne_ends : R.B.lk (R.a i) ≠ op (R.a i).nx := by
  intro h
  have h1 := congrArg (R.L i).tr h
  rw [tr_sth] at h1
  exact rr_ne i h1.symm

omit S in
theorem mem_none (s : Sd Q) : (s ∈ (R.D4 blk i X).E ∧ (R.D4 blk i X).blk s = none) ↔
    (s = R.B.lk (R.a i) ∨ s = op (R.a i).nx) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases mem_D4.1 h1 with h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr h3
    · rw [blk_ex h3.2] at h2; exact absurd h2 (by simp)
  · intro h
    exact ⟨mem_D4.2 (by tauto), blk_none h⟩

theorem bs_none : (R.D4 blk i X).bs none = 2 := Occ.bs_two S.ne_ends mem_none

theorem cub : Occ.Cub (R.Hh i) (R.D4 blk i X) ((R.L i).tks X) ∅ := by
  have hsp : ∀ Z ⊆ (R.L i).tks X, Z.Nonempty →
      ∑ t ∈ Z, (Z.filter (R.Hh i t)).card + 2 ≤ 2 * Z.card := by
    intro Z hZ hne
    obtain ⟨Y, h1, h2, rfl⟩ := Body.exists_sides S.fl.sat hZ
    exact S.forest h2 h1 (by obtain ⟨t, ht⟩ := hne; obtain ⟨s, hs, _⟩ := mem_image.1 ht; exact ⟨s, hs⟩)
  have htr : ∀ e ∈ (R.D4 blk i X).E, (R.L i).tr e ∈ (R.L i).tks X := by
    intro e he
    rcases mem_D4.1 he with rfl | rfl | h
    · exact S.c2U
    · rw [tr_sth]; exact S.rU
    · exact mem_image_of_mem _ h.1
  refine
    { symm := S.hh_symm
      irrefl := S.hh_irrefl
      tr_mem := htr
      RU := empty_subset _
      tot := fun t ht _ => S.tot ht
      totR := fun t ht => absurd ht (notMem_empty _)
      conn := ?_
      sparse := ?_
      sparse1 := fun _ => hsp
      nodbl := ?_
      size := ?_ }
  · intro Z hZ hne hZU _
    by_contra hc
    push Not at hc
    have g1 := hsp Z hZ hne
    have g2 := hsp ((R.L i).tks X \ Z) sdiff_subset
      (sdiff_nonempty.2 fun h => hZU (subset_antisymm hZ h))
    have e1 : ∀ t ∈ Z, ((R.L i).tks X).filter (R.Hh i t) = Z.filter (R.Hh i t) := by
      intro t ht; ext u
      simp only [mem_filter]
      exact ⟨fun h => ⟨by by_contra h2; exact hc t ht u h.1 h2 h.2, h.2⟩, fun h => ⟨hZ h.1, h.2⟩⟩
    have e2 : ∀ t ∈ (R.L i).tks X \ Z, ((R.L i).tks X).filter (R.Hh i t) =
        ((R.L i).tks X \ Z).filter (R.Hh i t) := by
      intro t ht; ext u
      obtain ⟨h1, h2⟩ := mem_sdiff.1 ht
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1, fun h3 => hc u h3 t h1 h2 (S.hh_symm _ _ h.2)⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    have e3 := Finset.sum_sdiff hZ (f := fun t => (((R.L i).tks X).filter (R.Hh i t)).card)
    rw [Finset.sum_congr rfl fun t ht => congrArg card (e1 t ht),
      Finset.sum_congr rfl fun t ht => congrArg card (e2 t ht)] at e3
    have e4 := card_sdiff_add_card_eq_card hZ
    have e5 : ∑ t ∈ (R.L i).tks X, (((R.L i).tks X).filter (R.Hh i t)).card +
        ∑ t ∈ (R.L i).tks X, ((R.D4 blk i X).ends t).card = 3 * ((R.L i).tks X).card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun t ht => S.tot ht, Finset.sum_const,
        smul_eq_mul, mul_comm]
    have e6 : ∑ t ∈ (R.L i).tks X, ((R.D4 blk i X).ends t).card = (R.D4 blk i X).E.card :=
      (card_eq_sum_card_fiberwise (f := (R.L i).tr) (t := (R.L i).tks X)
        fun e he => htr e he).symm
    have e7 : (R.D4 blk i X).E.card ≤ (R.E X).card + 2 := by
      refine (card_insert_le _ _).trans ?_
      have := card_insert_le (op (R.a i).nx) (R.E X)
      omega
    obtain ⟨n1, n2, n3⟩ := S.nums
    omega
  · intro Z hZ hne
    have := hsp Z hZ hne
    rw [inter_empty, card_empty]; omega
  · intro e he e' he' h1 h2
    have h1 : (R.L i).tr e = (R.L i).tr e' := h1
    by_cases k : e = R.B.lk (R.a i) ∨ e = op (R.a i).nx
    · have k' : e' = R.B.lk (R.a i) ∨ e' = op (R.a i).nx := by
        by_contra k'
        rcases mem_D4.1 he' with h3 | h3 | h3
        · exact k' (Or.inl h3)
        · exact k' (Or.inr h3)
        · rw [blk_none k, blk_ex h3.2] at h2; exact absurd h2 (by simp)
      have h0 : R.c2 i ≠ R.rr i := (rr_ne i).symm
      rcases k with rfl | rfl <;> rcases k' with rfl | rfl
      · rfl
      · rw [tr_sth] at h1; exact absurd h1 h0
      · rw [tr_sth] at h1; exact absurd h1.symm h0
      · rfl
    · have h3 : e ∈ X ∧ e ∈ R.ex := by
        rcases mem_D4.1 he with h3 | h3 | h3
        · exact absurd (Or.inl h3) k
        · exact absurd (Or.inr h3) k
        · exact h3
      rw [blk_ex h3.2] at h2
      obtain ⟨k1, k2, k3⟩ := blk_some he' h2.symm
      exact S.inj h3.1 h3.2 k2 h1 k3.symm
  · intro e he
    by_cases k : e = R.B.lk (R.a i) ∨ e = op (R.a i).nx
    · rcases k with rfl | rfl
      · exact ⟨op (R.a i).nx, mem_D4.2 (Or.inr (Or.inl rfl)), S.ne_ends.symm, by
          rw [blk_none (Or.inl rfl), blk_none (Or.inr rfl)]⟩
      · exact ⟨R.B.lk (R.a i), mem_D4.2 (Or.inl rfl), S.ne_ends, by
          rw [blk_none (Or.inl rfl), blk_none (Or.inr rfl)]⟩
    · have h3 : e ∈ X ∧ e ∈ R.ex := by
        rcases mem_D4.1 he with h3 | h3 | h3
        · exact absurd (Or.inl h3) k
        · exact absurd (Or.inr h3) k
        · exact h3
      have h4 := S.even_supp h3.1 h3.2
      obtain ⟨_, h5, h6⟩ := S.srv h3.1 h3.2
      obtain ⟨u, hu, hne⟩ : ∃ u ∈ (R.D blk i).supp (blk e), u ≠ (R.L i).tr e := by
        by_contra hc
        push Not at hc
        have : (R.D blk i).supp (blk e) = {(R.L i).tr e} :=
          eq_singleton_iff_unique_mem.2 ⟨h5, hc⟩
        rw [this, card_singleton] at h4
        exact absurd h4 (by decide)
      obtain ⟨x, k1, k2, k3⟩ := (R.D blk i).exists_of_mem_supp hu
      have k4 : (R.L i).tr x = u := k2
      refine ⟨x, mem_D4.2 (Or.inr (Or.inr ⟨S.fl.sat.mem_tks.1 (k4 ▸ h6 hu), k1⟩)), ?_, ?_⟩
      · rintro rfl; exact hne k4.symm
      · rw [blk_ex h3.2, blk_ex k1]; exact congrArg some k3

/-- all blocks of `D4` have even size -/
theorem even_D4 : ∀ e ∈ (R.D4 blk i X).E, Even ((R.D4 blk i X).bs ((R.D4 blk i X).blk e)) := by
  intro e he
  by_cases k : e = R.B.lk (R.a i) ∨ e = op (R.a i).nx
  · rw [blk_none k, S.bs_none]; decide
  · rcases mem_D4.1 he with h3 | h3 | h3
    · exact absurd (Or.inl h3) k
    · exact absurd (Or.inr h3) k
    · rw [blk_ex h3.2, S.card_eq h3.1 h3.2]; exact S.even_supp h3.1 h3.2

/-- so the exception with three nodes is impossible -/
theorem not_exc3 : ¬ Occ.Exc3 (R.Hh i) (R.D4 blk i X) ((R.L i).tks X) := by
  intro h
  obtain ⟨e, he, h2⟩ := h.odd
  have := S.even_D4 e he
  rw [h2] at this
  exact absurd this (by decide)

/-- a colouring that gives no block of `D4` the sum 0 is good at level `i` -/
theorem good_of_ne {φ : Trk Q → Col} (h0 : ∀ t ∈ (R.L i).tks X, φ t ≠ 0)
    (hp : ∀ t ∈ (R.L i).tks X, ∀ u ∈ (R.L i).tks X, R.Hh i t u → φ t ≠ φ u)
    (hb : ∀ e ∈ (R.D4 blk i X).E, (R.D4 blk i X).S φ ((R.D4 blk i X).blk e) ≠ 0) :
    (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks X) φ := by
  have hcr : φ (R.c2 i) ≠ φ (R.rr i) := by
    have h1 := hb _ (mem_D4.2 (Or.inl rfl) : R.B.lk (R.a i) ∈ (R.D4 blk i X).E)
    rw [blk_none (Or.inl rfl)] at h1
    rw [Occ.S_two S.ne_ends mem_none] at h1
    have h3 : (R.D4 blk i X).tr (op (R.a i).nx) = R.rr i := tr_sth i
    rw [h3] at h1
    exact col_add_ne_zero.1 h1
  refine ⟨h0, ?_, ?_⟩
  · intro t ht u hu htu
    rcases htu with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hp t ht u hu (Or.inl h1)
    · exact hp t ht u hu (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact hp t ht u hu (Or.inr (Or.inr ⟨h1, h2⟩))
    · rw [h1, h2]; exact hcr
    · rw [h1, h2]; exact hcr.symm
  · intro b
    rcases kd_or (R := R) (blk := blk) i b with hk | hk | hk <;> rw [hk]
    · rintro ⟨t, ht⟩ h2
      obtain ⟨x, k1, k2, k3⟩ := (R.D blk i).exists_of_mem_supp ht
      have k4 : (R.L i).tr x = t := k2
      have k3 : blk x = b := k3
      have k5 : x ∈ X := S.fl.sat.mem_tks.1 (k4 ▸ h2 ht)
      have k6 := hb x (mem_D4.2 (Or.inr (Or.inr ⟨k5, k1⟩)))
      rw [blk_ex k1, S.sum_eq k5 k1, k3] at k6
      exact k6
    · rintro ⟨t, ht⟩
      exfalso
      obtain ⟨h1, h2⟩ := mem_inter.1 ht
      obtain ⟨x, k1, k2, k3⟩ := (R.D blk i).exists_of_mem_dbl h1
      have k4 : (R.L i).tr x = t := k2
      have k3 : blk x = b := k3
      have k6 := (S.srv (S.fl.sat.mem_tks.1 (k4 ▸ h2)) k1).1
      rw [k3, hk] at k6
      exact absurd k6 (by simp)
    · trivial

/-- **A solution of `D4` is good at level `i`.** -/
theorem good_of_sol {a b : Col} {φ : Trk Q → Col}
    (h : (R.D4 blk i X).Sol (R.Hh i) ((R.L i).tks X) ∅ a b φ) :
    (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks X) φ := S.good_of_ne h.ne0 h.prop h.bl

/-- the same for a colouring that is only known to be good for "all blocks sum" -/
theorem good_of_sum {φ : Trk Q → Col}
    (h : (R.D4 blk i X).GoodOn (R.Hh i) (fun _ => .sum) ((R.L i).tks X) φ) :
    (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks X) φ := by
  refine S.good_of_ne h.ne0 h.prop fun e he => ?_
  refine h.sum_ne rfl ⟨(R.D4 blk i X).tr e, ?_⟩ (Occ.supp_subset S.cub.tr_mem _)
  rw [Occ.mem_supp, S.cub.cnt_eq_one he]
  decide

/-- **Four tracks**, if the set cannot be coloured. -/
theorem exc_of (no : ¬ ∃ φ, (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks X) φ) :
    Occ.Exc4 (R.Hh i) (R.D4 blk i X) ((R.L i).tks X) := by
  have h10 : ((1, 0) : Col) ≠ (0, 1) := by decide
  have h11 : ((1, 0) : Col) ≠ 0 := by decide
  have h12 : ((0, 1) : Col) ≠ 0 := by decide
  rcases Occ.Cub.five h10 h11 h12 S.cub ⟨_, S.c1U⟩ S.even_D4 with ⟨φ, h⟩ | h
  · exact absurd ⟨φ, S.good_of_sol h⟩ no
  · exact h

/-- every exit has one partner -/
theorem partner (hE : Occ.Exc4 (R.Hh i) (R.D4 blk i X) ((R.L i).tks X)) {e : Sd Q} (he : e ∈ X)
    (hex : e ∈ R.ex) : ∃ e' ∈ X, e' ∈ R.ex ∧
    blk e' = blk e ∧ (R.L i).tr e' ≠ (R.L i).tr e ∧ ¬ R.Hh i ((R.L i).tr e) ((R.L i).tr e') ∧
    ∀ x ∈ X, x ∈ R.ex → blk x = blk e → x = e ∨ x = e' := by
  obtain ⟨e', h1, h2, h3, h4, h5⟩ := Occ.Cub.exc4_partner S.cub hE
    (mem_D4.2 (Or.inr (Or.inr ⟨he, hex⟩)) : e ∈ (R.D4 blk i X).E)
  rw [blk_ex hex] at h2
  obtain ⟨k1, k2, k3⟩ := blk_some h1 h2
  refine ⟨e', k1, k2, k3, h3, h4, fun x hx hx1 hx2 => ?_⟩
  exact h5 x (mem_D4.2 (Or.inr (Or.inr ⟨hx, hx1⟩))) (by rw [blk_ex hex, blk_ex hx1, hx2])

/-- **The colouring of a sealed set with four tracks**, `c1` and `c2` in one axis. -/
theorem four (hE : Occ.Exc4 (R.Hh i) (R.D4 blk i X) ((R.L i).tks X)) {d e f : Col} (hd : d ≠ 0)
    (he : e ≠ 0) (hf : f ≠ 0) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    (∀ t ∈ (R.L i).tks X, R.phi4 i d e f t ≠ 0) ∧
      (∀ t ∈ (R.L i).tks X, ∀ u ∈ (R.L i).tks X, (R.L i).Adj t u →
        R.phi4 i d e f t ≠ R.phi4 i d e f u) ∧
      ∀ x ∈ X, x ∈ R.ex → ∑ t ∈ (R.D blk i).supp (blk x), R.phi4 i d e f t ≠ 0 := by
  let φ : Trk Q → Col := R.phi4 i d e f
  have n1 := S.fl.loop
  have n2 := S.rr_c1
  have n3 := rr_ne (R := R) i
  -- equal colours: equal tracks or `c1, c2`
  have key : ∀ t ∈ (R.L i).tks X, ∀ u ∈ (R.L i).tks X, φ t = φ u → t = u ∨
      (t = R.c1 i ∧ u = R.c2 i) ∨ (t = R.c2 i ∧ u = R.c1 i) := by
    intro t ht u hu h
    simp only [φ, phi4] at h
    by_cases a1 : t = R.c1 i ∨ t = R.c2 i <;> by_cases a2 : u = R.c1 i ∨ u = R.c2 i
    · rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> simp
    · rw [ite_eq_left a1, ite_eq_right a2] at h
      split_ifs at h
      · exact absurd h hde
      · exact absurd h hdf
    · rw [ite_eq_left a2, ite_eq_right a1] at h
      split_ifs at h
      · exact absurd h.symm hde
      · exact absurd h.symm hdf
    · rw [ite_eq_right a1, ite_eq_right a2] at h
      by_cases b1 : t = R.rr i <;> by_cases b2 : u = R.rr i
      · exact Or.inl (b1.trans b2.symm)
      · rw [ite_eq_left b1, ite_eq_right b2] at h; exact absurd h hef
      · rw [ite_eq_left b2, ite_eq_right b1] at h; exact absurd h.symm hef
      · push Not at a1 a2
        exact Or.inl (two_out hE.card S.c1U S.c2U S.rU n1 n2.symm n3.symm ht hu a1.1 a1.2 b1
          a2.1 a2.2 b2)
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    unfold phi4
    split_ifs <;> assumption
  · intro t ht u hu h1 h2
    rcases key t ht u hu h2 with h3 | h3
    · rw [h3] at h1; exact (R.tree i).irrefl u h1
    · exact S.noboth ht hu h1 (by unfold Ext; tauto)
  · intro x hx hx1
    rw [← S.sum_eq hx hx1]
    obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := S.partner hE hx hx1
    have hne : x ≠ y := by rintro rfl; exact h4 rfl
    have h7 : ∀ z, (z ∈ (R.D4 blk i X).E ∧ (R.D4 blk i X).blk z = some (blk x)) ↔
        (z = x ∨ z = y) := by
      intro z
      constructor
      · rintro ⟨k1, k2⟩
        obtain ⟨k3, k4, k5⟩ := blk_some k1 k2
        exact h6 z k3 k4 k5
      · rintro (rfl | rfl)
        · exact ⟨mem_D4.2 (Or.inr (Or.inr ⟨hx, hx1⟩)), blk_ex hx1⟩
        · exact ⟨mem_D4.2 (Or.inr (Or.inr ⟨h1, h2⟩)), by rw [blk_ex h2, h3]⟩
    rw [Occ.S_two hne h7, col_add_ne_zero]
    intro h8
    rcases key _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ h1) h8 with h9 | h9
    · exact h4 h9.symm
    · exact h5 (Or.inr h9)

end Sealed
end Ring
end RightAngle
