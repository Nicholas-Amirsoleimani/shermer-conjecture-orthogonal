module

public import Rooms.Mountain

/-!
# The sweep: every room in general position has a cutting (Theorem 1 of the text)

`Layout c σ`: a room in general position, given by the places `c` of its walls and the permutation
`σ`; the horizontal edge `b E → w (σ E)` has the height `c.YB E`.  A floor is directed to the
right, a ceiling to the left.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Rooms
namespace Pos
variable {W : Type*} [Fintype W] [DecidableEq W] (c : Pos W)

/-- (Floors) - (ceilings) of `D` that lie over the abscissa `x`. -/
noncomputable def cnt (σ : Equiv.Perm W) (D : Finset W) (x : ℝ) : ℤ :=
  ∑ E ∈ D, ((if c.X E < x then 1 else 0) - (if c.X (σ E) < x then 1 else 0))

/-- A room in general position.  `floor`, `ceil`: on every vertical line that meets no wall the
horizontal edges are floors and ceilings in turn, beginning with a floor. -/
structure Layout (σ : Equiv.Perm W) : Prop where
  injX : Function.Injective c.X
  injY : Function.Injective c.YB
  hor : ∀ E, c.YW (σ E) = c.YB E
  ne : ∀ E, σ E ≠ E
  floor : ∀ E x, (∀ F, c.X F ≠ x) → c.X E < x → x < c.X (σ E) →
    c.cnt σ (Finset.univ.filter fun F => c.YB F < c.YB E) x = 0
  ceil : ∀ E x, (∀ F, c.X F ≠ x) → c.X (σ E) < x → x < c.X E →
    c.cnt σ (Finset.univ.filter fun F => c.YB F < c.YB E) x = 1

/-- `x` lies between walls of the list `l`. -/
def Btw (l : List W) (x : ℝ) : Prop := (∃ y ∈ l, c.X y < x) ∧ ∃ y ∈ l, x < c.X y

/-- The state of the sweep when the horizontal edges in `D` are done: `C` = the chains. -/
structure Inv (σ0 : Equiv.Perm W) (D : Finset W) (σ : Equiv.Perm W) (C : Set (List W)) : Prop where
  low : ∀ E ∈ D, ∀ F, F ∉ D → c.YB E < c.YB F
  sep : ∀ l ∈ C, ∀ l' ∈ C, l ≠ l' →
    (∀ x ∈ l, ∀ y ∈ l', c.X x < c.X y) ∨ (∀ x ∈ l, ∀ y ∈ l', c.X y < c.X x)
  srt : ∀ l ∈ C, c.Sorted l
  fol : ∀ l ∈ C, Follows σ l
  mtn : ∀ l ∈ C, ∀ E, E ∉ D → c.Mtn (c.YB E) l
  st : ∀ l ∈ C, ∀ E ∈ l, (E ∈ D ↔ E ∉ l.getLast?) ∧ (σ0.symm E ∈ D ↔ E ∉ l.head?)
  two : ∀ l ∈ C, ∀ E ∈ l.head?, E ∉ l.getLast?
  out : ∀ E, (∀ l ∈ C, E ∉ l) → (E ∈ D ↔ σ0.symm E ∈ D)
  new : ∀ E, E ∉ D → σ E = σ0 E
  fin : ∀ E ∈ D, (∀ l ∈ C, E ∉ l) → σ E = E
  cov : ∀ x, (∀ F, c.X F ≠ x) → (c.cnt σ0 D x = 1 ∧ ∃ l ∈ C, c.Btw l x) ∨
    (c.cnt σ0 D x = 0 ∧ ∀ l ∈ C, ¬ c.Btw l x)

variable {c}

theorem exists_right (a : ℝ) : ∃ x, a < x ∧ ∀ y, a < c.X y → x < c.X y := by
  by_cases h : (Finset.univ.filter fun y => a < c.X y).Nonempty
  · obtain ⟨z, hz, hz'⟩ := Finset.exists_min_image _ c.X h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
    exact ⟨(a + c.X z) / 2, by linarith, fun y hy => by have := hz' y hy; linarith⟩
  · refine ⟨a + 1, by linarith, fun y hy => absurd ⟨y, ?_⟩ h⟩
    simpa using hy

theorem exists_left (a : ℝ) : ∃ x, x < a ∧ ∀ y, c.X y < a → c.X y < x := by
  by_cases h : (Finset.univ.filter fun y => c.X y < a).Nonempty
  · obtain ⟨z, hz, hz'⟩ := Finset.exists_max_image _ c.X h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
    exact ⟨(a + c.X z) / 2, by linarith, fun y hy => by have := hz' y hy; linarith⟩
  · refine ⟨a - 1, by linarith, fun y hy => absurd ⟨y, ?_⟩ h⟩
    simpa using hy

theorem cnt_insert {σ : Equiv.Perm W} {D : Finset W} {E : W} (h : E ∉ D) (x : ℝ) :
    c.cnt σ (insert E D) x = c.cnt σ D x +
      ((if c.X E < x then 1 else 0) - (if c.X (σ E) < x then 1 else 0)) := by
  rw [cnt, Finset.sum_insert h, add_comm]; rfl

theorem Inv.start (σ0 : Equiv.Perm W) : c.Inv σ0 ∅ σ0 ∅ := by
  constructor <;> simp [cnt]

theorem Inv.finish {σ0 σ : Equiv.Perm W} {C : Set (List W)} (h : c.Inv σ0 Finset.univ σ C) :
    σ = 1 := by
  ext E
  refine h.fin E (Finset.mem_univ _) fun l hl hE => ?_
  obtain ⟨F, hF⟩ : ∃ F, F ∈ l.getLast? :=
    ⟨l.getLast (List.ne_nil_of_mem hE), List.getLast?_eq_some_getLast _⟩
  exact ((h.st l hl F (List.mem_of_mem_getLast? hF)).1.1 (Finset.mem_univ _)) hF

section Step
variable {σ0 : Equiv.Perm W} (hL : c.Layout σ0) {D : Finset W} {σ : Equiv.Perm W}
  {C : Set (List W)} (h : c.Inv σ0 D σ C) {E : W} (hE : E ∉ D)
  (hmin : ∀ F, F ∉ D → c.YB E ≤ c.YB F)

include hL h hE hmin

theorem Inv.filter_eq : (Finset.univ.filter fun F => c.YB F < c.YB E) = D := by
  ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h' => by_contra fun h'' => absurd (hmin F h'') (not_le.2 h'), fun h' => h.low F h' E hE⟩

theorem Inv.above {F : W} (hF : F ∉ insert E D) : c.YB E < c.YB F := by
  simp only [Finset.mem_insert, not_or] at hF
  exact lt_of_le_of_ne (hmin F hF.2) fun e => hF.1 (hL.injY e.symm)

theorem Inv.low' : ∀ F ∈ insert E D, ∀ K, K ∉ insert E D → c.YB F < c.YB K := by
  intro F hF K hK
  have hEK := Inv.above hL h hE hmin hK
  rcases Finset.mem_insert.1 hF with rfl | hF
  · exact hEK
  · exact (h.low F hF E hE).trans hEK

theorem Inv.unique {l l' : List W} (hl : l ∈ C) (hl' : l' ∈ C) {y : W} (hy : y ∈ l) (hy' : y ∈ l') :
    l = l' := by
  by_contra hne
  rcases h.sep l hl l' hl' hne with e | e
  · exact lt_irrefl _ (e y hy y hy')
  · exact lt_irrefl _ (e y hy y hy')

/-- A horizontal floor: two chains (or new walls) are joined. -/
theorem Inv.floorStep (hfl : c.X E < c.X (σ0 E)) : ∃ C', c.Inv σ0 (insert E D) σ C' := by
  set G := σ0 E with hG
  have hGE : G ≠ E := hL.ne E
  have hsG : σ0.symm G = E := by simp [hG]
  have hsym : ∀ y, y ≠ G → σ0.symm y ≠ E := fun y hy e => hy (by rw [hG, ← e]; simp)
  have hz : ∀ x, (∀ F, c.X F ≠ x) → c.X E < x → x < c.X G → ∀ l ∈ C, ¬ c.Btw l x := by
    intro x hx h1 h2
    have := hL.floor E x hx h1 h2
    rw [Inv.filter_eq hL h hE hmin] at this
    rcases h.cov x hx with h' | h'
    · omega
    · exact h'.2
  have hside : ∀ l ∈ C, (∀ y ∈ l, c.X y ≤ c.X E) ∨ (∀ y ∈ l, c.X G ≤ c.X y) := by
    intro l hl
    have k1 : ∀ y ∈ l, c.X y ≤ c.X E ∨ c.X G ≤ c.X y := by
      intro y hy
      by_contra hcon
      push Not at hcon
      by_cases hh : y ∈ l.head?
      · have hla := h.two l hl y hh
        obtain ⟨R, hR⟩ : ∃ R, R ∈ l.getLast? :=
          ⟨l.getLast (List.ne_nil_of_mem hy), List.getLast?_eq_some_getLast _⟩
        have hyR : c.X y < c.X R := by
          rcases (h.srt l hl).le_last hR y hy with e | e
          · exact absurd (e ▸ hR) hla
          · exact e
        obtain ⟨x, hx1, hx2⟩ := exists_right (c := c) (c.X y)
        refine hz x ?_ (hcon.1.trans hx1) (hx2 _ hcon.2) l hl
          ⟨⟨y, hy, hx1⟩, R, List.mem_of_mem_getLast? hR, hx2 R hyR⟩
        rintro F rfl
        exact lt_irrefl _ (hx2 F hx1)
      · obtain ⟨R, hR⟩ : ∃ R, R ∈ l.head? :=
          ⟨l.head (List.ne_nil_of_mem hy), List.head?_eq_some_head _⟩
        have hyR : c.X R < c.X y := by
          rcases (h.srt l hl).head_le hR y hy with e | e
          · exact absurd (e ▸ hR) hh
          · exact e
        obtain ⟨x, hx1, hx2⟩ := exists_left (c := c) (c.X y)
        refine hz x ?_ (hx2 _ hcon.1) (hx1.trans hcon.2) l hl
          ⟨⟨R, List.mem_of_mem_head? hR, hx2 R hyR⟩, y, hy, hx1⟩
        rintro F rfl
        exact lt_irrefl _ (hx2 F hx1)
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨y1, hy1, e1⟩, y2, hy2, e2⟩ := hcon
    have e1' := (k1 y1 hy1).resolve_left (not_le.2 e1)
    have e2' := (k1 y2 hy2).resolve_right (not_le.2 e2)
    obtain ⟨x, hx1, hx2⟩ := exists_right (c := c) (c.X E)
    refine hz x ?_ hx1 (hx2 _ hfl) l hl
      ⟨⟨y2, hy2, e2'.trans_lt hx1⟩, y1, hy1, (hx2 _ hfl).trans_le e1'⟩
    rintro F rfl
    exact lt_irrefl _ (hx2 F hx1)
  -- the left part
  obtain ⟨A, hA, hEA⟩ : ∃ A : List W, (A ∈ C ∨ (A = [E] ∧ ∀ l ∈ C, E ∉ l)) ∧ E ∈ A.getLast? := by
    by_cases hex : ∃ l ∈ C, E ∈ l
    · obtain ⟨l, hl, hEl⟩ := hex
      refine ⟨l, .inl hl, ?_⟩
      by_contra hcon
      exact hE ((h.st l hl E hEl).1.2 hcon)
    · push Not at hex
      exact ⟨[E], .inr ⟨rfl, hex⟩, by simp⟩
  have hGD : σ0.symm G ∉ D := by rw [hsG]; exact hE
  obtain ⟨B, hB, hGB⟩ : ∃ B : List W, (B ∈ C ∨ (B = [G] ∧ ∀ l ∈ C, G ∉ l)) ∧ G ∈ B.head? := by
    by_cases hex : ∃ l ∈ C, G ∈ l
    · obtain ⟨l, hl, hEl⟩ := hex
      refine ⟨l, .inl hl, ?_⟩
      by_contra hcon
      exact hGD ((h.st l hl G hEl).2.2 hcon)
    · push Not at hex
      exact ⟨[G], .inr ⟨rfl, hex⟩, by simp⟩
  have hEA' := List.mem_of_mem_getLast? hEA
  have hGB' := List.mem_of_mem_head? hGB
  have hAn := List.ne_nil_of_mem hEA'
  have hBn := List.ne_nil_of_mem hGB'
  have sA : c.Sorted A := by
    rcases hA with hA | ⟨rfl, _⟩
    · exact h.srt A hA
    · exact List.pairwise_singleton _ _
  have sB : c.Sorted B := by
    rcases hB with hB | ⟨rfl, _⟩
    · exact h.srt B hB
    · exact List.pairwise_singleton _ _
  have hAE : ∀ y ∈ A, c.X y ≤ c.X E := fun y hy =>
    (sA.le_last hEA y hy).elim (fun e => e ▸ le_rfl) le_of_lt
  have hBG : ∀ y ∈ B, c.X G ≤ c.X y := fun y hy =>
    (sB.head_le hGB y hy).elim (fun e => e ▸ le_rfl) le_of_lt
  have sAB : ∀ x ∈ A, ∀ y ∈ B, c.X x < c.X y := fun x hx y hy =>
    ((hAE x hx).trans_lt hfl).trans_le (hBG y hy)
  have hdis : ∀ y ∈ A, y ∉ B := fun y hy hy' => lt_irrefl _ (sAB y hy y hy')
  have fA : Follows σ A := by
    rcases hA with hA | ⟨rfl, _⟩
    · exact h.fol A hA
    · exact .singleton _
  have fB : Follows σ B := by
    rcases hB with hB | ⟨rfl, _⟩
    · exact h.fol B hB
    · exact .singleton _
  have mA : c.Mtn (c.YB E) A := by
    rcases hA with hA | ⟨rfl, _⟩
    · exact h.mtn A hA E hE
    · exact .single _ _
  have mB : c.Mtn (c.YB E) B := by
    rcases hB with hB | ⟨rfl, _⟩
    · exact h.mtn B hB E hE
    · exact .single _ _
  have hEl : ∀ y, y ∈ (A ++ B).getLast? ↔ y ∈ B.getLast? := fun y => mem_getLast?_append hBn
  have hHd : ∀ y, y ∈ (A ++ B).head? ↔ y ∈ A.head? := fun y => mem_head?_append hAn
  have uA : ∀ l ∈ C, E ∈ l → l = A := by
    intro l hl hyl
    rcases hA with hA | ⟨rfl, hA⟩
    · exact Inv.unique hL h hE hmin hl hA hyl hEA'
    · exact absurd hyl (hA l hl)
  have uB : ∀ l ∈ C, G ∈ l → l = B := by
    intro l hl hyl
    rcases hB with hB | ⟨rfl, hB⟩
    · exact Inv.unique hL h hE hmin hl hB hyl hGB'
    · exact absurd hyl (hB l hl)
  have hsepAB : ∀ l ∈ C, E ∉ l → G ∉ l →
      (∀ x ∈ l, ∀ y ∈ A ++ B, c.X x < c.X y) ∨ (∀ x ∈ l, ∀ y ∈ A ++ B, c.X y < c.X x) := by
    intro l hl hEl hGl
    rcases hside l hl with hs | hs
    · left
      have hs' : ∀ y ∈ l, c.X y < c.X E := fun y hy =>
        lt_of_le_of_ne (hs y hy) fun e => hEl (hL.injX e ▸ hy)
      intro x hx y hy
      rcases List.mem_append.1 hy with hy | hy
      · rcases hA with hA | ⟨rfl, _⟩
        · rcases h.sep l hl A hA (fun e => hEl (e ▸ hEA')) with e | e
          · exact e x hx y hy
          · exact absurd (e x hx E hEA') (lt_asymm (hs' x hx))
        · simp at hy; subst hy; exact hs' x hx
      · exact ((hs' x hx).trans hfl).trans_le (hBG y hy)
    · right
      have hs' : ∀ y ∈ l, c.X G < c.X y := fun y hy =>
        lt_of_le_of_ne (hs y hy) fun e => hGl (hL.injX e.symm ▸ hy)
      intro x hx y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ((hAE y hy).trans_lt hfl).trans (hs' x hx)
      · rcases hB with hB | ⟨rfl, _⟩
        · rcases h.sep l hl B hB (fun e => hGl (e ▸ hGB')) with e | e
          · exact absurd (e x hx G hGB') (lt_asymm (hs' x hx))
          · exact e x hx y hy
        · simp at hy; subst hy; exact hs' x hx
  have hnot : ∀ y, (∀ l ∈ {l | l ∈ C ∧ E ∉ l ∧ G ∉ l} ∪ {A ++ B}, y ∉ l) →
      y ∉ A ∧ y ∉ B ∧ ∀ l ∈ C, y ∉ l := by
    intro y hy
    have h1 := hy (A ++ B) (by simp)
    simp only [List.mem_append, not_or] at h1
    refine ⟨h1.1, h1.2, fun l hl hyl => ?_⟩
    by_cases e1 : E ∈ l
    · exact h1.1 (uA l hl e1 ▸ hyl)
    by_cases e2 : G ∈ l
    · exact h1.2 (uB l hl e2 ▸ hyl)
    exact hy l (.inl ⟨hl, e1, e2⟩) hyl
  refine ⟨{l | l ∈ C ∧ E ∉ l ∧ G ∉ l} ∪ {A ++ B}, ⟨Inv.low' hL h hE hmin, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩⟩
  · rintro l (⟨hl, hl1, hl2⟩ | rfl) l' (⟨hl', hl1', hl2'⟩ | rfl) hne
    · exact h.sep l hl l' hl' hne
    · exact hsepAB l hl hl1 hl2
    · rcases hsepAB l' hl' hl1' hl2' with e | e
      · exact .inr fun x hx y hy => e y hy x hx
      · exact .inl fun x hx y hy => e y hy x hx
    · exact absurd rfl hne
  · rintro l (⟨hl, hl1, hl2⟩ | rfl)
    · exact h.srt l hl
    · exact List.pairwise_append.2 ⟨sA, sB, sAB⟩
  · rintro l (⟨hl, hl1, hl2⟩ | rfl)
    · exact h.fol l hl
    · refine fA.append fB fun x hx y hy => ?_
      rw [Option.mem_unique hx hEA, Option.mem_unique hy hGB, h.new E hE]
  · rintro l (⟨hl, hl1, hl2⟩ | rfl) F hF
    · exact h.mtn l hl F fun e => hF (Finset.mem_insert_of_mem e)
    · have := Inv.above hL h hE hmin hF
      have hh : c.YW G = c.YB E := hL.hor E
      exact .join hEA hGB this (hh ▸ this) hfl (.inl hh.symm) mA (hh.symm ▸ mB)
  · rintro l (⟨hl, hl1, hl2⟩ | rfl) y hy
    · have e1 : y ≠ E := fun e => hl1 (e ▸ hy)
      have e2 := hsym y fun e => hl2 (e ▸ hy)
      have := h.st l hl y hy
      simp only [Finset.mem_insert, e1, e2, false_or]
      exact this
    · rw [hEl, hHd]
      rcases List.mem_append.1 hy with hy | hy
      · have hyB := hdis y hy
        have e2 := hsym y fun e => hyB (e ▸ hGB')
        have e3 : y ∉ B.getLast? := fun e => hyB (List.mem_of_mem_getLast? e)
        simp only [Finset.mem_insert, e2, false_or, e3, not_false_eq_true, iff_true]
        rcases hA with hA | ⟨rfl, hA⟩
        · refine ⟨?_, (h.st A hA y hy).2⟩
          by_cases e : y = E
          · exact .inl e
          · exact .inr ((h.st A hA y hy).1.2 fun e' => e (Option.mem_unique e' hEA))
        · simp at hy; subst hy
          refine ⟨.inl rfl, ?_⟩
          simp only [List.head?_cons, Option.mem_def, not_true_eq_false, iff_false]
          rw [← h.out y hA]; exact hE
      · have hyA : y ∉ A := fun e => hdis y e hy
        have e1 : y ≠ E := fun e => hyA (e ▸ hEA')
        have e3 : y ∉ A.head? := fun e => hyA (List.mem_of_mem_head? e)
        simp only [Finset.mem_insert, e1, false_or, e3, not_false_eq_true, iff_true]
        rcases hB with hB | ⟨rfl, hB⟩
        · refine ⟨(h.st B hB y hy).1, ?_⟩
          by_cases e : y = G
          · subst e; exact .inl hsG
          · exact .inr ((h.st B hB y hy).2.2 fun e' => e (Option.mem_unique e' hGB))
        · simp at hy; subst hy
          refine ⟨?_, .inl hsG⟩
          simp only [List.getLast?_singleton, Option.mem_def, not_true_eq_false, iff_false]
          rw [h.out _ hB]; exact hGD
  · rintro l (⟨hl, hl1, hl2⟩ | rfl) y hy
    · exact h.two l hl y hy
    · rw [hEl]; rw [hHd] at hy
      exact fun e => hdis y (List.mem_of_mem_head? hy) (List.mem_of_mem_getLast? e)
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := hnot y hy
    have e1 : y ≠ E := fun e => h1 (e ▸ hEA')
    have e2 := hsym y fun e => h2 (e ▸ hGB')
    simp only [Finset.mem_insert, e1, e2, false_or]
    exact h.out y h3
  · intro y hy
    exact h.new y fun e => hy (Finset.mem_insert_of_mem e)
  · intro y hy hy'
    obtain ⟨h1, h2, h3⟩ := hnot y hy'
    have e1 : y ≠ E := fun e => h1 (e ▸ hEA')
    exact h.fin y ((Finset.mem_insert.1 hy).resolve_left e1) h3
  · intro x hx
    rw [cnt_insert hE, ← hG]
    rcases lt_or_gt_of_ne (hx E) with e1 | e1
    · rcases lt_or_gt_of_ne (hx G) with e2 | e2
      · -- right of both
        simp only [e1, e2, ite_true, sub_self, add_zero]
        rcases h.cov x hx with ⟨h1, l, hl, hlx⟩ | ⟨h1, h2⟩
        · refine .inl ⟨h1, ?_⟩
          by_cases k1 : E ∈ l
          · obtain ⟨_, y, hy, hy'⟩ := hlx
            exact absurd (hAE y (uA l hl k1 ▸ hy)) (not_le.2 (e1.trans hy'))
          by_cases k2 : G ∈ l
          · obtain ⟨_, y, hy, hy'⟩ := hlx
            exact ⟨_, .inr rfl, ⟨G, by simp [hGB'], e2⟩, y,
              List.mem_append_right _ (uB l hl k2 ▸ hy), hy'⟩
          · exact ⟨l, .inl ⟨hl, k1, k2⟩, hlx⟩
        · refine .inr ⟨h1, ?_⟩
          rintro l (⟨hl, _⟩ | rfl)
          · exact h2 l hl
          · rintro ⟨_, y, hy, hy'⟩
            rcases List.mem_append.1 hy with hy | hy
            · exact absurd (hAE y hy) (not_le.2 (e1.trans hy'))
            · rcases hB with hB | ⟨rfl, _⟩
              · exact h2 B hB ⟨⟨G, hGB', e2⟩, y, hy, hy'⟩
              · simp at hy; subst hy; exact lt_asymm e2 hy'
      · simp only [e1, ite_true, not_lt.2 e2.le, ite_false, sub_zero]
        have h0 := hL.floor E x hx e1 e2
        rw [Inv.filter_eq hL h hE hmin] at h0
        rw [h0]
        exact .inl ⟨by norm_num, _, .inr rfl, ⟨E, by simp [hEA'], e1⟩, G, by simp [hGB'], e2⟩
    · have e2 := e1.trans hfl
      simp only [not_lt.2 e1.le, not_lt.2 e2.le, ite_false, sub_self, add_zero]
      rcases h.cov x hx with ⟨h1, l, hl, hlx⟩ | ⟨h1, h2⟩
      · refine .inl ⟨h1, ?_⟩
        by_cases k2 : G ∈ l
        · obtain ⟨⟨y, hy, hy'⟩, _⟩ := hlx
          exact absurd (hBG y (uB l hl k2 ▸ hy)) (not_le.2 (hy'.trans e2))
        by_cases k1 : E ∈ l
        · obtain ⟨⟨y, hy, hy'⟩, _⟩ := hlx
          exact ⟨_, .inr rfl, ⟨y, List.mem_append_left _ (uA l hl k1 ▸ hy), hy'⟩, E,
            by simp [hEA'], e1⟩
        · exact ⟨l, .inl ⟨hl, k1, k2⟩, hlx⟩
      · refine .inr ⟨h1, ?_⟩
        rintro l (⟨hl, _⟩ | rfl)
        · exact h2 l hl
        · rintro ⟨⟨y, hy, hy'⟩, _⟩
          rcases List.mem_append.1 hy with hy | hy
          · rcases hA with hA | ⟨rfl, _⟩
            · exact h2 A hA ⟨⟨y, hy, hy'⟩, E, hEA', e1⟩
            · simp at hy; subst hy; exact lt_asymm e1 hy'
          · exact absurd (hBG y hy) (not_le.2 (hy'.trans e2))

/-- A horizontal ceiling `E → σ0 E`: which chain `l` lies under it, and that it is enough to know `P` for the
state after the ceiling. -/
theorem Inv.ceilRun {P : Equiv.Perm W → List (W × List W) → Prop} (hP : c.Runs P)
    (ts : List (W × List W)) (hce : c.X (σ0 E) < c.X E) :
    ∃ l ∈ C, (∀ H ∈ l.head?, c.X H ≤ c.X (σ0 E)) ∧ (∀ R ∈ l.getLast?, c.X E ≤ c.X R) ∧
      ((∀ σ' C', c.Inv σ0 (insert E D) σ' C' → P σ' ts) → P σ ((E, l) :: ts)) := by
  set G := σ0 E with hG
  have hGE : G ≠ E := hL.ne E
  have hsG : σ0.symm G = E := by simp [hG]
  have hsym : ∀ y, y ≠ G → σ0.symm y ≠ E := fun y hy e => hy (by rw [hG, ← e]; simp)
  have hGD : σ0.symm G ∉ D := by rw [hsG]; exact hE
  have hz : ∀ x, (∀ F, c.X F ≠ x) → c.X G < x → x < c.X E →
      c.cnt σ0 D x = 1 ∧ ∃ l ∈ C, c.Btw l x := by
    intro x hx h1 h2
    have := hL.ceil E x hx h1 h2
    rw [Inv.filter_eq hL h hE hmin] at this
    rcases h.cov x hx with h' | h'
    · exact h'
    · omega
  -- the chain under the ceiling
  obtain ⟨x0, hx1, hx2⟩ := exists_right (c := c) (c.X G)
  have hx0 : ∀ F, c.X F ≠ x0 := by
    rintro F rfl; exact lt_irrefl _ (hx2 F hx1)
  obtain ⟨-, l, hl, ⟨y1, hy1, hy1'⟩, y2, hy2, hy2'⟩ := hz x0 hx0 hx1 (hx2 _ hce)
  have hln := List.ne_nil_of_mem hy1
  obtain ⟨R, hR⟩ : ∃ R, R ∈ l.getLast? := ⟨l.getLast hln, List.getLast?_eq_some_getLast _⟩
  obtain ⟨H, hH⟩ : ∃ H, H ∈ l.head? := ⟨l.head hln, List.head?_eq_some_head _⟩
  have hRl := List.mem_of_mem_getLast? hR
  have hHl := List.mem_of_mem_head? hH
  have hs := h.srt l hl
  have hleR : ∀ y ∈ l, c.X y ≤ c.X R := fun y hy =>
    (hs.le_last hR y hy).elim (fun e => e ▸ le_rfl) le_of_lt
  have hleH : ∀ y ∈ l, c.X H ≤ c.X y := fun y hy =>
    (hs.head_le hH y hy).elim (fun e => e ▸ le_rfl) le_of_lt
  have hHG : c.X H ≤ c.X G := by
    refine (hleH y1 hy1).trans ?_
    by_contra hcon
    exact lt_asymm hy1' (hx2 y1 (not_le.1 hcon))
  have hER : c.X E ≤ c.X R := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, e1, e2⟩ := exists_right (c := c) (c.X R)
    have hx : ∀ F, c.X F ≠ x := by
      rintro F rfl; exact lt_irrefl _ (e2 F e1)
    have hGx : c.X G < x := (hx1.trans (hy2'.trans_le (hleR y2 hy2))).trans e1
    obtain ⟨-, l', hl', ⟨z1, hz1, hz1'⟩, z2, hz2, hz2'⟩ := hz x hx hGx (e2 _ hcon)
    have hz1R : c.X z1 ≤ c.X R := by
      by_contra hc
      exact lt_asymm hz1' (e2 z1 (not_le.1 hc))
    have hz2R : c.X R < c.X z2 := e1.trans hz2'
    have hne : l ≠ l' := by
      rintro rfl; exact absurd (hleR z2 hz2) (not_le.2 hz2R)
    rcases h.sep l hl l' hl' hne with e | e
    · exact absurd (e R hRl z1 hz1) (not_lt.2 hz1R)
    · exact lt_asymm hz2R (e R hRl z2 hz2)
  -- where E and G are
  have huniq : ∀ l' ∈ C, ∀ y ∈ l', c.X H ≤ c.X y → c.X y ≤ c.X R → l' = l := by
    intro l' hl' y hy e1 e2
    by_contra hne
    rcases h.sep l' hl' l hl hne with e | e
    · exact absurd (e y hy H hHl) (not_lt.2 e1)
    · exact absurd (e y hy R hRl) (not_lt.2 e2)
  have hEC : E ∉ l → ∀ l' ∈ C, E ∉ l' := fun hEl l' hl' hEl' =>
    hEl (huniq l' hl' E hEl' (hHG.trans hce.le) hER ▸ hEl')
  have hGC : G ∉ l → ∀ l' ∈ C, G ∉ l' := fun hGl l' hl' hGl' =>
    hGl (huniq l' hl' G hGl' hHG (hce.le.trans hER) ▸ hGl')
  have hElast : E ∈ l → E ∈ l.getLast? := fun hEl => by
    by_contra hcon; exact hE ((h.st l hl E hEl).1.2 hcon)
  have hGhead : G ∈ l → G ∈ l.head? := fun hGl => by
    by_contra hcon; exact hGD ((h.st l hl G hGl).2.2 hcon)
  have hWE : c.YW E = c.YB (σ0.symm E) := by
    have := hL.hor (σ0.symm E); rwa [Equiv.apply_symm_apply] at this
  have hWG : c.YW G = c.YB E := hL.hor E
  have hsE : σ0.symm E ≠ E := fun e => hL.ne E ((Equiv.symm_apply_eq σ0).1 e).symm
  have hEopen : E ∉ l → σ0.symm E ∉ D := fun hEl => by
    rw [← h.out E (hEC hEl)]; exact hE
  have hGopen : G ∉ l → G ∉ D := fun hGl => by
    rw [h.out G (hGC hGl)]; exact hGD
  have hXH : G ∉ l → c.X H < c.X G := fun hGl =>
    lt_of_le_of_ne hHG fun e => hGl (hL.injX e ▸ hHl)
  have hXR : E ∉ l → c.X E < c.X R := fun hEl =>
    lt_of_le_of_ne hER fun e => hEl (hL.injX e.symm ▸ hRl)
  refine ⟨l, hl, fun K hK => by rw [Option.mem_unique hK hH]; exact hHG,
    fun K hK => by rw [Option.mem_unique hK hR]; exact hER, fun IH => ?_⟩
  refine run hP hL.injX (h.mtn l hl E hE) ts σ E G hs (h.fol l hl) (h.new E hE) le_rfl hWG.ge ?_ ?_
    (.inl ⟨hWG.symm, hce⟩) ?_
  · by_cases hEl : E ∈ l
    · exact .inl (hElast hEl)
    · refine .inr ⟨hEl, fun K hK => ?_, ?_⟩
      · rw [Option.mem_unique hK hR]; exact hXR hEl
      · rw [hWE]
        exact Inv.above hL h hE hmin (by simp [hsE, hEopen hEl])
  · by_cases hGl : G ∈ l
    · exact .inl (hGhead hGl)
    · refine .inr ⟨hGl, fun K hK => ?_, ?_⟩
      · rw [Option.mem_unique hK hH]; exact hXH hGl
      · rw [hWG]
        exact Inv.above hL h hE hmin (by simp [hGE, hGopen hGl])
  intro σ' A B r
  have hAl : ∀ y ∈ A, y ∈ l := fun y hy => r.pre.subset hy
  have hBl : ∀ y ∈ B, y ∈ l := fun y hy => r.suf.subset hy
  have hAhead : A ≠ [] → ∀ y, y ∈ A.head? ↔ y ∈ l.head? := by
    intro hA y
    obtain ⟨t, rfl⟩ := r.pre
    exact (mem_head?_append hA).symm
  have hBlast : B ≠ [] → ∀ y, y ∈ B.getLast? ↔ y ∈ l.getLast? := by
    intro hB y
    obtain ⟨t, rfl⟩ := r.suf
    exact (mem_getLast?_append hB).symm
  have hAG : A ≠ [] → G ∉ l := fun hA => fun e => hA (r.nilA.2 e)
  have hBE : B ≠ [] → E ∉ l := fun hB => fun e => hB (r.nilB.2 e)
  have hold : ∀ l' ∈ C, l' ≠ l → E ∉ l' ∧ G ∉ l' := fun l' hl' hne =>
    ⟨fun e => hne (huniq l' hl' E e (hHG.trans hce.le) hER),
      fun e => hne (huniq l' hl' G e hHG (hce.le.trans hER))⟩
  -- an old chain is left or right of everything between H and R
  have hside : ∀ l' ∈ C, l' ≠ l → (∀ x ∈ l', c.X x < c.X H) ∨ (∀ x ∈ l', c.X R < c.X x) := by
    intro l' hl' hne
    rcases h.sep l' hl' l hl hne with e | e
    · exact .inl fun x hx => e x hx H hHl
    · exact .inr fun x hx => e x hx R hRl
  have hA1 : ∀ y ∈ A ++ [G], c.X H ≤ c.X y ∧ c.X y ≤ c.X G := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨hleH y (hAl y hy), (r.left y hy).le⟩
    · simp at hy; subst hy; exact ⟨hHG, le_rfl⟩
  have hB1 : ∀ y ∈ E :: B, c.X E ≤ c.X y ∧ c.X y ≤ c.X R := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨le_rfl, hER⟩
    · exact ⟨(r.right y hy).le, hleR y (hBl y hy)⟩
  have hnotlast : ∀ y ∈ l, c.X y ≤ c.X G → y ∉ l.getLast? := fun y hy e e' => by
    rw [Option.mem_unique e' hR] at e
    exact absurd (hce.trans_le hER) (not_lt.2 e)
  have hnothead : ∀ y ∈ l, c.X E ≤ c.X y → y ∉ l.head? := fun y hy e e' => by
    rw [Option.mem_unique e' hH] at e
    exact absurd (hHG.trans_lt hce) (not_lt.2 e)
  have hsepA : ∀ l' ∈ C, l' ≠ l → (∀ x ∈ l', ∀ y ∈ A ++ [G], c.X x < c.X y) ∨
      (∀ x ∈ l', ∀ y ∈ A ++ [G], c.X y < c.X x) := by
    intro l' hl' hne
    rcases hside l' hl' hne with e | e
    · exact .inl fun x hx y hy => (e x hx).trans_le (hA1 y hy).1
    · exact .inr fun x hx y hy => ((hA1 y hy).2.trans (hce.le.trans hER)).trans_lt (e x hx)
  have hsepB : ∀ l' ∈ C, l' ≠ l → (∀ x ∈ l', ∀ y ∈ E :: B, c.X x < c.X y) ∨
      (∀ x ∈ l', ∀ y ∈ E :: B, c.X y < c.X x) := by
    intro l' hl' hne
    rcases hside l' hl' hne with e | e
    · exact .inl fun x hx y hy => (e x hx).trans_le ((hHG.trans hce.le).trans (hB1 y hy).1)
    · exact .inr fun x hx y hy => (hB1 y hy).2.trans_lt (e x hx)
  have hAB1 : ∀ x ∈ A ++ [G], ∀ y ∈ E :: B, c.X x < c.X y := fun x hx y hy =>
    ((hA1 x hx).2.trans_lt hce).trans_le (hB1 y hy).1
  have hnA : ∀ y ∈ l, c.X E ≤ c.X y → y ∉ A := fun y _ e e' =>
    absurd ((r.left y e').trans hce) (not_lt.2 e)
  have hnB : ∀ y ∈ l, c.X y ≤ c.X G → y ∉ B := fun y _ e e' =>
    absurd (hce.trans (r.right y e')) (not_lt.2 e)
  have hlastB : ∀ y ∈ l.getLast?, y ≠ E → y ∈ B := by
    intro y hy hyE
    have hB : B ≠ [] := fun e => hyE (Option.mem_unique hy (hElast (r.nilB.1 e)))
    exact List.mem_of_mem_getLast? ((hBlast hB y).2 hy)
  have hheadA : ∀ y ∈ l.head?, y ≠ G → y ∈ A := by
    intro y hy hyG
    have hA : A ≠ [] := fun e => hyG (Option.mem_unique hy (hGhead (r.nilA.1 e)))
    exact List.mem_of_mem_head? ((hAhead hA y).2 hy)
  have hnot : ∀ y, (∀ p ∈ ({l' | l' ∈ C ∧ l' ≠ l} ∪ ({p | p = A ++ [G] ∧ A ≠ []} ∪
      {p | p = E :: B ∧ B ≠ []}) : Set (List W)), y ∉ p) →
      (∀ l' ∈ C, l' ≠ l → y ∉ l') ∧ y ∉ A ∧ y ∉ B ∧ (y = G → G ∈ l) ∧ (y = E → E ∈ l) := by
    intro y hy
    refine ⟨fun l' h1 h2 => hy l' (.inl ⟨h1, h2⟩), fun h1 => ?_, fun h1 => ?_, fun h1 => ?_,
      fun h1 => ?_⟩
    · exact hy _ (.inr (.inl ⟨rfl, List.ne_nil_of_mem h1⟩)) (List.mem_append_left _ h1)
    · exact hy _ (.inr (.inr ⟨rfl, List.ne_nil_of_mem h1⟩)) (List.mem_cons_of_mem _ h1)
    · by_contra h2
      exact hy _ (.inr (.inl ⟨rfl, fun e => h2 (r.nilA.1 e)⟩)) (by simp [h1])
    · by_contra h2
      exact hy _ (.inr (.inr ⟨rfl, fun e => h2 (r.nilB.1 e)⟩)) (by simp [h1])
  refine IH σ' ({l' | l' ∈ C ∧ l' ≠ l} ∪ ({p | p = A ++ [G] ∧ A ≠ []} ∪ {p | p = E :: B ∧ B ≠ []}))
    ⟨Inv.low' hL h hE hmin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p (⟨hp, hp'⟩ | ⟨rfl, hA⟩ | ⟨rfl, hB⟩) q (⟨hq, hq'⟩ | ⟨rfl, hA'⟩ | ⟨rfl, hB'⟩) hne
    · exact h.sep p hp q hq hne
    · exact hsepA p hp hp'
    · exact hsepB p hp hp'
    · rcases hsepA q hq hq' with e | e
      · exact .inr fun x hx y hy => e y hy x hx
      · exact .inl fun x hx y hy => e y hy x hx
    · exact absurd rfl hne
    · exact .inl hAB1
    · rcases hsepB q hq hq' with e | e
      · exact .inr fun x hx y hy => e y hy x hx
      · exact .inl fun x hx y hy => e y hy x hx
    · exact .inr fun x hx y hy => hAB1 y hy x hx
    · exact absurd rfl hne
  · rintro p (⟨hp, hp'⟩ | ⟨rfl, hA⟩ | ⟨rfl, hB⟩)
    · exact h.srt p hp
    · refine List.pairwise_append.2 ⟨hs.sublist r.pre.sublist, by simp, ?_⟩
      intro x hx y hy
      simp at hy; subst hy; exact r.left x hx
    · exact List.pairwise_cons.2 ⟨r.right, hs.sublist r.suf.sublist⟩
  · rintro p (⟨hp, hp'⟩ | ⟨rfl, hA⟩ | ⟨rfl, hB⟩)
    · refine Follows.congr (h.fol p hp) (h.srt p hp) fun y hy _ => r.same y ?_ ?_
      · exact fun e => hp' (Inv.unique hL h hE hmin hp hl hy e)
      · rintro rfl; exact (hold p hp hp').1 hy
    · exact r.folA
    · exact r.folB
  · rintro p (⟨hp, hp'⟩ | ⟨rfl, hA⟩ | ⟨rfl, hB⟩) F hF
    · exact h.mtn p hp F fun e => hF (Finset.mem_insert_of_mem e)
    · have := Inv.above hL h hE hmin hF
      exact r.mtnA _ (hWG ▸ this) this
    · have := Inv.above hL h hE hmin hF
      exact r.mtnB _ (hWG ▸ this) this
  · rintro p (⟨hp, hp'⟩ | ⟨rfl, hA⟩ | ⟨rfl, hB⟩) y hy
    · have e1 : y ≠ E := fun e => (hold p hp hp').1 (e ▸ hy)
      have e2 := hsym y fun e => (hold p hp hp').2 (e ▸ hy)
      simp only [Finset.mem_insert, e1, e2, false_or]
      exact h.st p hp y hy
    · have hGl := hAG hA
      rw [mem_head?_append hA, hAhead hA, mem_getLast?_append (by simp)]
      rcases List.mem_append.1 hy with hy | hy
      · have hyl := hAl y hy
        have e0 : y ≠ G := fun e => hGl (e ▸ hyl)
        have e2 := hsym y e0
        have e3 := (h.st l hl y hyl).1.2 (hnotlast y hyl (r.left y hy).le)
        simp only [Finset.mem_insert, e2, false_or, e3, or_true, true_iff]
        exact ⟨by simpa using Ne.symm e0, (h.st l hl y hyl).2⟩
      · simp at hy; subst hy
        have e3 : G ∉ l.head? := fun e => hGl (List.mem_of_mem_head? e)
        simp only [Finset.mem_insert, hsG, true_or, e3, not_false_eq_true, iff_true, and_true]
        simp [hGE, hGopen hGl]
    · have hEl := hBE hB
      have hla : ∀ y, y ∈ (E :: B).getLast? ↔ y ∈ l.getLast? := fun y => by
        rw [← hBlast hB]
        exact mem_getLast?_append (A := [E]) hB
      rw [hla]
      rcases List.mem_cons.1 hy with rfl | hy
      · have e3 : y ∉ l.getLast? := fun e => hEl (List.mem_of_mem_getLast? e)
        simp [e3, hsE, hEopen hEl]
      · have hyl := hBl y hy
        have e1 : y ≠ E := fun e => hEl (e ▸ hyl)
        have e3 := (h.st l hl y hyl).2.2 (hnothead y hyl (r.right y hy).le)
        simp only [Finset.mem_insert, e1, false_or, e3, or_true, true_iff]
        exact ⟨(h.st l hl y hyl).1, by simpa using Ne.symm e1⟩
  · rintro p (⟨hp, hp'⟩ | ⟨rfl, hA⟩ | ⟨rfl, hB⟩) y hy
    · exact h.two p hp y hy
    · rw [mem_head?_append hA] at hy
      rw [mem_getLast?_append (by simp)]
      have := r.left y (List.mem_of_mem_head? hy)
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq]
      rintro rfl; exact lt_irrefl _ this
    · simp at hy; subst hy
      rw [show E :: B = [E] ++ B from rfl, mem_getLast?_append hB]
      exact fun e => hBE hB (hBl E (List.mem_of_mem_getLast? e))
  · intro y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnot y hy
    by_cases e1 : y = E
    · subst e1
      have hyl := h5 rfl
      have : y ∉ l.head? := fun e => h.two l hl y e (hElast hyl)
      simp [(h.st l hl y hyl).2.2 this]
    by_cases e2 : y = G
    · have hGl := h4 e2
      have : G ∉ l.getLast? := h.two l hl G (hGhead hGl)
      rw [e2]
      simp [(h.st l hl G hGl).1.2 this, hsG]
    have e3 := hsym y e2
    simp only [Finset.mem_insert, e1, e3, false_or]
    by_cases hyl : y ∈ l
    · have k1 : y ∉ l.getLast? := fun e => h3 (hlastB y e e1)
      have k2 : y ∉ l.head? := fun e => h2 (hheadA y e e2)
      simp [(h.st l hl y hyl).1.2 k1, (h.st l hl y hyl).2.2 k2]
    · refine h.out y fun l' hl' hyl' => ?_
      by_cases e : l' = l
      · exact hyl (e ▸ hyl')
      · exact h1 l' hl' e hyl'
  · intro y hy
    simp only [Finset.mem_insert, not_or] at hy
    rw [← h.new y hy.2]
    by_cases hyl : y ∈ l
    · refine r.lst y ?_ hy.1
      by_contra hcon
      exact hy.2 ((h.st l hl y hyl).1.2 hcon)
    · exact r.same y hyl hy.1
  · intro y hy hy'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnot y hy'
    by_cases hyl : y ∈ l
    · exact r.fix y hyl h2 h3
    · have e1 : y ≠ E := fun e => hyl (e ▸ h5 e)
      rw [r.same y hyl e1]
      refine h.fin y ((Finset.mem_insert.1 hy).resolve_left e1) fun l' hl' hyl' => ?_
      by_cases e : l' = l
      · exact hyl (e ▸ hyl')
      · exact h1 l' hl' e hyl'
  · intro x hx
    rw [cnt_insert hE, ← hG]
    rcases lt_or_gt_of_ne (hx G) with e1 | e1
    · rcases lt_or_gt_of_ne (hx E) with e2 | e2
      · -- right of both
        have hAx : ¬ c.Btw (A ++ [G]) x := fun ⟨_, y, hy, hy'⟩ =>
          absurd (e1.trans hy') (not_lt.2 (hA1 y hy).2)
        simp only [e1, e2, ite_true, sub_self, add_zero]
        rcases h.cov x hx with ⟨h1, l', hl', hlx⟩ | ⟨h1, h2⟩
        · refine .inl ⟨h1, ?_⟩
          by_cases e : l' = l
          · obtain ⟨_, y, hy, hy'⟩ := hlx
            have hxR : x < c.X R := hy'.trans_le (hleR y (e ▸ hy))
            have hRB : R ∈ B := hlastB R hR (by rintro rfl; exact lt_asymm e2 hxR)
            exact ⟨E :: B, .inr (.inr ⟨rfl, List.ne_nil_of_mem hRB⟩), ⟨E, by simp, e2⟩, R,
              by simp [hRB], hxR⟩
          · exact ⟨l', .inl ⟨hl', e⟩, hlx⟩
        · refine .inr ⟨h1, ?_⟩
          rintro p (⟨hp, hp'⟩ | ⟨rfl, hA⟩ | ⟨rfl, hB⟩)
          · exact h2 p hp
          · exact hAx
          · rintro ⟨_, y, hy, hy'⟩
            exact h2 l hl ⟨⟨H, hHl, (hHG.trans_lt e1)⟩, R, hRl, hy'.trans_le (hB1 y hy).2⟩
      · simp only [e1, ite_true, not_lt.2 e2.le, ite_false]
        obtain ⟨h1, -⟩ := hz x hx e1 e2
        rw [h1]
        refine .inr ⟨by norm_num, ?_⟩
        rintro p (⟨hp, hp'⟩ | ⟨rfl, hA⟩ | ⟨rfl, hB⟩) ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩
        · rcases hside p hp hp' with e | e
          · exact absurd ((e z hz).trans (hHG.trans_lt e1)) (lt_asymm hz')
          · exact absurd ((e2.trans_le hER).trans (e y hy)) (lt_asymm hy')
        · exact absurd (e1.trans hz') (not_lt.2 (hA1 z hz).2)
        · exact absurd (hy'.trans e2) (not_lt.2 (hB1 y hy).1)
    · have e2 := e1.trans hce
      have hBx : ¬ c.Btw (E :: B) x := fun ⟨⟨y, hy, hy'⟩, _⟩ =>
          absurd (hy'.trans e2) (not_lt.2 (hB1 y hy).1)
      simp only [not_lt.2 e1.le, not_lt.2 e2.le, ite_false, sub_self, add_zero]
      rcases h.cov x hx with ⟨h1, l', hl', hlx⟩ | ⟨h1, h2⟩
      · refine .inl ⟨h1, ?_⟩
        by_cases e : l' = l
        · obtain ⟨⟨y, hy, hy'⟩, _⟩ := hlx
          have hxH : c.X H < x := (hleH y (e ▸ hy)).trans_lt hy'
          have hHA : H ∈ A := hheadA H hH (by rintro rfl; exact lt_asymm e1 hxH)
          exact ⟨A ++ [G], .inr (.inl ⟨rfl, List.ne_nil_of_mem hHA⟩), ⟨H, by simp [hHA], hxH⟩, G,
            by simp, e1⟩
        · exact ⟨l', .inl ⟨hl', e⟩, hlx⟩
      · refine .inr ⟨h1, ?_⟩
        rintro p (⟨hp, hp'⟩ | ⟨rfl, hA⟩ | ⟨rfl, hB⟩)
        · exact h2 p hp
        · rintro ⟨⟨y, hy, hy'⟩, _⟩
          exact h2 l hl ⟨⟨H, hHl, (hA1 y hy).1.trans_lt hy'⟩, R, hRl, e2.trans_le hER⟩
        · exact hBx

/-- A horizontal ceiling: the chain under it is cut into quads. -/
theorem Inv.ceilStep (hce : c.X (σ0 E) < c.X E)
    (IH : ∀ σ' C', c.Inv σ0 (insert E D) σ' C' → c.Cuttable σ') : c.Cuttable σ := by
  obtain ⟨l, _, _, _, h1⟩ := Inv.ceilRun (P := fun σ _ => c.Cuttable σ) hL h hE hmin
    ⟨fun _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ _ _ hg h => Cuttable.step hg h⟩ [] hce
  exact h1 IH

end Step

/-- **Theorem 1**: every room in general position can be cut into good quads. -/
theorem Layout.cuttable {σ0 : Equiv.Perm W} (hL : c.Layout σ0) : c.Cuttable σ0 := by
  suffices H : ∀ n (D : Finset W) (σ : Equiv.Perm W) (C : Set (List W)), Dᶜ.card = n →
      c.Inv σ0 D σ C → c.Cuttable σ from H _ ∅ σ0 ∅ rfl (Inv.start σ0)
  intro n
  induction n with
  | zero =>
    intro D σ C hD h
    have : D = Finset.univ := by simpa using hD
    subst this
    rw [h.finish]; exact Cuttable.one c
  | succ n ih =>
    intro D σ C hD h
    have hne : Dᶜ.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image Dᶜ c.YB hne
    simp only [Finset.mem_compl] at hE hmin
    have hcard : (insert E D)ᶜ.card = n := by
      rw [Finset.compl_insert, Finset.card_erase_of_mem (by simpa using hE), hD]; rfl
    rcases lt_or_gt_of_ne (hL.injX.ne (hL.ne E)) with e | e
    · exact Inv.ceilStep hL h hE hmin e fun σ' C' h' => ih _ σ' C' hcard h'
    · obtain ⟨C', h'⟩ := Inv.floorStep hL h hE hmin e
      exact ih _ σ C' hcard h'

end Pos
end Rooms
