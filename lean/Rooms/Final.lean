module

public import Rooms.Orient

/-! # The theorem from Theorem 3

`main`: `Theorem3Statement → MainStatement`. The walls of a region (`IsRegion`) form a `Net`. -/

@[expose] public section

open Finset RightAngle

set_option linter.unusedSectionVars false

noncomputable section

namespace Rooms

theorem segment_vert (a y y' : ℝ) :
    segment ℝ ((a, y) : Pt) (a, y') = {z : Pt | z.1 = a ∧ z.2 ∈ Set.uIcc y y'} := by
  rw [← Prod.image_mk_segment_right, segment_eq_uIcc]
  ext ⟨u, t⟩
  constructor
  · rintro ⟨s, hs, h⟩
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2 ▸ hs⟩
  · rintro ⟨h1, h2⟩
    exact ⟨t, h2, by simp only at h1; rw [h1]⟩

theorem segment_hor (a a' y : ℝ) :
    segment ℝ ((a, y) : Pt) (a', y) = {z : Pt | z.2 = y ∧ z.1 ∈ Set.uIcc a a'} := by
  rw [← Prod.image_mk_segment_left, segment_eq_uIcc]
  ext ⟨u, t⟩
  constructor
  · rintro ⟨s, hs, h⟩
    simp only [Prod.mk.injEq] at h
    exact ⟨h.2.symm, h.1 ▸ hs⟩
  · rintro ⟨h1, h2⟩
    exact ⟨u, h2, by simp only at h1; rw [h1]⟩

theorem not_both {s t : Set Pt} (h : Disjoint s t) (a : Pt) (h1 : a ∈ s) (h2 : a ∈ t) : False :=
  Set.disjoint_left.1 h h1 h2

theorem sep_of {a b a' b' : ℝ} (h : ∀ t, t ∈ Set.uIcc a b → t ∉ Set.uIcc a' b') : Sep a b a' b' := by
  by_contra h1
  unfold Sep at h1; push Not at h1
  have e1 : min a b ≤ max a b := min_le_max
  have e2 : min a' b' ≤ max a' b' := min_le_max
  refine h (max (min a b) (min a' b')) ?_ ?_
  · exact ⟨le_max_left _ _, max_le e1 h1.1⟩
  · exact ⟨le_max_right _ _, max_le h1.2 e2⟩

namespace Polygon
variable (C : Polygon)

/-- Edge `j` is vertical. -/
def V (j : ZMod C.N) : Prop := (C.corner j).1 = (C.corner (j + 1)).1

variable {C}

theorem V.hor {j : ZMod C.N} (h : C.V j) :
    (C.corner (j + 1)).2 = (C.corner (j + 1 + 1)).2 := by
  rcases C.turn j with h1 | h1
  · exact absurd (Prod.ext h h1.1) (C.ne_next j)
  · exact h1.2

theorem V.next {j : ZMod C.N} (h : C.V j) : ¬ C.V (j + 1) := fun h1 =>
  C.ne_next (j + 1) (Prod.ext h1 h.hor)

theorem not_V {j : ZMod C.N} (h : ¬ C.V j) : C.V (j + 1) := by
  rcases C.turn j with h1 | h1
  · exact h1.2
  · exact absurd h1.1 h

theorem V_next {j : ZMod C.N} : C.V (j + 1) ↔ ¬ C.V j := ⟨fun h h1 => h1.next h, not_V⟩

theorem V_next2 {j : ZMod C.N} : C.V (j + 1 + 1) ↔ C.V j := by rw [V_next, V_next, not_not]

theorem V.edge {j : ZMod C.N} (h : C.V j) : C.edge j =
    {z : Pt | z.1 = (C.corner j).1 ∧ z.2 ∈ Set.uIcc (C.corner j).2 (C.corner (j + 1)).2} := by
  rw [← segment_vert]
  unfold Polygon.edge
  congr 1
  exact Prod.ext h.symm rfl

theorem V.edge' {j : ZMod C.N} (h : C.V j) : C.edge (j + 1) =
    {z : Pt | z.2 = (C.corner (j + 1)).2 ∧
      z.1 ∈ Set.uIcc (C.corner j).1 (C.corner (j + 1 + 1)).1} := by
  rw [← segment_hor]
  unfold Polygon.edge
  congr 1
  · exact Prod.ext h.symm rfl
  · exact Prod.ext rfl h.hor.symm

end Polygon

variable {h : ℕ} (C : Fin (h + 1) → Polygon)

/-- The names of the vertical edges. -/
abbrev Wall := {e : Σ i, ZMod (C i).N // (C e.1).V e.2}

instance : Fintype (Wall C) := by classical exact inferInstance
instance : DecidableEq (Wall C) := Classical.decEq _

/-- The places of the vertical edges, in the given direction. -/
def places : Pos (Wall C) where
  X e := ((C e.1.1).corner e.1.2).1
  YW e := ((C e.1.1).corner e.1.2).2
  YB e := ((C e.1.1).corner (e.1.2 + 1)).2

/-- The next vertical edge of the same polygon. -/
def nextW : Equiv.Perm (Wall C) where
  toFun e := ⟨⟨e.1.1, e.1.2 + 1 + 1⟩, Polygon.V_next2.2 e.2⟩
  invFun e := ⟨⟨e.1.1, e.1.2 - 1 - 1⟩, Polygon.V_next2.1 (by
    have : e.1.2 - 1 - 1 + 1 + 1 = e.1.2 := by ring
    rw [this]; exact e.2)⟩
  left_inv e := by
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq ?_)
    change e.1.2 + 1 + 1 - 1 - 1 = e.1.2; ring
  right_inv e := by
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq ?_)
    change e.1.2 - 1 - 1 + 1 + 1 = e.1.2; ring

variable {C}

theorem places_w (e : Wall C) : (places C).w e = (C e.1.1).corner e.1.2 := rfl
theorem places_b (e : Wall C) : (places C).b e = (C e.1.1).corner (e.1.2 + 1) := Prod.ext e.2 rfl

variable {P : Set Pt}

theorem IsRegion.dis (hR : IsRegion C P) {i i' : Fin (h + 1)} {j : ZMod (C i).N} {j' : ZMod (C i').N}
    (h1 : (⟨i, j⟩ : Σ i, ZMod (C i).N) ≠ ⟨i', j'⟩) (h2 : (⟨i, j + 1⟩ : Σ i, ZMod (C i).N) ≠ ⟨i', j'⟩)
    (h3 : (⟨i', j' + 1⟩ : Σ i, ZMod (C i).N) ≠ ⟨i, j⟩) :
    Disjoint ((C i).edge j) ((C i').edge j') := by
  by_cases h : i = i'
  · subst h
    exact (C i).simple j j' (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e])) fun e => h3 (by rw [e])
  · exact (hR.disjoint i i' h).mono (Set.subset_iUnion _ j) (Set.subset_iUnion _ j')

/-- The walls of a region form a net. -/
theorem IsRegion.net (hR : IsRegion C P) : (places C).Net (nextW C) P := by
  have ev : ∀ e : Wall C, (C e.1.1).edge e.1.2 = {z : Pt | z.1 = (places C).X e ∧
      z.2 ∈ Set.uIcc ((places C).YW e) ((places C).YB e)} := fun e => e.2.edge
  have eh : ∀ e : Wall C, (C e.1.1).edge (e.1.2 + 1) = {z : Pt | z.2 = (places C).YB e ∧
      z.1 ∈ Set.uIcc ((places C).X e) ((places C).X (nextW C e))} := fun e => e.2.edge'
  -- a vertical edge is not the neighbour of a vertical edge
  have vv : ∀ e f : Wall C, (⟨e.1.1, e.1.2 + 1⟩ : Σ i, ZMod (C i).N) ≠ f.1 := by
    rintro ⟨⟨i, j⟩, h1⟩ ⟨⟨i', j'⟩, h2⟩ h3
    simp only at h3
    cases h3
    exact h1.next h2
  refine ⟨fun e => e.2.hor.symm, ?_, ?_, ?_, ?_, ?_, hR.compact, hR.regular, ?_⟩
  · intro e h1
    exact (C e.1.1).ne_next (e.1.2 + 1) (Prod.ext (e.2.symm.trans h1.symm) e.2.hor)
  · intro e h1
    exact (C e.1.1).ne_next e.1.2 (Prod.ext e.2 h1)
  · intro e f h1 h2
    refine sep_of fun t ht ht' => ?_
    have hd := hR.dis (j := e.1.2) (j' := f.1.2) (fun h => h1 (Subtype.ext h)) (vv e f) (vv f e)
    rw [ev, ev] at hd
    exact not_both hd ((places C).X e, t) ⟨rfl, ht⟩ ⟨h2, ht'⟩
  · intro e f h1 h2
    refine sep_of fun t ht ht' => ?_
    have inj : ∀ {e f : Wall C}, (⟨e.1.1, e.1.2 + 1⟩ : Σ i, ZMod (C i).N) = ⟨f.1.1, f.1.2 + 1⟩ → e = f := by
      rintro ⟨⟨i, j⟩, h1⟩ ⟨⟨i', j'⟩, h2⟩ h3
      simp only [Sigma.mk.injEq] at h3
      obtain ⟨rfl, h3⟩ := h3
      have := add_right_cancel (eq_of_heq h3)
      subst this; rfl
    have vh : ∀ e f : Wall C, (⟨e.1.1, e.1.2 + 1 + 1⟩ : Σ i, ZMod (C i).N) ≠ ⟨f.1.1, f.1.2 + 1⟩ := by
      intro e f h3
      exact vv f (nextW C e) h3.symm
    have hd := hR.dis (j := e.1.2 + 1) (j' := f.1.2 + 1) (fun h => h1 (inj h)) (vh e f) (vh f e)
    rw [eh, eh] at hd
    exact not_both hd (t, (places C).YB e) ⟨rfl, ht⟩ ⟨h2, ht'⟩
  · intro e f h1 h2 h3 h4
    have hd := hR.dis (j := e.1.2) (j' := f.1.2 + 1) (vv f e).symm (by
      intro h5
      apply h1
      obtain ⟨⟨i, j⟩, a1⟩ := e
      obtain ⟨⟨i', j'⟩, a2⟩ := f
      simp only [Sigma.mk.injEq] at h5
      obtain ⟨rfl, h5⟩ := h5
      have := add_right_cancel (eq_of_heq h5)
      subst this; rfl) (fun h5 => h2 (Subtype.ext h5))
    rw [ev, eh] at hd
    exact not_both hd ((places C).X e, (places C).YB f) ⟨rfl, h4⟩ ⟨rfl, h3⟩
  · intro z
    rw [hR.boundary]
    constructor
    · intro hz
      obtain ⟨i, hz⟩ := Set.mem_iUnion.1 hz
      obtain ⟨j, hz⟩ := Set.mem_iUnion.1 hz
      by_cases hj : (C i).V j
      · left
        refine ⟨⟨⟨i, j⟩, hj⟩, ?_⟩
        have := ev ⟨⟨i, j⟩, hj⟩
        simp only at this
        rw [this] at hz; exact hz
      · right
        have e1 : j - 1 + 1 = j := by ring
        have hj' : (C i).V (j - 1) := by
          by_contra h1; exact hj (e1 ▸ Polygon.not_V h1)
        refine ⟨⟨⟨i, j - 1⟩, hj'⟩, ?_⟩
        have := eh ⟨⟨i, j - 1⟩, hj'⟩
        simp only [e1] at this
        rw [this] at hz; exact hz
    · rintro (⟨e, he⟩ | ⟨e, he⟩)
      · refine Set.mem_iUnion.2 ⟨e.1.1, Set.mem_iUnion.2 ⟨e.1.2, ?_⟩⟩
        rw [ev]; exact he
      · refine Set.mem_iUnion.2 ⟨e.1.1, Set.mem_iUnion.2 ⟨e.1.2 + 1, ?_⟩⟩
        rw [eh]; exact he

/-- Half of the edges are vertical. -/
theorem card_walls : 2 * Fintype.card (Wall C) = ∑ i, (C i).N := by
  classical
  have h1 : Fintype.card (Σ i, ZMod (C i).N) = ∑ i, (C i).N := by
    rw [Fintype.card_sigma]; exact sum_congr rfl fun i _ => ZMod.card _
  rw [← h1]
  have h2 := Fintype.card_subtype_compl (fun e : Σ i, ZMod (C i).N => (C e.1).V e.2)
  have h3 := Fintype.card_subtype_le (fun e : Σ i, ZMod (C i).N => (C e.1).V e.2)
  have h4 : Fintype.card (Wall C) = Fintype.card {e : Σ i, ZMod (C i).N // ¬ (C e.1).V e.2} := by
    refine Fintype.card_congr ⟨fun e => ⟨⟨e.1.1, e.1.2 + 1⟩, e.2.next⟩,
      fun e => ⟨⟨e.1.1, e.1.2 - 1⟩, ?_⟩, ?_, ?_⟩
    · by_contra h1
      have h2 := Polygon.not_V h1
      rw [sub_add_cancel] at h2
      exact e.2 h2
    · intro e
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq (add_sub_cancel_right _ _)))
    · intro e
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq (sub_add_cancel _ _)))
  have h5 : Fintype.card (Wall C) = Fintype.card {e : Σ i, ZMod (C i).N // (C e.1).V e.2} :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- A predicate that does not change from a vertical edge to the next one is constant on every
polygon. -/
theorem polygon_const {p : Wall C → Prop} (hp : ∀ x, p (nextW C x) ↔ p x) {e f : Wall C}
    (hef : e.1.1 = f.1.1) : p e ↔ p f := by
  obtain ⟨⟨i, j⟩, h1⟩ := e
  obtain ⟨⟨i', j'⟩, h2⟩ := f
  simp only at hef
  subst hef
  have key : ∀ n : ℕ, ∀ h : (C i).V (j + n), p ⟨⟨i, j + n⟩, h⟩ ↔ p ⟨⟨i, j⟩, h1⟩ := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero =>
      intro h
      have : (⟨⟨i, j + ((0 : ℕ) : ZMod (C i).N)⟩, h⟩ : Wall C) = ⟨⟨i, j⟩, h1⟩ :=
        Subtype.ext (Sigma.ext rfl (heq_of_eq (by push_cast; ring)))
      rw [this]
    | one =>
      intro h
      exfalso
      have e1 : j + ((1 : ℕ) : ZMod (C i).N) = j + 1 := by push_cast; ring
      rw [e1] at h; exact h1.next h
    | more n ih _ =>
      intro h
      have e1 : j + ((n + 2 : ℕ) : ZMod (C i).N) = j + n + 1 + 1 := by push_cast; ring
      have h3 : (C i).V (j + n) := by
        have h4 := h
        rw [e1] at h4; exact Polygon.V_next2.1 h4
      have : (⟨⟨i, j + ((n + 2 : ℕ) : ZMod (C i).N)⟩, h⟩ : Wall C) = nextW C ⟨⟨i, j + n⟩, h3⟩ :=
        Subtype.ext (Sigma.ext rfl (heq_of_eq e1))
      rw [this, hp]; exact ih h3
  have e2 : j + (((j' - j).val : ℕ) : ZMod (C i).N) = j' := by
    rw [ZMod.natCast_zmod_val]; ring
  have h3 : (C i).V (j + (((j' - j).val : ℕ) : ZMod (C i).N)) := by rw [e2]; exact h2
  have : (⟨⟨i, j + (((j' - j).val : ℕ) : ZMod (C i).N)⟩, h3⟩ : Wall C) = ⟨⟨i, j'⟩, h2⟩ :=
    Subtype.ext (Sigma.ext rfl (heq_of_eq e2))
  rw [← key _ h3, this]

/-- **The theorem, from Theorem 3 on complexes of quads.** -/
theorem main (T3 : Theorem3Statement) : MainStatement := by
  intro h C P hR
  have hV : ∀ i, ∃ j, (C i).V j := by
    intro i
    by_cases h0 : (C i).V 0
    · exact ⟨0, h0⟩
    · exact ⟨_, Polygon.not_V h0⟩
  have hne : Nonempty (Wall C) := by
    obtain ⟨j, hj⟩ := hV 0
    exact ⟨⟨⟨0, j⟩, hj⟩⟩
  obtain ⟨G, h1, h2, h3⟩ := hR.net.guards T3 (lam := fun e : Wall C => e.1.1)
    (fun i => by obtain ⟨j, hj⟩ := hV i; exact ⟨⟨⟨i, j⟩, hj⟩, rfl⟩) (fun _ => rfl)
    (fun e f hef p hp => polygon_const hp hef)
  refine ⟨G, ?_, ?_, h3⟩
  · intro g hg
    obtain ⟨e, h4 | h4⟩ := h1 g hg
    · exact ⟨e.1.1, e.1.2 + 1, h4.trans (places_b e)⟩
    · exact ⟨e.1.1, e.1.2, h4.trans (places_w e)⟩
  · rw [card_walls, Fintype.card_fin] at h2
    omega

end Rooms
