module

public import RightAngle.Pieces

/-! # A piece with one link less than quads is a tree that can be seen (`Shows`) -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
namespace QuadComplex
variable {Q : Type*} [Fintype Q] (S : QuadComplex Q)

/-- a hard link (both quads are not straight) -/
def HL (u w : Sd Q) : Prop := S.glue u = some w ∧ S.lk u = u

/-- twice the number of hard links inside `Z` -/
def hs (Z : Finset Q) : ℕ := (univ.filter fun u : Sd Q => u.1 ∈ Z ∧ ∃ w, S.HL u w ∧ w.1 ∈ Z).card

/-- connected by hard links -/
def CC (D : Finset Q) : Prop := ∀ Z ⊆ D, Z.Nonempty → Z ≠ D →
  ∃ u w, S.HL u w ∧ u.1 ∈ Z ∧ w.1 ∈ D ∧ w.1 ∉ Z

variable {S}

theorem HL.symm {u w : Sd Q} (h : S.HL u w) : S.HL w u := by
  refine ⟨S.symm _ _ h.1, ?_⟩
  by_contra h1
  have h2 := (lk_ne h1).1
  rw [S.symm _ _ h.1] at h2
  have h3 := lk_lk (S := S) w
  rw [← Option.some.inj h2, h.2] at h3
  exact S.glue_ne h.1 h3

theorem HL.inj {u w w' : Sd Q} (h : S.HL u w) (h' : S.HL u w') : w = w' :=
  Option.some.inj (h.1.symm.trans h'.1)

theorem hs_insert {Z : Finset Q} {u w : Sd Q} (h : S.HL u w) (hu : u.1 ∈ Z) (hw : w.1 ∉ Z) :
    S.hs Z + 2 ≤ S.hs (insert w.1 Z) := by
  unfold hs
  have h1 : u ≠ w := S.glue_ne h.1
  have h2 : Disjoint (univ.filter fun u : Sd Q => u.1 ∈ Z ∧ ∃ w, S.HL u w ∧ w.1 ∈ Z) {u, w} := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_insert, mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · obtain ⟨_, w', h3, h4⟩ := hx
      rw [h.inj h3] at hw; exact hw h4
    · exact hw hx.1
  rw [← card_pair h1, ← card_union_of_disjoint h2]
  refine card_le_card ?_
  intro x hx
  simp only [mem_union, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hx ⊢
  rcases hx with ⟨h3, w', h4, h5⟩ | rfl | rfl
  · exact ⟨Or.inr h3, w', h4, Or.inr h5⟩
  · exact ⟨Or.inr hu, w, h, Or.inl rfl⟩
  · exact ⟨Or.inl rfl, u, h.symm, Or.inr hu⟩

theorem CC.grow {D : Finset Q} (hD : S.CC D) : ∀ (n : ℕ) (Z : Finset Q), Z ⊆ D → Z.Nonempty →
    Z.card + n = D.card → S.hs Z + 2 * n ≤ S.hs D := by
  intro n
  induction n with
  | zero =>
    intro Z hZ _ hc
    rw [eq_of_subset_of_card_le hZ (by omega)]; omega
  | succ n ih =>
    intro Z hZ hne hc
    obtain ⟨u, w, h1, h2, h3, h4⟩ := hD Z hZ hne (by rintro rfl; omega)
    have h5 := ih (insert w.1 Z) (insert_subset h3 hZ) (insert_nonempty _ _) (by
      rw [card_insert_of_notMem h4]; omega)
    have h6 := hs_insert h1 h2 h4
    omega

theorem CC.le {D : Finset Q} (hD : S.CC D) (hne : D.Nonempty) : 2 * D.card ≤ S.hs D + 2 := by
  obtain ⟨x, hx⟩ := hne
  have hc := card_pos.2 ⟨x, hx⟩
  have := hD.grow (D.card - 1) {x} (singleton_subset_iff.2 hx) (singleton_nonempty _) (by
    rw [card_singleton]; omega)
  omega

/-- Every part has fewer links than quads. -/
def Sparse (S : QuadComplex Q) (D : Finset Q) : Prop :=
  ∀ Z ⊆ D, Z.Nonempty → S.hs Z + 2 ≤ 2 * Z.card

theorem CC.sparse {D : Finset Q} (hD : S.CC D) (h : S.hs D + 2 ≤ 2 * D.card) : S.Sparse D := by
  intro Z hZ hne
  have h1 := card_le_card hZ
  have := hD.grow (D.card - Z.card) Z hZ hne (by omega)
  omega

/-- two links from a quad to a connected set: too many links -/
theorem no_two {D Z : Finset Q} (hD : S.Sparse D) (hZ : S.CC Z) (hZD : Z ⊆ D) {q : Q} (hq : q ∈ D)
    (hqZ : q ∉ Z) {u w u' w' : Sd Q} (h : S.HL u w) (h' : S.HL u' w') (hu : u.1 = q)
    (hu' : u'.1 = q) (hw : w.1 ∈ Z) (hw' : w'.1 ∈ Z) : u = u' := by
  by_contra hne
  have h1 := hZ.le ⟨_, hw⟩
  have h2 := hD (insert q Z) (insert_subset hq hZD) (insert_nonempty _ _)
  rw [card_insert_of_notMem hqZ] at h2
  have h3 : S.hs Z + 4 ≤ S.hs (insert q Z) := by
    unfold hs
    have hww : w ≠ w' := by
      rintro rfl
      exact hne (h.symm.inj h'.symm)
    have huw : ∀ x y : Sd Q, x.1 = q → y.1 ∈ Z → x ≠ y := by
      rintro x _ h1 h2 rfl; exact hqZ (h1 ▸ h2)
    have h4 : ({u, u', w, w'} : Finset (Sd Q)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hww]
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨huw _ _ hu' hw, huw _ _ hu' hw'⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne, huw _ _ hu hw, huw _ _ hu hw'⟩
    have h5 : Disjoint (univ.filter fun u : Sd Q => u.1 ∈ Z ∧ ∃ w, S.HL u w ∧ w.1 ∈ Z)
        {u, u', w, w'} := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_filter, mem_univ, true_and] at hx
      obtain ⟨x1, y, x2, x3⟩ := hx
      simp only [mem_insert, mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl | rfl
      · exact hqZ (hu ▸ x1)
      · exact hqZ (hu' ▸ x1)
      · rw [← h.symm.inj x2, hu] at x3; exact hqZ x3
      · rw [← h'.symm.inj x2, hu'] at x3; exact hqZ x3
    have h6 := card_union_of_disjoint h5
    rw [h4] at h6
    rw [← h6]
    refine card_le_card ?_
    intro x hx
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hx ⊢
    rcases hx with ⟨h3, w', h4, h5⟩ | rfl | rfl | rfl | rfl
    · exact ⟨Or.inr h3, w', h4, Or.inr h5⟩
    · exact ⟨Or.inl hu, w, h, Or.inr hw⟩
    · exact ⟨Or.inl hu', w', h', Or.inr hw'⟩
    · exact ⟨Or.inr hw, u, h.symm, Or.inl hu⟩
    · exact ⟨Or.inr hw', u', h'.symm, Or.inl hu'⟩
  omega

theorem cross_step {α : Type*} {r : α → α → Prop} {Z : α → Prop} {x y : α}
    (h : Relation.ReflTransGen r x y) (hx : Z x) (hy : ¬ Z y) :
    ∃ a b, r a b ∧ Relation.ReflTransGen r x a ∧ Z a ∧ ¬ Z b := by
  induction h with
  | refl => exact absurd hx hy
  | @tail b c h1 h2 ih =>
    by_cases hb : Z b
    · exact ⟨b, c, h2, h1, hb, hy⟩
    · exact ih hb

variable (S)

def Step (E : Finset Q) (a b : Q) : Prop := a ∈ E ∧ b ∈ E ∧ ∃ u w, S.HL u w ∧ u.1 = a ∧ w.1 = b

/-- the part of `E` that is connected with `x` -/
def comp (E : Finset Q) (x : Q) : Finset Q :=
  E.filter fun y => Relation.ReflTransGen (S.Step E) x y

variable {S}

theorem Step.symm {E : Finset Q} {a b : Q} (h : S.Step E a b) : S.Step E b a := by
  obtain ⟨h1, h2, u, w, h3, h4, h5⟩ := h
  exact ⟨h2, h1, w, u, h3.symm, h5, h4⟩

theorem comp_closed {E : Finset Q} {x : Q} {u w : Sd Q} (h : S.HL u w) (hu : u.1 ∈ S.comp E x)
    (hw : w.1 ∈ E) : w.1 ∈ S.comp E x := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hu
  exact mem_filter.2 ⟨hw, h2.tail ⟨h1, hw, u, w, h, rfl, rfl⟩⟩

theorem comp_cc (E : Finset Q) (x : Q) : S.CC (S.comp E x) := by
  rintro Z hZ ⟨z, hz⟩ hne
  obtain ⟨y, hy, hyZ⟩ : ∃ y ∈ S.comp E x, y ∉ Z := by
    by_contra hc
    push Not at hc
    exact hne (subset_antisymm hZ hc)
  have h1 := (mem_filter.1 (hZ hz)).2
  have h2 := (mem_filter.1 hy).2
  obtain ⟨a, b, h3, h4, h5, h6⟩ := cross_step (Z := (· ∈ Z))
    ((rtg_symm (fun _ _ h => Step.symm h) h1).trans h2) hz hyZ
  obtain ⟨_, hb, u, w, h7, rfl, rfl⟩ := h3
  exact ⟨u, w, h7, h5, comp_closed h7 (hZ h5) hb, h6⟩

/-- Take a quad `q` out of a tree `D`: at every side of `q` hangs a part (perhaps none). -/
theorem star {D : Finset Q} (hD : S.CC D) (hS : S.Sparse D) {q : Q} (hq : q ∈ D) :
    ∃ P : Fin 4 → Finset Q, (∀ j, q ∉ P j) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ x, x ∈ D ↔ x = q ∨ ∃ j, x ∈ P j) ∧
      ∀ j, (P j = ∅ ∧ ∀ v, S.HL (q, j) v → v.1 ∉ D) ∨
        (∃ v, S.HL (q, j) v ∧ v.1 ∈ P j ∧ S.CC (P j) ∧
          ∀ u w, S.HL u w → u.1 ∈ P j → w.1 ∈ D → w.1 ∉ P j → u = v) := by
  let P : Fin 4 → Finset Q := fun j =>
    if h : ∃ v, S.HL (q, j) v ∧ v.1 ∈ D then S.comp (D.erase q) h.choose.1 else ∅
  have noloop : ∀ u v, S.HL u v → u.1 = q → v.1 ≠ q := by
    intro u v h hu hv
    have h1 := hS {q} (singleton_subset_iff.2 hq) (singleton_nonempty _)
    have h2 : 0 < S.hs {q} := card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ _, by rw [hu]; exact mem_singleton_self _, v, h,
      by rw [hv]; exact mem_singleton_self _⟩⟩
    rw [card_singleton] at h1
    omega
  have P1 : ∀ j v, S.HL (q, j) v → v.1 ∈ D → P j = S.comp (D.erase q) v.1 := by
    intro j v h1 h2
    have h : ∃ v, S.HL (q, j) v ∧ v.1 ∈ D := ⟨v, h1, h2⟩
    simp only [P]
    rw [dite_eq_left h, h1.inj h.choose_spec.1]
  have P0 : ∀ j, (¬ ∃ v, S.HL (q, j) v ∧ v.1 ∈ D) → P j = ∅ := by
    intro j h; simp only [P]; rw [dite_eq_right h]
  have PE : ∀ j, P j ⊆ D.erase q := by
    intro j
    by_cases h : ∃ v, S.HL (q, j) v ∧ v.1 ∈ D
    · obtain ⟨v, h1, h2⟩ := h
      rw [P1 j v h1 h2]; exact filter_subset _ _
    · rw [P0 j h]; exact empty_subset _
  have Pq : ∀ j, q ∉ P j := fun j h => (mem_erase.1 (PE j h)).1 rfl
  have Pv : ∀ j v, S.HL (q, j) v → v.1 ∈ D → v.1 ∈ P j := by
    intro j v h1 h2
    rw [P1 j v h1 h2]
    exact mem_filter.2 ⟨mem_erase.2 ⟨noloop _ _ h1 rfl, h2⟩, .refl⟩
  have Pc : ∀ j, S.CC (P j) := by
    intro j
    by_cases h : ∃ v, S.HL (q, j) v ∧ v.1 ∈ D
    · obtain ⟨v, h1, h2⟩ := h
      rw [P1 j v h1 h2]; exact comp_cc _ _
    · rw [P0 j h]
      intro Z hZ hne _
      exact absurd (subset_empty.1 hZ) hne.ne_empty
  have PD : ∀ j, P j ⊆ D := fun j => (PE j).trans (erase_subset _ _)
  -- a part is closed in `D` without `q`
  have Pcl : ∀ j u w, S.HL u w → u.1 ∈ P j → w.1 ∈ D → w.1 ≠ q → w.1 ∈ P j := by
    intro j u w h1 h2 h3 h4
    by_cases h : ∃ v, S.HL (q, j) v ∧ v.1 ∈ D
    · obtain ⟨v, h5, h6⟩ := h
      rw [P1 j v h5 h6] at h2 ⊢
      exact comp_closed h1 h2 (mem_erase.2 ⟨h4, h3⟩)
    · rw [P0 j h] at h2; exact absurd h2 (notMem_empty _)
  have Pne : ∀ j x, x ∈ P j → ∃ v, S.HL (q, j) v ∧ v.1 ∈ D := by
    intro j x hx
    by_contra h
    rw [P0 j h] at hx; exact notMem_empty _ hx
  refine ⟨P, Pq, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨v, h1, h2⟩ := Pne i x hx
    obtain ⟨v', h3, h4⟩ := Pne j x hx'
    have h5 : v'.1 ∈ P i := by
      have e1 := (mem_filter.1 (P1 i v h1 h2 ▸ hx)).2
      have e2 := (mem_filter.1 (P1 j v' h3 h4 ▸ hx')).2
      rw [P1 i v h1 h2]
      exact mem_filter.2 ⟨PE j (Pv j v' h3 h4), e1.trans (rtg_symm (fun _ _ h => Step.symm h) e2)⟩
    have h6 := no_two hS (Pc i) (PD i) hq (Pq i) h1 h3 rfl rfl (Pv i v h1 h2) h5
    exact hij (congrArg Prod.snd h6)
  · intro x
    constructor
    · intro hx
      by_contra hc
      push Not at hc
      let Z := D.filter fun y => y = q ∨ ∃ j, y ∈ P j
      obtain ⟨u, w, h1, h2, h3, h4⟩ := hD Z (filter_subset _ _) ⟨q, mem_filter.2 ⟨hq, Or.inl rfl⟩⟩
        (by
          intro h
          rw [← h] at hx
          rcases (mem_filter.1 hx).2 with h' | ⟨j, h'⟩
          · exact hc.1 h'
          · exact hc.2 j h')
      apply h4
      refine mem_filter.2 ⟨h3, ?_⟩
      rcases (mem_filter.1 h2).2 with h5 | ⟨j, h5⟩
      · have h6 : u = (q, u.2) := by rw [← h5]
        exact Or.inr ⟨u.2, Pv u.2 w (h6 ▸ h1) h3⟩
      · by_cases h6 : w.1 = q
        · exact Or.inl h6
        · exact Or.inr ⟨j, Pcl j u w h1 h5 h3 h6⟩
    · rintro (rfl | ⟨j, h⟩)
      · exact hq
      · exact PD j h
  · intro j
    by_cases h : ∃ v, S.HL (q, j) v ∧ v.1 ∈ D
    · obtain ⟨v, h1, h2⟩ := h
      refine Or.inr ⟨v, h1, Pv j v h1 h2, Pc j, fun u w h3 h4 h5 h6 => ?_⟩
      have h7 : w.1 = q := by
        by_contra h7
        exact h6 (Pcl j u w h3 h4 h5 h7)
      have h8 := no_two hS (Pc j) (PD j) hq (Pq j) h1 h3.symm rfl h7 (Pv j v h1 h2) h4
      rw [← h8] at h3
      exact h3.symm.inj h1
    · refine Or.inl ⟨P0 j h, fun v h1 h2 => h ⟨v, h1, h2⟩⟩

theorem fin4_cover : ∀ i j : Fin 4, j ≠ i → j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by
  decide
theorem fin4_ne' : ∀ i : Fin 4, i ≠ i + 1 ∧ i ≠ i + 1 + 1 ∧ i ≠ i + 1 + 1 + 1 := by decide

/-- a side without hard link shows nothing or an exit -/
theorem look_empty {s : Sd Q} (h : ∀ v, ¬ S.HL s v) : ∃ A, S.Look ∅ s A := by
  rcases h1 : S.glue s with _ | t
  · exact ⟨_, .wall s h1⟩
  · by_cases h2 : S.lk s = s
    · exact absurd ⟨h1, h2⟩ (h t)
    · exact ⟨_, .exit s h2⟩

/-- A tree `D` behind the side `s` is seen. -/
theorem exists_look : ∀ (n : ℕ) (D : Finset Q), D.card = n → S.CC D → S.Sparse D → ∀ s t : Sd Q,
    S.HL s t → t.1 ∈ D → s.1 ∉ D → (∀ u w, S.HL u w → u.1 ∈ D → w.1 ∉ D → u = t) →
      ∃ A, S.Look D s A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hn hD hS s t hst htD hsD hout
  obtain ⟨P, Pq, Pd, Pm, Pj⟩ := star hD hS htD
  have PD : ∀ j, P j ⊆ D := fun j x hx => (Pm x).2 (Or.inr ⟨j, hx⟩)
  have hlook : ∀ j, j ≠ t.2 → ∃ A, S.Look (P j) (t.1, j) A := by
    intro j hj
    rcases Pj j with ⟨h1, h2⟩ | ⟨v, h1, h2, h3, h4⟩
    · rw [h1]
      refine look_empty fun v hv => ?_
      have := hout _ _ hv htD (h2 v hv)
      exact hj (congrArg Prod.snd this)
    · refine ih (P j).card ?_ (P j) rfl h3 (fun Z hZ => hS Z (hZ.trans (PD j))) _ v h1 h2 (Pq j) ?_
      · rw [← hn]
        exact card_lt_card ((ssubset_iff_of_subset (PD j)).2 ⟨t.1, htD, Pq j⟩)
      · intro u w h5 h6 h7
        by_cases h8 : w.1 ∈ D
        · exact h4 u w h5 h6 h8 h7
        · have := hout u w h5 (PD j h6) h8
          rw [this] at h6; exact absurd h6 (Pq j)
  have hP0 : P t.2 = ∅ := by
    rcases Pj t.2 with ⟨h1, _⟩ | ⟨v, h1, h2, _⟩
    · exact h1
    · have h3 : v = s := h1.inj hst.symm
      rw [h3] at h2; exact absurd (PD _ h2) hsD
  obtain ⟨n1, n2, n3⟩ := fin4_ne' t.2
  obtain ⟨m1, m2, m3⟩ := fin4_ne t.2
  obtain ⟨A1, l1⟩ := hlook (t.2 + 1) n1.symm
  obtain ⟨A2, l2⟩ := hlook (t.2 + 1 + 1) n2.symm
  obtain ⟨A3, l3⟩ := hlook (t.2 + 1 + 1 + 1) n3.symm
  have hDe : D = insert t.1 (P (t.2 + 1) ∪ (P (t.2 + 1 + 1) ∪ P (t.2 + 1 + 1 + 1))) := by
    ext x
    rw [Pm x]
    simp only [mem_insert, mem_union]
    constructor
    · rintro (h | ⟨j, h⟩)
      · exact Or.inl h
      · right
        by_cases hj : j = t.2
        · rw [hj, hP0] at h; exact absurd h (notMem_empty _)
        · rcases fin4_cover t.2 j hj with rfl | rfl | rfl <;> tauto
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩
  refine ⟨.quad A1 A2 A3, ?_⟩
  rw [hDe]
  rw [hDe] at hsD
  exact .quad s t hst.1 hst.2 l1 l2 l3 (Pq _) (Pq _) (Pq _) (Pd _ _ m1) (Pd _ _ m2) (Pd _ _ m3) hsD

/-- **A tree is shown by a `QuadTree`.** -/
theorem exists_shows {D : Finset Q} (hD : S.CC D) (hS : S.Sparse D) (hne : D.Nonempty)
    (hout : ∀ u w, S.HL u w → u.1 ∈ D → w.1 ∈ D) : ∃ T, S.Shows D T := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨P, Pq, Pd, Pm, Pj⟩ := star hD hS hq
  have PD : ∀ j, P j ⊆ D := fun j x hx => (Pm x).2 (Or.inr ⟨j, hx⟩)
  have hlook : ∀ j, ∃ A, S.Look (P j) (q, j) A := by
    intro j
    rcases Pj j with ⟨h1, h2⟩ | ⟨v, h1, h2, h3, h4⟩
    · rw [h1]
      exact look_empty fun v hv => h2 v hv (hout _ _ hv hq)
    · exact exists_look _ (P j) rfl h3 (fun Z hZ => hS Z (hZ.trans (PD j))) _ v h1 h2 (Pq j)
        fun u w h5 h6 h7 => h4 u w h5 h6 (hout _ _ h5 (PD j h6)) h7
  obtain ⟨A0, l0⟩ := hlook 0
  obtain ⟨A1, l1⟩ := hlook 1
  obtain ⟨A2, l2⟩ := hlook 2
  obtain ⟨A3, l3⟩ := hlook 3
  refine ⟨_, q, P 0, P 1, P 2, P 3, A0, A1, A2, A3, l0, l1, l2, l3, Pq 0, Pq 1, Pq 2, Pq 3,
    Pd _ _ (by decide), Pd _ _ (by decide), Pd _ _ (by decide), Pd _ _ (by decide),
    Pd _ _ (by decide), Pd _ _ (by decide), ?_, rfl⟩
  ext x
  rw [Pm x]
  simp only [mem_insert, mem_union]
  constructor
  · rintro (h | ⟨j, h⟩)
    · exact Or.inl h
    · right
      fin_cases j
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩

/-! ## The pieces -/

theorem region_cc (q : Q) : S.CC (S.region q) := by
  rintro Z hZ ⟨z, hz⟩ hne
  obtain ⟨y, hy, hyZ⟩ : ∃ y ∈ S.region q, y ∉ Z := by
    by_contra hc
    push Not at hc
    exact hne (subset_antisymm hZ hc)
  have h1 : Relation.ReflTransGen S.RegAdj z y := by
    rw [← mem_region, region_eq (hZ hz)]; exact hy
  obtain ⟨a, b, h3, _, h5, h6⟩ := cross_step (Z := (· ∈ Z)) h1 hz hyZ
  obtain ⟨⟨u, w, h7, rfl, rfl⟩, h8, h9⟩ := h3
  have h10 : S.HL u w := ⟨h7, lk_hard h7 (not_or.2 ⟨h8, h9⟩)⟩
  refine ⟨u, w, h10, h5, ?_, h6⟩
  rw [← region_eq (hZ h5), ← region_hard h7 h10.2]
  exact region_self _

theorem region_out {q : Q} (u w : Sd Q) (h : S.HL u w) (hu : u.1 ∈ S.region q) :
    w.1 ∈ S.region q := by
  rw [← region_eq hu, ← region_hard h.1 h.2]
  exact region_self _

/-- twice the links of a region of quads which are not straight -/
theorem hs_region {q : Q} (hq : ¬ S.Straight q) : S.hs (S.region q) = 2 * S.inner (S.region q) := by
  have hns : ∀ x ∈ S.region q, ¬ S.Straight x := by
    intro x hx
    rcases Relation.ReflTransGen.cases_tail (mem_region.1 hx) with h | ⟨y, _, h⟩
    · rw [h]; exact hq
    · exact h.2.2
  have hHL : ∀ u w : Sd Q, S.glue u = some w → u.1 ∈ S.region q → w.1 ∈ S.region q → S.HL u w :=
    fun u w h1 h2 h3 => ⟨h1, lk_hard h1 (not_or.2 ⟨hns _ h2, hns _ h3⟩)⟩
  have e1 : S.hs (S.region q) =
      (univ.filter fun u : Sd Q => u.Even ∧ u.1 ∈ S.region q ∧
        ∃ w, S.glue u = some w ∧ w.1 ∈ S.region q).card +
      (univ.filter fun u : Sd Q => ¬ u.Even ∧ u.1 ∈ S.region q ∧
        ∃ w, S.glue u = some w ∧ w.1 ∈ S.region q).card := by
    rw [← card_union_of_disjoint]
    · unfold hs
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨h1, w, h2, h3⟩
        by_cases he : u.Even
        · exact Or.inl ⟨he, h1, w, h2.1, h3⟩
        · exact Or.inr ⟨he, h1, w, h2.1, h3⟩
      · rintro (⟨_, h1, w, h2, h3⟩ | ⟨_, h1, w, h2, h3⟩)
        · exact ⟨h1, w, hHL u w h2 h1 h3, h3⟩
        · exact ⟨h1, w, hHL u w h2 h1 h3, h3⟩
    · rw [Finset.disjoint_left]
      intro u h1 h2
      exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2.1
  have e2 : (univ.filter fun u : Sd Q => ¬ u.Even ∧ u.1 ∈ S.region q ∧
      ∃ w, S.glue u = some w ∧ w.1 ∈ S.region q).card = S.inner (S.region q) := by
    unfold inner
    refine Finset.card_bij' (fun u _ => (S.glue u).getD u) (fun u _ => (S.glue u).getD u) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      obtain ⟨h1, h2, w, h3, h4⟩ := hu
      rw [h3]
      refine ⟨?_, h4, u, S.symm _ _ h3, h2⟩
      by_contra h5
      exact h1 ((S.parity _ _ h3).2 h5)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      obtain ⟨h1, h2, w, h3, h4⟩ := hu
      rw [h3]
      exact ⟨(S.parity _ _ h3).1 h1, h4, u, S.symm _ _ h3, h2⟩
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      obtain ⟨_, _, w, h3, _⟩ := hu
      simp only [h3, Option.getD_some, S.symm _ _ h3]
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      obtain ⟨_, _, w, h3, _⟩ := hu
      simp only [h3, Option.getD_some, S.symm _ _ h3]
  rw [e1, e2]
  have e3 : (univ.filter fun u : Sd Q => u.Even ∧ u.1 ∈ S.region q ∧
      ∃ w, S.glue u = some w ∧ w.1 ∈ S.region q).card = S.inner (S.region q) := rfl
  rw [e3]; ring

/-- a single straight quad has no hard link -/
theorem hs_straight {q : Q} (hq : S.Straight q) : S.hs (S.region q) = 0 := by
  unfold hs
  rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  simp only [mem_filter, mem_univ, true_and] at hu
  obtain ⟨h1, w, h2, _⟩ := hu
  rw [region_straight hq, mem_singleton] at h1
  have h3 := lk_soft h2.1 (Or.inl (h1 ▸ hq))
  rw [h2.2] at h3
  exact S.glue_ne h2.1 h3

/-- **A piece of kind (T), or a straight quad, is shown by a `QuadTree`.** -/
theorem region_shows {q : Q} (h : S.Straight q ∨ (¬ S.Straight q ∧ S.KindT (S.region q))) :
    ∃ T, S.Shows (S.region q) T := by
  have hne : (S.region q).Nonempty := ⟨q, region_self q⟩
  refine exists_shows (region_cc q) ((region_cc q).sparse ?_) hne region_out
  rcases h with h | ⟨h, h1, _⟩
  · rw [hs_straight h, region_straight h, card_singleton]
  · rw [hs_region h]; omega

end QuadComplex
end RightAngle
