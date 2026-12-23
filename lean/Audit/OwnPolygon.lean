module

public import ArtGallery

/-! # My own words for a polygon

Written from the textbook definition, without the package's `Polygon`:
`n ≥ 3` different points `v 0, .., v (n-1)`; edge `i` joins `v i` to the next point (cyclically);
edges that follow each other meet only in their common corner; other edges do not meet.
Orthogonal: every edge is horizontal or vertical.  A corner of 180 degrees is ALLOWED here. -/

@[expose] public section

namespace Own
open Set

abbrev Plane := ℝ × ℝ

/-- the edge from corner `i` to the next one -/
def side {n : ℕ} (v : Fin n → Plane) (i : Fin n) : Set Plane := segment ℝ (v i) (v (finRotate n i))

/-- the closed curve -/
def curve {n : ℕ} (v : Fin n → Plane) : Set Plane := ⋃ i, side v i

structure OrthogonalPolygon {n : ℕ} (v : Fin n → Plane) : Prop where
  three : 3 ≤ n
  different : Function.Injective v
  horizontal_or_vertical : ∀ i, (v i).2 = (v (finRotate n i)).2 ∨ (v i).1 = (v (finRotate n i)).1
  consecutive : ∀ i, side v i ∩ side v (finRotate n i) = {v (finRotate n i)}
  others : ∀ i j, i ≠ j → finRotate n i ≠ j → finRotate n j ≠ i → side v i ∩ side v j = ∅

/-! ## Taking out the corners of 180 degrees; the result is a polygon of the package -/

/-- the conditions with `+ 1` (for the induction) -/
structure Cl {m : ℕ} (v : Fin (m + 1) → Plane) : Prop where
  ne : ∀ i, v i ≠ v (i + 1)
  hv : ∀ i, (v i).2 = (v (i + 1)).2 ∨ (v i).1 = (v (i + 1)).1
  adj : ∀ i, ∀ z ∈ segment ℝ (v i) (v (i + 1)), z ∈ segment ℝ (v (i + 1)) (v (i + 1 + 1)) → z = v (i + 1)
  far : ∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
    Disjoint (segment ℝ (v i) (v (i + 1))) (segment ℝ (v j) (v (j + 1)))

theorem seg_h {a b y : ℝ} : segment ℝ ((a, y) : Plane) (b, y) = {z | z.2 = y ∧ z.1 ∈ uIcc a b} := by
  rw [← Prod.image_mk_segment_left, segment_eq_uIcc]
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
  · rintro ⟨h1, h2⟩; exact ⟨z.1, h2, Prod.ext rfl h1.symm⟩

theorem seg_v {a b x : ℝ} : segment ℝ ((x, a) : Plane) (x, b) = {z | z.1 = x ∧ z.2 ∈ uIcc a b} := by
  rw [← Prod.image_mk_segment_right, segment_eq_uIcc]
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
  · rintro ⟨h1, h2⟩; exact ⟨z.2, h2, Prod.ext h1.symm rfl⟩

/-- three points on a horizontal or vertical line, the two segments meeting only in the middle one -/
theorem line3 {a b c : Plane} (hab : a ≠ b)
    (h : (a.2 = b.2 ∧ b.2 = c.2) ∨ (a.1 = b.1 ∧ b.1 = c.1))
    (hm : ∀ z ∈ segment ℝ a b, z ∈ segment ℝ b c → z = b) (hbc : b ≠ c) :
    segment ℝ a c = segment ℝ a b ∪ segment ℝ b c ∧ a ≠ c := by
  have hac : a ≠ c := by
    rintro rfl
    exact hab (hm a (left_mem_segment _ _ _) (right_mem_segment _ _ _))
  refine ⟨?_, hac⟩
  have key : ∀ p q r : ℝ, p ≠ q → q ≠ r → (∀ t ∈ uIcc p q, t ∈ uIcc q r → t = q) →
      uIcc p r = uIcc p q ∪ uIcc q r := by
    intro p q r h1 h2 h3
    suffices h6 : q ∈ uIcc p r from Set.Subset.antisymm uIcc_subset_uIcc_union_uIcc
      (union_subset (uIcc_subset_uIcc left_mem_uIcc h6) (uIcc_subset_uIcc h6 right_mem_uIcc))
    rcases lt_or_gt_of_ne h1 with h4 | h4 <;> rcases lt_or_gt_of_ne h2 with h5 | h5
    · exact mem_uIcc.2 (.inl ⟨h4.le, h5.le⟩)
    · exfalso
      have := h3 (max p r) (mem_uIcc.2 (.inl ⟨le_max_left _ _, max_le h4.le h5.le⟩))
        (mem_uIcc.2 (.inr ⟨le_max_right _ _, max_le h4.le h5.le⟩))
      rcases max_choice p r with h6 | h6 <;> rw [h6] at this <;> linarith
    · exfalso
      have := h3 (min p r) (mem_uIcc.2 (.inr ⟨le_min h4.le h5.le, min_le_left _ _⟩))
        (mem_uIcc.2 (.inl ⟨le_min h4.le h5.le, min_le_right _ _⟩))
      rcases min_choice p r with h6 | h6 <;> rw [h6] at this <;> linarith
    · exact mem_uIcc.2 (.inr ⟨h5.le, h4.le⟩)
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 h2 <;> subst h1 <;> subst h2
  · have h3 := key a1 b1 c1 (fun h => hab (by rw [h])) (fun h => hbc (by rw [h])) (fun t ht hu => by
      have := hm (t, a2) (by rw [seg_h]; exact ⟨rfl, ht⟩) (by rw [seg_h]; exact ⟨rfl, hu⟩)
      exact congrArg Prod.fst this)
    simp only [seg_h, h3]; ext z; simp only [mem_ofPred_eq, mem_union]; tauto
  · have h3 := key a2 b2 c2 (fun h => hab (by rw [h])) (fun h => hbc (by rw [h])) (fun t ht hu => by
      have := hm (a1, t) (by rw [seg_v]; exact ⟨rfl, ht⟩) (by rw [seg_v]; exact ⟨rfl, hu⟩)
      exact congrArg Prod.snd this)
    simp only [seg_v, h3]; ext z; simp only [mem_ofPred_eq, mem_union]; tauto

theorem Cl.rot {m : ℕ} {v : Fin (m + 1) → Plane} (h : Cl v) (k : Fin (m + 1)) :
    Cl (fun i => v (i + k)) := by
  have e : ∀ i : Fin (m + 1), i + 1 + k = i + k + 1 := fun i => add_right_comm i 1 k
  constructor
  · intro i; simp only [e]; exact h.ne _
  · intro i; simp only [e]; exact h.hv _
  · intro i; simp only [e]; exact h.adj _
  · intro i j h1 h2 h3
    simp only [e]
    refine h.far _ _ (fun h4 => h1 (add_right_cancel h4)) (fun h4 => h2 ?_) (fun h4 => h3 ?_)
    · rw [← e] at h4; exact add_right_cancel h4
    · rw [← e] at h4; exact add_right_cancel h4

/-- taking out the last corner, if it is flat -/
theorem Cl.drop {m : ℕ} {v : Fin (m + 1 + 1) → Plane} (h : Cl v)
    (hs : segment ℝ (v (Fin.last m).castSucc) (v 0) =
      segment ℝ (v (Fin.last m).castSucc) (v (Fin.last (m + 1))) ∪ segment ℝ (v (Fin.last (m + 1))) (v 0))
    (hn : v (Fin.last m).castSucc ≠ v 0)
    (hl : (v (Fin.last m).castSucc).2 = (v 0).2 ∨ (v (Fin.last m).castSucc).1 = (v 0).1) :
    Cl (fun i : Fin (m + 1) => v i.castSucc) ∧
      (⋃ i, segment ℝ (v i) (v (i + 1))) =
        ⋃ i : Fin (m + 1), segment ℝ (v i.castSucc) (v (i + 1).castSucc) := by
  have e1 : (Fin.last m).castSucc + 1 = Fin.last (m + 1) := by
    simp [Fin.ext_iff, Fin.val_add_one]
  have e2 : Fin.last (m + 1) + 1 = 0 := Fin.last_add_one _
  have e3 : Fin.last m + 1 = 0 := Fin.last_add_one _
  have e4 : ∀ i : Fin (m + 1), i ≠ Fin.last m → (i + 1).castSucc = i.castSucc + 1 := by
    intro i hi
    have h1 : i.val ≠ m := fun h => hi (Fin.ext h)
    simp [Fin.ext_iff, Fin.val_add_one, h1, i.isLt.ne]
  -- at least three corners stay
  have hm : 2 ≤ m := by
    by_contra hm
    have a1 := h.adj (Fin.last m).castSucc
    rw [e1, e2] at a1
    have b1 : v (Fin.last (m + 1)) ∈ segment ℝ (v (Fin.last m).castSucc) (v 0) := by
      rw [hs]; exact .inl (right_mem_segment _ _ _)
    have n1 := h.ne (Fin.last m).castSucc
    rw [e1] at n1
    have n2 := h.ne (Fin.last (m + 1))
    rw [e2] at n2
    interval_cases m
    · exact hn rfl
    · have a2 := h.adj 0
      have : v (Fin.last (1 + 1)) = v (0 + 1) := a2 _ (by rw [segment_symm]; exact b1)
        (right_mem_segment _ _ _)
      exact n1 this.symm
  have v1 : ∀ i : Fin (m + 1), i ≠ Fin.last m → i.val < m := fun i hi =>
    lt_of_le_of_ne (Nat.lt_succ_iff.1 i.isLt) fun h => hi (Fin.ext h)
  have nx : ∀ i : Fin (m + 1), i ≠ Fin.last m → (i + 1).val = i.val + 1 := by
    intro i hi; rw [Fin.val_add_one, ite_eq_right hi]
  have nx' : ∀ i : Fin (m + 1 + 1), i.val < m + 1 → (i + 1).val = i.val + 1 := by
    intro i hi; rw [Fin.val_add_one, ite_eq_right (fun h => by rw [h] at hi; simp at hi)]
  have zz : ((0 : Fin (m + 1 + 1)).val) = 0 := rfl
  -- an edge that is not next to the long one
  have far1 : ∀ j : Fin (m + 1), j ≠ Fin.last m → j ≠ 0 → j + 1 ≠ Fin.last m →
      Disjoint (segment ℝ (v j.castSucc) (v (j.castSucc + 1)))
        (segment ℝ (v (Fin.last m).castSucc) (v 0)) := by
    intro j h1 h2 h3
    have w1 := v1 j h1
    have w2 : j.val ≠ 0 := fun h => h2 (Fin.ext h)
    have w3 : j.val + 1 ≠ m := fun h => h3 (Fin.ext (by rw [nx j h1]; exact h))
    have w4 := nx' j.castSucc j.isLt
    rw [hs, Set.disjoint_union_right]
    constructor
    · have := h.far j.castSucc (Fin.last m).castSucc (fun h => h1 (Fin.castSucc_injective _ h))
        (fun h => by have := congrArg Fin.val h; rw [w4] at this; simp at this; omega)
        (fun h => by rw [e1] at h; have := congrArg Fin.val h; simp at this; omega)
      rwa [e1] at this
    · have := h.far j.castSucc (Fin.last (m + 1))
        (fun h => by have := congrArg Fin.val h; simp at this; omega)
        (fun h => by have := congrArg Fin.val h; rw [w4] at this; simp at this; omega)
        (fun h => by rw [e2] at h; have := congrArg Fin.val h; simp at this; omega)
      rwa [e2] at this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i = Fin.last m
    · subst hi; simp only [e3]; exact hn
    · simp only [e4 i hi]; exact h.ne _
  · intro i
    by_cases hi : i = Fin.last m
    · subst hi; simp only [e3]; exact hl
    · simp only [e4 i hi]; exact h.hv _
  · intro i z
    by_cases hi : i = Fin.last m
    · subst hi
      have h0 : (0 : Fin (m + 1)) ≠ Fin.last m := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp only [e3, e4 0 h0]
      intro z1 z2
      change z ∈ segment ℝ (v (Fin.last m).castSucc) (v 0) at z1
      change z ∈ segment ℝ (v 0) (v (0 + 1)) at z2
      rw [hs] at z1
      rcases z1 with z1 | z1
      · exfalso
        have := h.far (Fin.last m).castSucc 0
          (fun h => by have := congrArg Fin.val h; simp at this; omega)
          (fun h => by rw [e1] at h; have := congrArg Fin.val h; simp at this)
          (fun h => by have := congrArg Fin.val h; rw [nx' 0 (by simp)] at this; simp at this; omega)
        rw [e1] at this
        exact Set.disjoint_left.1 this z1 z2
      · have := h.adj (Fin.last (m + 1)) z
        rw [e2] at this
        exact this z1 z2
    · by_cases hj : i + 1 = Fin.last m
      · simp only [hj, e3]
        have hc : i.castSucc + 1 = (Fin.last m).castSucc := by rw [← e4 i hi, hj]
        intro z1 z2
        change z ∈ segment ℝ (v (Fin.last m).castSucc) (v 0) at z2
        rw [hs] at z2
        rcases z2 with z2 | z2
        · have := h.adj i.castSucc z
          rw [hc, e1] at this
          exact this z1 z2
        · exfalso
          have w5 : i.val + 1 = m := by rw [← nx i hi, hj]; rfl
          have := h.far i.castSucc (Fin.last (m + 1))
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            (fun h => by rw [hc] at h; have := congrArg Fin.val h; simp at this)
            (fun h => by rw [e2] at h; have := congrArg Fin.val h; simp at this; omega)
          rw [hc, e2] at this
          exact Set.disjoint_left.1 this z1 z2
      · simp only [e4 i hi, e4 (i + 1) hj]
        exact h.adj _ z
  · intro i j h1 h2 h3
    by_cases hi : i = Fin.last m
    · subst hi
      have hj : j ≠ Fin.last m := h1.symm
      simp only [e3, e4 j hj]
      exact (far1 j hj (fun h => h2 (by rw [e3, h])) h3).symm
    · by_cases hj : j = Fin.last m
      · subst hj
        simp only [e3, e4 i hi]
        exact far1 i hi (fun h => h3 (by rw [e3, h])) h2
      · simp only [e4 i hi, e4 j hj]
        refine h.far _ _ (fun h => h1 (Fin.castSucc_injective _ h)) (fun h => h2 ?_) (fun h => h3 ?_)
        · rw [← e4 i hi] at h; exact Fin.castSucc_injective _ h
        · rw [← e4 j hj] at h; exact Fin.castSucc_injective _ h
  · ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => rw [e2] at hi; exact ⟨Fin.last m, by rw [e3]; change z ∈ segment ℝ (v (Fin.last m).castSucc) (v 0); rw [hs]; exact .inr hi⟩
      | cast i =>
        by_cases h1 : i = Fin.last m
        · subst h1; rw [e1] at hi
          exact ⟨Fin.last m, by rw [e3]; change z ∈ segment ℝ (v (Fin.last m).castSucc) (v 0); rw [hs]; exact .inl hi⟩
        · exact ⟨i, by rw [e4 i h1]; exact hi⟩
    · rintro ⟨i, hi⟩
      by_cases h1 : i = Fin.last m
      · subst h1; rw [e3] at hi
        change z ∈ segment ℝ (v (Fin.last m).castSucc) (v 0) at hi
        rw [hs] at hi
        rcases hi with hi | hi
        · exact ⟨(Fin.last m).castSucc, by rw [e1]; exact hi⟩
        · exact ⟨Fin.last (m + 1), by rw [e2]; exact hi⟩
      · exact ⟨i.castSucc, by rw [← e4 i h1]; exact hi⟩

/-- **Every such polygon is, as a curve, a `Polygon` of the package with at most as many corners.** -/
theorem Cl.toRooms : ∀ {m : ℕ} {v : Fin (m + 1) → Plane}, Cl v →
    ∃ C : Rooms.Polygon, C.N ≤ m + 1 ∧ (∀ j, ∃ i, C.corner j = v i) ∧
      C.carrier = ⋃ i, segment ℝ (v i) (v (i + 1)) := by
  intro m
  induction m with
  | zero => intro v h; exact absurd (congrArg v (Subsingleton.elim (0 : Fin 1) (0 + 1))) (h.ne 0)
  | succ m ih =>
    intro v h
    by_cases hf : ∃ k, ((v k).2 = (v (k + 1)).2 ∧ (v (k + 1)).2 = (v (k + 1 + 1)).2) ∨
        ((v k).1 = (v (k + 1)).1 ∧ (v (k + 1)).1 = (v (k + 1 + 1)).1)
    · obtain ⟨k, hk⟩ := hf
      -- turn the numbers so that the flat corner is the last one
      have h' := h.rot (k + 1 + 1)
      have e1 : (Fin.last m).castSucc + 1 = Fin.last (m + 1) := by
        simp [Fin.ext_iff, Fin.val_add_one]
      have e2 : Fin.last (m + 1) + 1 = 0 := Fin.last_add_one _
      have l1 : Fin.last (m + 1) + (k + 1 + 1) = k + 1 := by
        rw [add_comm (k + 1) 1, ← add_assoc, e2, zero_add]
      have l2 : (Fin.last m).castSucc + (k + 1 + 1) = k := by
        have : (Fin.last m).castSucc + (k + 1 + 1) = (Fin.last m).castSucc + 1 + 1 + k := by abel
        rw [this, e1, e2, zero_add]
      obtain ⟨s1, s2⟩ := line3 (h.ne k) hk (h.adj k) (h.ne (k + 1))
      obtain ⟨d1, d2⟩ := h'.drop (by simp only [l1, l2, zero_add]; exact s1)
        (by simp only [l2, zero_add]; exact s2)
        (by simp only [l2, zero_add]; rcases hk with hk | hk
            · exact .inl (hk.1.trans hk.2)
            · exact .inr (hk.1.trans hk.2))
      obtain ⟨C, c1, c2, c3⟩ := ih d1
      refine ⟨C, by omega, fun j => ?_, ?_⟩
      · obtain ⟨i, hi⟩ := c2 j; exact ⟨_, hi⟩
      · rw [c3, ← d2]
        ext z
        simp only [mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i + (k + 1 + 1), by rwa [← add_right_comm i 1]⟩
        · rintro ⟨i, hi⟩
          refine ⟨i - (k + 1 + 1), ?_⟩
          have e5 : i - (k + 1 + 1) + (k + 1 + 1) = i := sub_add_cancel _ _
          have e6 : i - (k + 1 + 1) + 1 + (k + 1 + 1) = i + 1 := by
            rw [add_right_comm (i - (k + 1 + 1)) 1 (k + 1 + 1), e5]
          rw [e5, e6]; exact hi
    · push Not at hf
      have turn : ∀ i : Fin (m + 1 + 1), ((v i).2 = (v (i + 1)).2 ∧ (v (i + 1)).1 = (v (i + 1 + 1)).1) ∨
          ((v i).1 = (v (i + 1)).1 ∧ (v (i + 1)).2 = (v (i + 1 + 1)).2) := ?_
      · exact ⟨{ N := m + 1 + 1, corner := v, ne_next := h.ne, turn := turn, simple := h.far },
          le_rfl, fun j => ⟨j, rfl⟩, rfl⟩
      intro i
      have h1 := h.hv i
      have h2 := h.hv (i + 1)
      have h3 := hf i
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd h2 (h3.1 h1)
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
      · exact absurd h2 (h3.2 h1)

theorem OrthogonalPolygon.cl {m : ℕ} {v : Fin (m + 1) → Plane} (h : OrthogonalPolygon v) : Cl v := by
  have e : ∀ i : Fin (m + 1), finRotate (m + 1) i = i + 1 := fun i => finRotate_apply i
  refine ⟨fun i hi => ?_, fun i => ?_, fun i z h1 h2 => ?_, fun i j h1 h2 h3 => ?_⟩
  · have h1 := h.different hi
    have h2 := h.three
    have := congrArg Fin.val h1
    rw [Fin.val_add_one] at this
    split_ifs at this with h3
    · rw [h3] at this; simp at this; omega
    · omega
  · have := h.horizontal_or_vertical i; rwa [e] at this
  · have := h.consecutive i
    simp only [side, e] at this
    exact Set.mem_singleton_iff.1 (this ▸ ⟨h1, h2⟩)
  · have := h.others i j h1 (by rwa [e]) (by rwa [e])
    simp only [side, e] at this
    exact Set.disjoint_iff_inter_eq_empty.2 this

theorem OrthogonalPolygon.toRooms {n : ℕ} {v : Fin n → Plane} (h : OrthogonalPolygon v) :
    ∃ C : Rooms.Polygon, C.N ≤ n ∧ (∀ j, ∃ i, C.corner j = v i) ∧ C.carrier = curve v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.three; omega⟩
  obtain ⟨C, h1, h2, h3⟩ := h.cl.toRooms
  refine ⟨C, h1, h2, h3.trans ?_⟩
  simp only [curve, side]
  exact iUnion_congr fun i => by rw [finRotate_apply i]

/-- Conversely the corners of a package polygon are all different, there are at least four and an even number of them:
no degenerate "polygon" is let in. -/
theorem rooms_even (C : Rooms.Polygon) : Even C.N ∧ 4 ≤ C.N := by
  obtain ⟨N, v, ne, turn, simple⟩ := C
  rename_i pos
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := pos.out; omega⟩
  change Even (m + 1) ∧ 4 ≤ m + 1
  let v' : Fin (m + 1) → Plane := v
  have ne' : ∀ i : Fin (m + 1), v' i ≠ v' (i + 1) := ne
  have turn' : ∀ i : Fin (m + 1), ((v' i).2 = (v' (i + 1)).2 ↔ (v' (i + 1)).2 ≠ (v' (i + 1 + 1)).2) := by
    intro i
    have h1 := ne' i; have h2 := ne' (i + 1)
    rcases (turn i : ((v' i).2 = (v' (i + 1)).2 ∧ (v' (i + 1)).1 = (v' (i + 1 + 1)).1) ∨
      ((v' i).1 = (v' (i + 1)).1 ∧ (v' (i + 1)).2 = (v' (i + 1 + 1)).2)) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨fun _ h5 => h2 (Prod.ext h4 h5), fun _ => h3⟩
    · exact ⟨fun h5 => absurd (Prod.ext h3 h5) h1, fun h5 => absurd h4 h5⟩
  -- edges alternate, so going round once (N steps) has an even number of steps
  have alt : ∀ k : ℕ, ((v' (Fin.ofNat (m + 1) k)).2 = (v' (Fin.ofNat (m + 1) k + 1)).2 ↔
      ((v' 0).2 = (v' (0 + 1)).2 ↔ Even k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : Fin.ofNat (m + 1) (k + 1) = Fin.ofNat (m + 1) k + 1 := by
        ext; simp [Fin.val_add, Fin.ofNat]
      have := turn' (Fin.ofNat (m + 1) k)
      rw [e, Nat.even_add_one]; tauto
  have h1 := alt (m + 1)
  have e : Fin.ofNat (m + 1) (m + 1) = 0 := by ext; simp [Fin.ofNat]
  rw [e] at h1
  have h2 : Even (m + 1) := by tauto
  refine ⟨h2, ?_⟩
  by_contra h3
  obtain rfl : m = 1 := by rcases h2 with ⟨r, hr⟩; omega
  have h4 := turn' 0
  have h5 := ne' 0
  have h6 : (0 : Fin 2) + 1 + 1 = 0 := rfl
  rw [h6] at h4
  exact absurd (h4.trans ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩) (by tauto)

end Own
