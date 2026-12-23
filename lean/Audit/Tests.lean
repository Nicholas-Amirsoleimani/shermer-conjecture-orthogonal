module

public import Audit.OwnPolygon

/-! # Tests of the package's definitions

1. an L-shaped hexagon satisfies `IsRegion` with h = 0, n = 6;
2. a rectangle 5 x 4 with an off-centre rectangular hole satisfies it with h = 1, n = 8 (written without
   looking at the proofs in Rooms/Check.lean; only the statement of that file was read);
3. the union of the edges alone never satisfies it, for any polygons;
4. in 2 no single corner sees everything (while the theorem gives two guards). -/

@[expose] public section

namespace Tests
open Set Rooms

/-- the points of an upright or level edge -/
theorem seg_box {a b c d : ℝ} (h : a = c ∨ b = d) : segment ℝ ((a, b) : Pt) (c, d) =
    {z | min a c ≤ z.1 ∧ z.1 ≤ max a c ∧ min b d ≤ z.2 ∧ z.2 ≤ max b d} := by
  rcases h with rfl | rfl
  · rw [Own.seg_v, uIcc]; ext z
    simp only [mem_ofPred_eq, min_self, max_self, mem_Icc]
    exact ⟨fun h => ⟨h.1.ge, h.1.le, h.2⟩, fun h => ⟨le_antisymm h.2.1 h.1, h.2.2⟩⟩
  · rw [Own.seg_h, uIcc]; ext z
    simp only [mem_ofPred_eq, min_self, max_self, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.2.2, h.1.ge, h.1.le⟩, fun h => ⟨le_antisymm h.2.2.2 h.2.2.1, h.1, h.2.1⟩⟩

/-- an inner point can be moved a little along both diagonals -/
theorem diag {P : Set Pt} {z : Pt} (hz : z ∈ interior P) : ∃ e > 0, (z.1 + e, z.2 + e) ∈ P ∧
    (z.1 - e, z.2 - e) ∈ P ∧ (z.1 + e, z.2 - e) ∈ P ∧ (z.1 - e, z.2 + e) ∈ P := by
  obtain ⟨r, h1, h2⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  have h3 : |r / 2| < r := by rw [abs_of_pos (by linarith)]; linarith
  refine ⟨r / 2, by linarith, ?_, ?_, ?_, ?_⟩ <;> refine h2 ?_ <;>
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_sub_cancel_left, abs_neg,
      max_self] <;> exact h3

theorem box_mem {P : Set Pt} {a b c d : ℝ} (h1 : a < b) (h2 : c < d) (h : Ioo a b ×ˢ Ioo c d ⊆ P) :
    Icc a b ×ˢ Icc c d ⊆ closure (interior P) := by
  have : closure (Ioo a b ×ˢ Ioo c d) = Icc a b ×ˢ Icc c d := by
    rw [closure_prod_eq, closure_Ioo h1.ne, closure_Ioo h2.ne]
  rw [← this]
  exact closure_mono (interior_maximal h (isOpen_Ioo.prod isOpen_Ioo))

/-! ## 1. The L -/

def Lc : Fin 6 → Pt := ![(0, 0), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2)]

/-- edge by edge: least and greatest x, least and greatest y -/
theorem Ledge (i : Fin 6) (z : Pt) : z ∈ segment ℝ (Lc i) (Lc (i + 1)) ↔
    (![0, 2, 1, 1, 0, 0] i : ℝ) ≤ z.1 ∧ z.1 ≤ (![2, 2, 2, 1, 1, 0] i : ℝ) ∧
    (![0, 0, 1, 1, 2, 0] i : ℝ) ≤ z.2 ∧ z.2 ≤ (![0, 1, 1, 2, 2, 2] i : ℝ) := by
  fin_cases i
  · change z ∈ segment ℝ ((0, 0) : Pt) (2, 0) ↔ _
    rw [seg_box (by norm_num)]; norm_num
  · change z ∈ segment ℝ ((2, 0) : Pt) (2, 1) ↔ _
    rw [seg_box (by norm_num)]; norm_num
  · change z ∈ segment ℝ ((2, 1) : Pt) (1, 1) ↔ _
    rw [seg_box (by norm_num)]; norm_num
  · change z ∈ segment ℝ ((1, 1) : Pt) (1, 2) ↔ _
    rw [seg_box (by norm_num)]; norm_num
  · change z ∈ segment ℝ ((1, 2) : Pt) (0, 2) ↔ _
    rw [seg_box (by norm_num)]; norm_num
  · change z ∈ segment ℝ ((0, 2) : Pt) (0, 0) ↔ _
    rw [seg_box (by norm_num)]; norm_num

theorem Lne : ∀ i : Fin 6, Lc i ≠ Lc (i + 1) := by
  intro i h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  fin_cases i <;> simp [Lc] at h1 h2

theorem Lturn : ∀ i : Fin 6,
    ((Lc i).2 = (Lc (i + 1)).2 ∧ (Lc (i + 1)).1 = (Lc (i + 1 + 1)).1) ∨
    ((Lc i).1 = (Lc (i + 1)).1 ∧ (Lc (i + 1)).2 = (Lc (i + 1 + 1)).2) := by
  intro i; fin_cases i
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem Lsimple : ∀ i j : Fin 6, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
    Disjoint (segment ℝ (Lc i) (Lc (i + 1))) (segment ℝ (Lc j) (Lc (j + 1))) := by
  intro i j h1 h2 h3
  rw [Set.disjoint_left]
  intro z hi hj
  rw [Ledge] at hi hj
  revert h1 h2 h3 hi hj
  fin_cases i <;> fin_cases j <;> intro h1 h2 h3 <;>
    first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | (norm_num; intros; linarith)

def Lpoly : Rooms.Polygon where
  N := 6
  corner := Lc
  ne_next := Lne
  turn := Lturn
  simple := Lsimple

def Lset : Set Pt := (Icc 0 2 ×ˢ Icc 0 1) ∪ (Icc 0 1 ×ˢ Icc 0 2)

theorem mem_L (z : Pt) : z ∈ Lset ↔ 0 ≤ z.1 ∧ z.1 ≤ 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2 ∧ (z.1 ≤ 1 ∨ z.2 ≤ 1) := by
  simp only [Lset, mem_union, mem_prod, mem_Icc]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · exact ⟨h1, h2, h3, by linarith, .inr h4⟩
    · exact ⟨h1, by linarith, h3, h4, .inl h2⟩
  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
    · exact .inr ⟨⟨h1, h5⟩, h3, h4⟩
    · exact .inl ⟨⟨h1, h2⟩, h3, h5⟩

/-- **an L-shaped hexagon is a region: h = 0, n = 6** -/
theorem L_isRegion : IsRegion (h := 0) (fun _ => Lpoly) Lset := by
  have hc : IsCompact Lset := (isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)
  refine ⟨fun i j hij => absurd (Fin.ext (by omega)) hij, hc, ?_, ?_⟩
  · refine (hc.isClosed.closure_subset_iff.2 interior_subset).antisymm (union_subset ?_ ?_)
    · exact box_mem (by norm_num) (by norm_num) ((prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans subset_union_left)
    · exact box_mem (by norm_num) (by norm_num) ((prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans subset_union_right)
  · have hint : interior Lset = {z | 0 < z.1 ∧ z.1 < 2 ∧ 0 < z.2 ∧ z.2 < 2 ∧ (z.1 < 1 ∨ z.2 < 1)} := by
      refine Set.Subset.antisymm ?_ (interior_maximal ?_ ?_)
      · intro z hz
        obtain ⟨e, he, h1, h2, h3, h4⟩ := diag hz
        rw [mem_L] at h1 h2
        refine ⟨by linarith [h2.1], by linarith [h1.2.1], by linarith [h2.2.2.1], by linarith [h1.2.2.2.1], ?_⟩
        rcases h1.2.2.2.2 with h5 | h5
        · exact .inl (by simp only at h5; linarith)
        · exact .inr (by simp only at h5; linarith)
      · rintro z ⟨h1, h2, h3, h4, h5⟩
        exact (mem_L z).2 ⟨h1.le, h2.le, h3.le, h4.le, h5.imp le_of_lt le_of_lt⟩
      · have f := continuous_fst (X := ℝ) (Y := ℝ)
        have s := continuous_snd (X := ℝ) (Y := ℝ)
        have k (a : ℝ) : Continuous (fun _ : ℝ × ℝ => a) := continuous_const
        exact (isOpen_lt (k 0) f).inter ((isOpen_lt f (k 2)).inter
          ((isOpen_lt (k 0) s).inter ((isOpen_lt s (k 2)).inter
            ((isOpen_lt f (k 1)).union (isOpen_lt s (k 1))))))
    rw [hc.isClosed.frontier_eq, hint, iUnion_const]
    ext z
    have hcar : z ∈ Lpoly.carrier ↔ ∃ i : Fin 6, z ∈ segment ℝ (Lc i) (Lc (i + 1)) := mem_iUnion
    rw [hcar]
    simp only [Ledge, mem_sdiff, mem_L, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
      by_cases a1 : z.1 = 0
      · exact ⟨5, by norm_num; exact ⟨h1, a1.le, h3, h4⟩⟩
      by_cases a2 : z.2 = 0
      · exact ⟨0, by norm_num; exact ⟨h1, h2, h3, a2.le⟩⟩
      have b1 := lt_of_le_of_ne h1 (Ne.symm a1)
      have b2 := lt_of_le_of_ne h3 (Ne.symm a2)
      by_cases a3 : z.1 = 2
      · have : z.2 ≤ 1 := h5.resolve_left (by linarith)
        exact ⟨1, by norm_num; exact ⟨a3.ge, h2, h3, this⟩⟩
      by_cases a4 : z.2 = 2
      · have : z.1 ≤ 1 := h5.resolve_right (by linarith)
        exact ⟨4, by norm_num; exact ⟨h1, this, a4.ge, h4⟩⟩
      have b3 := lt_of_le_of_ne h2 a3
      have b4 := lt_of_le_of_ne h4 a4
      have h7 : ¬ (z.1 < 1 ∨ z.2 < 1) := fun h => h6 ⟨b1, b3, b2, b4, h⟩
      push Not at h7
      rcases h5 with h5 | h5
      · exact ⟨3, by norm_num; exact ⟨h7.1, h5, h7.2, h4⟩⟩
      · exact ⟨2, by norm_num; exact ⟨h7.1, h2, h7.2, h5⟩⟩
    · rintro ⟨i, hi⟩
      revert hi
      fin_cases i <;> norm_num <;> intro h1 h2 h3 h4 <;>
        refine ⟨⟨by linarith, by linarith, by linarith, by linarith, ?_⟩, ?_⟩ <;>
        first
        | (left; linarith)
        | (right; linarith)
        | (intros; first | linarith | (constructor <;> linarith))

/-- so one corner sees all of the L (the theorem, `(6 + 0) / 4 = 1`) -/
theorem L_one_guard : ∃ G : Finset Pt, G.card ≤ 1 ∧ ∀ x ∈ Lset, ∃ g ∈ G, segment ℝ g x ⊆ Lset := by
  obtain ⟨G, _, h2, h3⟩ := orthogonal_art_gallery_with_holes 0 _ _ L_isRegion
  exact ⟨G, h2, h3⟩

/-! ## 2. A rectangle with a rectangular hole, not in the middle -/

def rc (a b c d : ℝ) : Fin 4 → Pt := ![(a, c), (b, c), (b, d), (a, d)]

theorem Redge {a b c d : ℝ} (h1 : a < b) (h2 : c < d) (i : Fin 4) (z : Pt) :
    z ∈ segment ℝ (rc a b c d i) (rc a b c d (i + 1)) ↔
    (![a, b, a, a] i : ℝ) ≤ z.1 ∧ z.1 ≤ (![b, b, b, a] i : ℝ) ∧
    (![c, c, d, c] i : ℝ) ≤ z.2 ∧ z.2 ≤ (![c, d, d, d] i : ℝ) := by
  fin_cases i
  · change z ∈ segment ℝ ((a, c) : Pt) (b, c) ↔ _
    rw [seg_box (.inr rfl)]; simp [h1.le]
  · change z ∈ segment ℝ ((b, c) : Pt) (b, d) ↔ _
    rw [seg_box (.inl rfl)]; simp [h2.le]
  · change z ∈ segment ℝ ((b, d) : Pt) (a, d) ↔ _
    rw [seg_box (.inr rfl)]; simp [h1.le]
  · change z ∈ segment ℝ ((a, d) : Pt) (a, c) ↔ _
    rw [seg_box (.inl rfl)]; simp [h2.le]

def rect (a b c d : ℝ) (h1 : a < b) (h2 : c < d) : Rooms.Polygon where
  N := 4
  corner := rc a b c d
  ne_next := by
    have : ∀ i : Fin 4, rc a b c d i ≠ rc a b c d (i + 1) := by
      intro i h
      have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      fin_cases i <;> simp [rc] at e1 e2 <;> linarith
    exact this
  turn := by
    have : ∀ i : Fin 4,
        ((rc a b c d i).2 = (rc a b c d (i + 1)).2 ∧ (rc a b c d (i + 1)).1 = (rc a b c d (i + 1 + 1)).1) ∨
        ((rc a b c d i).1 = (rc a b c d (i + 1)).1 ∧ (rc a b c d (i + 1)).2 = (rc a b c d (i + 1 + 1)).2) := by
      intro i; fin_cases i
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
    exact this
  simple := by
    have : ∀ i j : Fin 4, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
        Disjoint (segment ℝ (rc a b c d i) (rc a b c d (i + 1))) (segment ℝ (rc a b c d j) (rc a b c d (j + 1))) := by
      intro i j e1 e2 e3
      rw [Set.disjoint_left]
      intro z hi hj
      rw [Redge h1 h2] at hi hj
      revert e1 e2 e3 hi hj
      fin_cases i <;> fin_cases j <;> intro e1 e2 e3 <;>
        first
        | exact absurd rfl e1
        | exact absurd rfl e2
        | exact absurd rfl e3
        | (simp; intros; linarith)
    exact this

theorem rect_carrier {a b c d : ℝ} (h1 : a < b) (h2 : c < d) (z : Pt) : z ∈ (rect a b c d h1 h2).carrier ↔
    (a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d) ∧ (z.1 = a ∨ z.1 = b ∨ z.2 = c ∨ z.2 = d) := by
  have hcar : z ∈ (rect a b c d h1 h2).carrier ↔
    ∃ i : Fin 4, z ∈ segment ℝ (rc a b c d i) (rc a b c d (i + 1)) := mem_iUnion
  rw [hcar]
  simp only [Redge h1 h2]
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    fin_cases i <;> simp <;> intro a1 a2 a3 a4
    · exact ⟨⟨a1, a2, a3, by linarith⟩, .inr (.inr (.inl (le_antisymm a4 a3)))⟩
    · exact ⟨⟨by linarith, a2, a3, a4⟩, .inr (.inl (le_antisymm a2 a1))⟩
    · exact ⟨⟨a1, a2, by linarith, a4⟩, .inr (.inr (.inr (le_antisymm a4 a3)))⟩
    · exact ⟨⟨a1, by linarith, a3, a4⟩, .inl (le_antisymm a2 a1)⟩
  · rintro ⟨⟨a1, a2, a3, a4⟩, h | h | h | h⟩
    · exact ⟨3, by simp; exact ⟨a1, h.le, a3, a4⟩⟩
    · exact ⟨1, by simp; exact ⟨h.ge, a2, a3, a4⟩⟩
    · exact ⟨0, by simp; exact ⟨a1, a2, a3, h.le⟩⟩
    · exact ⟨2, by simp; exact ⟨a1, a2, h.ge, a4⟩⟩

/-- the outer rectangle 5 x 4 and the hole 1..2 x 1..3 -/
def RC : Fin (1 + 1) → Rooms.Polygon :=
  ![rect 0 5 0 4 (by norm_num) (by norm_num), rect 1 2 1 3 (by norm_num) (by norm_num)]

def RP : Set Pt := {z | (0 ≤ z.1 ∧ z.1 ≤ 5 ∧ 0 ≤ z.2 ∧ z.2 ≤ 4) ∧ ¬ (1 < z.1 ∧ z.1 < 2 ∧ 1 < z.2 ∧ z.2 < 3)}

theorem mem_RC (z : Pt) : z ∈ (⋃ i, (RC i).carrier) ↔
    ((0 ≤ z.1 ∧ z.1 ≤ 5 ∧ 0 ≤ z.2 ∧ z.2 ≤ 4) ∧ (z.1 = 0 ∨ z.1 = 5 ∨ z.2 = 0 ∨ z.2 = 4)) ∨
    ((1 ≤ z.1 ∧ z.1 ≤ 2 ∧ 1 ≤ z.2 ∧ z.2 ≤ 3) ∧ (z.1 = 1 ∨ z.1 = 2 ∨ z.2 = 1 ∨ z.2 = 3)) := by
  rw [mem_iUnion, Fin.exists_fin_two]
  exact or_congr (rect_carrier (a := 0) (b := 5) (c := 0) (d := 4) (by norm_num) (by norm_num) z)
    (rect_carrier (a := 1) (b := 2) (c := 1) (d := 3) (by norm_num) (by norm_num) z)

/-- **a rectangle with a rectangular hole is a region: h = 1, n = 8** -/
theorem ring_isRegion : IsRegion RC RP := by
  have f := continuous_fst (X := ℝ) (Y := ℝ)
  have s := continuous_snd (X := ℝ) (Y := ℝ)
  have k (a : ℝ) : Continuous (fun _ : ℝ × ℝ => a) := continuous_const
  have hcl : IsClosed RP :=
    ((isClosed_le (k 0) f).inter ((isClosed_le f (k 5)).inter ((isClosed_le (k 0) s).inter (isClosed_le s (k 4))))).inter
      ((isOpen_lt (k 1) f).inter ((isOpen_lt f (k 2)).inter ((isOpen_lt (k 1) s).inter (isOpen_lt s (k 3))))).isClosed_compl
  have hc : IsCompact RP := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 5 ×ˢ Icc (0:ℝ) 4)).of_isClosed_subset hcl
    fun z h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2⟩
  have hint : interior RP = {z | (0 < z.1 ∧ z.1 < 5 ∧ 0 < z.2 ∧ z.2 < 4) ∧
      ¬ (1 ≤ z.1 ∧ z.1 ≤ 2 ∧ 1 ≤ z.2 ∧ z.2 ≤ 3)} := by
    refine Set.Subset.antisymm ?_ (interior_maximal ?_ ?_)
    · intro z hz
      obtain ⟨e, he, h1, h2, h3, h4⟩ := diag hz
      obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := h1
      obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := h2
      have c5 := h3.2
      have d5 := h4.2
      simp only at a1 a2 a3 a4 b1 b2 b3 b4 a5 b5 c5 d5
      refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
      rintro ⟨g1, g2, g3, g4⟩
      -- a point of the closed hole moves into the open hole along one of the four directions
      obtain ⟨r, r0, r1, r2, r3, r4, hr⟩ : ∃ r > 0, ((z.1 + r, z.2 + r) ∈ RP) ∧ ((z.1 - r, z.2 - r) ∈ RP) ∧
          ((z.1 + r, z.2 - r) ∈ RP) ∧ ((z.1 - r, z.2 + r) ∈ RP) ∧ r < 1 / 4 := by
        obtain ⟨R, R1, R2⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
        have m0 : 0 < min (R / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
        have m1 : |min (R / 2) (1 / 8)| < R := by
          rw [abs_of_pos m0]; exact (min_le_left _ _).trans_lt (by linarith)
        refine ⟨min (R / 2) (1 / 8), m0, ?_, ?_, ?_, ?_, (min_le_right _ _).trans_lt (by norm_num)⟩ <;>
          refine R2 ?_ <;>
          simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_sub_cancel_left, abs_neg,
            max_self] <;> exact m1
      rcases le_or_gt z.1 (3 / 2) with x1 | x1 <;> rcases le_or_gt z.2 2 with y1 | y1
      · exact r1.2 ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
      · exact r3.2 ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
      · exact r4.2 ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
      · exact r2.2 ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
    · rintro z ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨⟨h1.le, h2.le, h3.le, h4.le⟩, fun h => h5 ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩⟩
    · exact ((isOpen_lt (k 0) f).inter ((isOpen_lt f (k 5)).inter ((isOpen_lt (k 0) s).inter (isOpen_lt s (k 4))))).inter
        ((isClosed_le (k 1) f).inter ((isClosed_le f (k 2)).inter ((isClosed_le (k 1) s).inter (isClosed_le s (k 3))))).isOpen_compl
  refine ⟨?_, hc, ?_, ?_⟩
  · have hd : Disjoint (RC 0).carrier (RC 1).carrier := by
      rw [Set.disjoint_left]
      intro z h1 h2
      have h1 := (rect_carrier (a := 0) (b := 5) (c := 0) (d := 4) (by norm_num) (by norm_num) z).1 h1
      have h2 := (rect_carrier (a := 1) (b := 2) (c := 1) (d := 3) (by norm_num) (by norm_num) z).1 h2
      obtain ⟨_, h1⟩ := h1
      obtain ⟨⟨a1, a2, a3, a4⟩, _⟩ := h2
      rcases h1 with h | h | h | h <;> linarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  · refine (hcl.closure_subset_iff.2 interior_subset).antisymm ?_
    have k1 : Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 4 ⊆ closure (interior RP) := box_mem (by norm_num) (by norm_num) (by
      rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1.le, by linarith, h3.le, h4.le⟩, fun h => by linarith [h.1]⟩)
    have k2 : Icc (2:ℝ) 5 ×ˢ Icc (0:ℝ) 4 ⊆ closure (interior RP) := box_mem (by norm_num) (by norm_num) (by
      rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, h2.le, h3.le, h4.le⟩, fun h => by linarith [h.2.1]⟩)
    have k3 : Icc (0:ℝ) 5 ×ˢ Icc (0:ℝ) 1 ⊆ closure (interior RP) := box_mem (by norm_num) (by norm_num) (by
      rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1.le, h2.le, h3.le, by linarith⟩, fun h => by linarith [h.2.2.1]⟩)
    have k4 : Icc (0:ℝ) 5 ×ˢ Icc (3:ℝ) 4 ⊆ closure (interior RP) := box_mem (by norm_num) (by norm_num) (by
      rintro z ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1.le, h2.le, by linarith, h4.le⟩, fun h => by linarith [h.2.2.2]⟩)
    rintro z ⟨⟨h1, h2, h3, h4⟩, h5⟩
    by_cases a1 : z.1 ≤ 1
    · exact k1 ⟨⟨h1, a1⟩, h3, h4⟩
    by_cases a2 : 2 ≤ z.1
    · exact k2 ⟨⟨a2, h2⟩, h3, h4⟩
    by_cases a3 : z.2 ≤ 1
    · exact k3 ⟨⟨h1, h2⟩, h3, a3⟩
    by_cases a4 : 3 ≤ z.2
    · exact k4 ⟨⟨h1, h2⟩, a4, h4⟩
    exact absurd ⟨not_le.1 a1, not_le.1 a2, not_le.1 a3, not_le.1 a4⟩ h5
  · rw [hcl.frontier_eq, hint]
    ext z
    rw [mem_RC]
    simp only [RP, mem_sdiff, mem_ofPred_eq]
    obtain ⟨x, y⟩ := z
    simp only
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases a : x = 0 ∨ x = 5 ∨ y = 0 ∨ y = 4
      · exact .inl ⟨h1, a⟩
      · right
        push Not at a
        have h4 : 1 ≤ x ∧ x ≤ 2 ∧ 1 ≤ y ∧ y ≤ 3 := by
          by_contra h4
          exact h3 ⟨⟨lt_of_le_of_ne h1.1 (Ne.symm a.1), lt_of_le_of_ne h1.2.1 a.2.1,
            lt_of_le_of_ne h1.2.2.1 (Ne.symm a.2.2.1), lt_of_le_of_ne h1.2.2.2 a.2.2.2⟩, h4⟩
        refine ⟨h4, ?_⟩
        by_contra b
        push Not at b
        exact h2 ⟨lt_of_le_of_ne h4.1 (Ne.symm b.1), lt_of_le_of_ne h4.2.1 b.2.1,
          lt_of_le_of_ne h4.2.2.1 (Ne.symm b.2.2.1), lt_of_le_of_ne h4.2.2.2 b.2.2.2⟩
    · rintro (⟨⟨h1, h2, h3, h4⟩, h5⟩ | ⟨⟨h1, h2, h3, h4⟩, h5⟩)
      · refine ⟨⟨⟨h1, h2, h3, h4⟩, ?_⟩, ?_⟩
        · rintro ⟨a1, a2, a3, a4⟩; rcases h5 with h | h | h | h <;> linarith
        · rintro ⟨⟨a1, a2, a3, a4⟩, _⟩; rcases h5 with h | h | h | h <;> linarith
      · refine ⟨⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩, ?_⟩
        · rintro ⟨a1, a2, a3, a4⟩; rcases h5 with h | h | h | h <;> linarith
        · rintro ⟨_, a⟩; exact a ⟨h1, h2, h3, h4⟩

/-! ## 3. The edges alone, without the inside, are never a region -/

theorem edges_alone {h : ℕ} (C : Fin (h + 1) → Rooms.Polygon) : ¬ IsRegion C (⋃ i, (C i).carrier) := by
  intro H
  have h1 : interior (⋃ i, (C i).carrier) = ∅ := by
    have h2 := disjoint_interior_frontier (s := ⋃ i, (C i).carrier)
    rw [H.boundary] at h2
    exact disjoint_self.1 (h2.mono_right interior_subset)
  have h2 := H.regular
  rw [h1, closure_empty] at h2
  have h3 : (C 0).corner 0 ∈ ⋃ i, (C i).carrier :=
    mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨0, left_mem_segment _ _ _⟩⟩
  rw [← h2] at h3; exact h3

/-! ## 4. In the rectangle with a hole no single corner sees everything -/

theorem blocked {g x : Pt} (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (h : 1 < (1 - t) * g.1 + t * x.1 ∧ (1 - t) * g.1 + t * x.1 < 2 ∧
      1 < (1 - t) * g.2 + t * x.2 ∧ (1 - t) * g.2 + t * x.2 < 3) : ¬ segment ℝ g x ⊆ RP := by
  intro hs
  have := hs (by rw [segment_eq_image]; exact ⟨t, ⟨h0, h1⟩, rfl⟩ : (1 - t) • g + t • x ∈ segment ℝ g x)
  exact this.2 (by simpa using h)

/-- **no corner of the rectangle with a hole sees all of it** -/
theorem no_single_corner : ¬ ∃ g, (∃ i j, g = (RC i).corner j) ∧ ∀ x ∈ RP, segment ℝ g x ⊆ RP := by
  rintro ⟨g, ⟨i, j, rfl⟩, H⟩
  have mem : ∀ x y : ℝ, ((0 ≤ x ∧ x ≤ 5 ∧ 0 ≤ y ∧ y ≤ 4) ∧ ¬ (1 < x ∧ x < 2 ∧ 1 < y ∧ y < 3)) → ((x, y) : Pt) ∈ RP :=
    fun _ _ h => h
  have o : ∀ j : Fin 4, ¬ ∀ x ∈ RP, segment ℝ (rc 0 5 0 4 j) x ⊆ RP := by
    intro j H
    fin_cases j
    · exact blocked (g := (0, 0)) (x := (5, 4)) (3 / 10) (by norm_num) (by norm_num) (by norm_num) (H _ (mem 5 4 (by norm_num)))
    · exact blocked (g := (5, 0)) (x := (0, 4)) (7 / 10) (by norm_num) (by norm_num) (by norm_num) (H _ (mem 0 4 (by norm_num)))
    · exact blocked (g := (5, 4)) (x := (0, 0)) (7 / 10) (by norm_num) (by norm_num) (by norm_num) (H _ (mem 0 0 (by norm_num)))
    · exact blocked (g := (0, 4)) (x := (5, 0)) (3 / 10) (by norm_num) (by norm_num) (by norm_num) (H _ (mem 5 0 (by norm_num)))
  have q : ∀ j : Fin 4, ¬ ∀ x ∈ RP, segment ℝ (rc 1 2 1 3 j) x ⊆ RP := by
    intro j H
    fin_cases j
    · exact blocked (g := (1, 1)) (x := (2, 3)) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (H _ (mem 2 3 (by norm_num)))
    · exact blocked (g := (2, 1)) (x := (1, 3)) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (H _ (mem 1 3 (by norm_num)))
    · exact blocked (g := (2, 3)) (x := (1, 1)) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (H _ (mem 1 1 (by norm_num)))
    · exact blocked (g := (1, 3)) (x := (2, 1)) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (H _ (mem 2 1 (by norm_num)))
  revert j
  refine Fin.cases ?_ (fun k => ?_) i
  · intro j H; exact o j H
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    intro j H; exact q j H

/-- the theorem gives two guards here (`(8 + 1) / 4 = 2`), and by `no_single_corner` one is not enough -/
theorem ring_two_guards : ∃ G : Finset Pt, (∀ g ∈ G, ∃ i j, g = (RC i).corner j) ∧ G.card = 2 ∧
    ∀ x ∈ RP, ∃ g ∈ G, segment ℝ g x ⊆ RP := by
  obtain ⟨G, h1, h2, h3⟩ := orthogonal_art_gallery_with_holes 1 _ _ ring_isRegion
  have h4 : G.card ≤ 2 := h2
  refine ⟨G, h1, ?_, h3⟩
  by_contra h5
  have h6 : G.card ≤ 1 := by omega
  have h0 : ((0, 0) : Pt) ∈ RP := by norm_num [RP]
  obtain ⟨g, hg, _⟩ := h3 _ h0
  refine no_single_corner ⟨g, h1 g hg, fun x hx => ?_⟩
  obtain ⟨g', hg', h7⟩ := h3 x hx
  rwa [Finset.card_le_one.1 h6 g' hg' g hg] at h7

#print axioms L_isRegion
#print axioms ring_isRegion
#print axioms edges_alone
#print axioms no_single_corner
#print axioms ring_two_guards
#print axioms Own.rooms_even

end Tests
