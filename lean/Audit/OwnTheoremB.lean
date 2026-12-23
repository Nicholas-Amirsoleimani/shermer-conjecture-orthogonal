module

public import Audit.OwnPolygon

/-! # The theorem in my own words, version B: an outer polygon with holes, inside and outside spelled out

`Inside v p`: `p` is not on the polygon `v` and the ray from `p` to the right crosses an odd number of the vertical
edges of `v` (the lower end of an edge counts, the upper end does not).
The gallery: the outer polygon with its inside, without the insides of the holes.  Each hole lies inside the outer
polygon; the holes do not meet and none lies inside another.
Nothing is assumed about boundary, closure or interior: that the package's `IsRegion` holds is PROVED here, for every
such gallery (`region_isRegion`), so its hypotheses leave out no polygon with holes. -/

@[expose] public section

namespace OwnB
open Set Filter Topology Own

/-- how many vertical edges the ray from `p` to the right crosses -/
noncomputable def crossings {n : ℕ} (v : Fin n → Plane) (p : Plane) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (v i).1 = (v (finRotate n i)).1 ∧ p.1 < (v i).1 ∧
    min (v i).2 (v (finRotate n i)).2 ≤ p.2 ∧ p.2 < max (v i).2 (v (finRotate n i)).2).card

def Inside {n : ℕ} (v : Fin n → Plane) (p : Plane) : Prop := p ∉ curve v ∧ Odd (crossings v p)

/-- an outer polygon and `h` holes -/
structure Gallery (n₀ h : ℕ) (n : Fin h → ℕ) where
  outer : Fin n₀ → Plane
  hole : ∀ k, Fin (n k) → Plane
  outer_polygon : OrthogonalPolygon outer
  hole_polygon : ∀ k, OrthogonalPolygon (hole k)
  hole_inside : ∀ k, ∀ p ∈ curve (hole k), Inside outer p
  holes_apart : ∀ k l, k ≠ l → ∀ p ∈ curve (hole k), p ∉ curve (hole l) ∧ ¬ Inside (hole l) p

/-- the floor of the gallery -/
def Gallery.region {n₀ h : ℕ} {n : Fin h → ℕ} (A : Gallery n₀ h n) : Set Plane :=
  {p | (p ∈ curve A.outer ∨ Inside A.outer p) ∧ ∀ k, ¬ Inside (A.hole k) p}

def Statement : Prop :=
  ∀ (n₀ h : ℕ) (n : Fin h → ℕ) (A : Gallery n₀ h n),
    ∃ G : Finset Plane,
      (∀ g ∈ G, (∃ i, g = A.outer i) ∨ ∃ k i, g = A.hole k i) ∧
      G.card ≤ (n₀ + ∑ k, n k + h) / 4 ∧
      ∀ x ∈ A.region, ∃ g ∈ G, segment ℝ g x ⊆ A.region

/-! ## Parity -/
section
variable {n : ℕ} (v : Fin n → Plane)

noncomputable def c (i : Fin n) (p : Plane) : ZMod 2 :=
  if (v i).1 = (v (finRotate n i)).1 ∧ p.1 < (v i).1 ∧
    min (v i).2 (v (finRotate n i)).2 ≤ p.2 ∧ p.2 < max (v i).2 (v (finRotate n i)).2 then 1 else 0

noncomputable def par (p : Plane) : ZMod 2 := ∑ i, c v i p

noncomputable def ch (p : Plane) (j : Fin n) : ZMod 2 := if (v j).2 = p.2 ∧ p.1 < (v j).1 then 1 else 0

noncomputable def up (p : Plane) (i : Fin n) : ZMod 2 :=
  if (v i).1 = (v (finRotate n i)).1 then ch v p i + ch v p (finRotate n i) else 0

theorem par_eq (p : Plane) : par v p = (crossings v p : ZMod 2) := by
  simp only [par, c, crossings, Finset.sum_boole]

theorem odd_iff (p : Plane) : Odd (crossings v p) ↔ par v p = 1 := by
  rw [par_eq, ZMod.natCast_eq_one_iff_odd]

theorem two (a : ZMod 2) : a + a = 0 := by revert a; decide
theorem z01 (a : ZMod 2) : a ≠ 1 ↔ a = 0 := by revert a; decide

variable {v}

theorem near (f : Plane → ℝ) (hf : Continuous f) (r : ℝ) (p : Plane) :
    ∀ᶠ q in 𝓝 p, (f p < r → f q < r) ∧ (r < f p → r < f q) := by
  have h1 : ∀ᶠ q in 𝓝 p, f p < r → f q < r := by
    by_cases h : f p < r
    · exact (hf.continuousAt.eventually_lt_const h).mono fun q hq _ => hq
    · exact .of_forall fun q h' => absurd h' h
  have h2 : ∀ᶠ q in 𝓝 p, r < f p → r < f q := by
    by_cases h : r < f p
    · exact (hf.continuousAt.eventually_const_lt h).mono fun q hq _ => hq
    · exact .of_forall fun q h' => absurd h' h
  exact h1.and h2

theorem mem_side_v {i : Fin n} (h : (v i).1 = (v (finRotate n i)).1) (p : Plane) :
    p ∈ side v i ↔ p.1 = (v i).1 ∧ min (v i).2 (v (finRotate n i)).2 ≤ p.2 ∧ p.2 ≤ max (v i).2 (v (finRotate n i)).2 := by
  have : side v i = segment ℝ (((v i).1, (v i).2) : Plane) ((v i).1, (v (finRotate n i)).2) := by
    unfold side; congr 1; exact Prod.ext h.symm rfl
  rw [this, seg_v, uIcc]; rfl

theorem mem_side_h {i : Fin n} (h : (v i).2 = (v (finRotate n i)).2) (p : Plane) :
    p ∈ side v i ↔ p.2 = (v i).2 ∧ min (v i).1 (v (finRotate n i)).1 ≤ p.1 ∧ p.1 ≤ max (v i).1 (v (finRotate n i)).1 := by
  have : side v i = segment ℝ (((v i).1, (v i).2) : Plane) ((v (finRotate n i)).1, (v i).2) := by
    unfold side; congr 1; exact Prod.ext rfl h.symm
  rw [this, seg_h, uIcc]; rfl

/-- how one edge's count changes near `p` -/
theorem step (h : OrthogonalPolygon v) (i : Fin n) (p : Plane) (hp : p ∉ side v i) :
    ∀ᶠ q in 𝓝 p, (p.2 ≤ q.2 → c v i q = c v i p) ∧ (q.2 < p.2 → c v i q = c v i p + up v p i) := by
  by_cases hv : (v i).1 = (v (finRotate n i)).1
  · rw [mem_side_v hv] at hp
    have hne : (v i).2 ≠ (v (finRotate n i)).2 := by
      intro h1
      have h2 := h.different (Prod.ext hv h1)
      have h3 := h.three
      have := h2 ▸ (rfl : i = i)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [finRotate_apply] at h2
      have := congrArg Fin.val h2
      rw [Fin.val_add_one] at this
      split_ifs at this with h4
      · rw [h4] at this; simp at this; omega
      · omega
    filter_upwards [near Prod.fst continuous_fst (v i).1 p, near Prod.snd continuous_snd (v i).2 p,
      near Prod.snd continuous_snd (v (finRotate n i)).2 p] with q h1 h2 h3
    simp only [c, up, ch, hv, true_and, ite_true]
    rw [hv] at hp h1
    generalize (v (finRotate n i)).1 = X at *
    generalize (v (finRotate n i)).2 = b at *
    generalize (v i).2 = a at *
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only at *
    rcases lt_trichotomy p1 X with hx | hx | hx
    · have := h1.1 hx
      rcases lt_or_gt_of_ne hne with hab | hab
      · rw [min_eq_left hab.le, max_eq_right hab.le]
        rcases lt_trichotomy p2 a with ha | ha | ha <;> rcases lt_trichotomy p2 b with hb | hb | hb <;>
          constructor <;> intro hq <;> grind
      · rw [min_eq_right hab.le, max_eq_left hab.le]
        rcases lt_trichotomy p2 a with ha | ha | ha <;> rcases lt_trichotomy p2 b with hb | hb | hb <;>
          constructor <;> intro hq <;> grind
    · rcases lt_or_gt_of_ne hne with hab | hab
      · rw [min_eq_left hab.le, max_eq_right hab.le] at *
        constructor <;> intro hq <;> grind
      · rw [min_eq_right hab.le, max_eq_left hab.le] at *
        constructor <;> intro hq <;> grind
    · have := h1.2 hx
      constructor <;> intro hq <;> grind
  · refine .of_forall fun q => ?_
    simp only [c, up, hv, false_and, ite_false, add_zero, implies_true, and_self]

/-- the changes of the vertical edges and of the horizontal edges cancel -/
theorem sum_up (p : Plane) : ∑ i, up v p i =
    ∑ i, if (v i).1 = (v (finRotate n i)).1 then 0 else ch v p i + ch v p (finRotate n i) := by
  have h1 : ∑ i, (ch v p i + ch v p (finRotate n i)) = 0 := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate n) (ch v p)]; exact two _
  have h2 : ∑ i, up v p i + ∑ i, (if (v i).1 = (v (finRotate n i)).1 then 0 else
      ch v p i + ch v p (finRotate n i)) = 0 := by
    refine Finset.sum_add_distrib.symm.trans ((Finset.sum_congr rfl fun i _ => ?_).trans h1)
    unfold up; split_ifs
    · rw [add_zero]
    · rw [zero_add]
  have : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact this _ _ h2

theorem hor_off (h : OrthogonalPolygon v) {i : Fin n} (hv : ¬ (v i).1 = (v (finRotate n i)).1) {p : Plane}
    (hp : p ∉ side v i) : ch v p i + ch v p (finRotate n i) = 0 := by
  have hh := (h.horizontal_or_vertical i).resolve_right hv
  rw [mem_side_h hh] at hp
  unfold ch
  rw [← hh]
  by_cases h1 : (v i).2 = p.2
  · have h2 : p.1 < (v i).1 ↔ p.1 < (v (finRotate n i)).1 := by
      constructor
      · intro h3; by_contra h4
        exact hp ⟨h1.symm, (min_le_right _ _).trans (not_lt.1 h4), h3.le.trans (le_max_left _ _)⟩
      · intro h3; by_contra h4
        exact hp ⟨h1.symm, (min_le_left _ _).trans (not_lt.1 h4), h3.le.trans (le_max_right _ _)⟩
    simp only [h2]; exact two _
  · simp [h1]

/-- **the parity does not change off the polygon** -/
theorem par_const (h : OrthogonalPolygon v) {p : Plane} (hp : p ∉ curve v) : ∀ᶠ q in 𝓝 p, par v q = par v p := by
  have hp' : ∀ i, p ∉ side v i := fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)
  filter_upwards [eventually_all.2 fun i => step h i p (hp' i)] with q hq
  rcases le_or_gt p.2 q.2 with h1 | h1
  · exact Finset.sum_congr rfl fun i _ => (hq i).1 h1
  · have : par v q = par v p + ∑ i, up v p i := by
      unfold par; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hq i).2 h1
    rw [this, sum_up, Finset.sum_eq_zero, add_zero]
    intro i _
    split_ifs with h2
    · rfl
    · exact hor_off h h2 (hp' i)

theorem side_closed (i : Fin n) : IsClosed (side v i) := by
  unfold side; rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem curve_closed : IsClosed (curve v) := isClosed_iUnion_of_finite side_closed

theorem isOpen_par (h : OrthogonalPolygon v) (a : ZMod 2) : IsOpen {p | p ∉ curve v ∧ par v p = a} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨h1, h2⟩
  filter_upwards [curve_closed.isOpen_compl.mem_nhds h1, par_const h h1] with q h3 h4
  exact ⟨h3, h4.trans h2⟩

theorem next_ne (h : OrthogonalPolygon v) (i : Fin n) : v i ≠ v (finRotate n i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.three; omega⟩
  rw [finRotate_apply]; exact h.cl.ne i

/-- a point inside an edge is on no other edge -/
theorem only_side (h : OrthogonalPolygon v) {i j : Fin n} {p : Plane} (hp : p ∈ side v i) (h1 : p ≠ v i)
    (h2 : p ≠ v (finRotate n i)) (hj : p ∈ side v j) : j = i := by
  by_contra h3
  by_cases h4 : finRotate n i = j
  · subst h4
    exact h2 (mem_singleton_iff.1 (h.consecutive i ▸ ⟨hp, hj⟩))
  · by_cases h5 : finRotate n j = i
    · subst h5
      exact h1 (mem_singleton_iff.1 (h.consecutive j ▸ ⟨hj, hp⟩))
    · have := h.others i j (fun h => h3 h.symm) h4 h5
      exact (this ▸ ⟨hp, hj⟩ : p ∈ (∅ : Set Plane))

/-- on the two sides of an edge the parities differ -/
theorem two_sides (h : OrthogonalPolygon v) {i : Fin n} {p : Plane} (hp : p ∈ side v i) (h1 : p ≠ v i)
    (h2 : p ≠ v (finRotate n i)) {U : Set Plane} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, ∃ q' ∈ U, q ∉ curve v ∧ q' ∉ curve v ∧ par v q = par v q' + 1 := by
  have hj : ∀ j, j ≠ i → p ∉ side v j := fun j h3 h4 => h3 (only_side h hp h1 h2 h4)
  have E : ∀ᶠ q in 𝓝 p, q ∈ U ∧ ∀ j, j ≠ i → q ∉ side v j ∧ (p.2 ≤ q.2 → c v j q = c v j p) ∧
      (q.2 < p.2 → c v j q = c v j p + up v p j) := by
    refine Filter.Eventually.and hU (eventually_all.2 fun j => ?_)
    by_cases h3 : j = i
    · exact .of_forall fun q h4 => absurd h3 h4
    · filter_upwards [(side_closed j).isOpen_compl.mem_nhds (hj j h3), step h j p (hj j h3)] with q h4 h5 _
      exact ⟨h4, h5⟩
  by_cases hv : (v i).1 = (v (finRotate n i)).1
  · -- a vertical edge: one point to the left, one to the right
    have T : ∀ s : ℝ, Tendsto (fun e : ℝ => ((p.1 + s * e, p.2) : Plane)) (𝓝[>] 0) (𝓝 p) := by
      intro s
      have : Continuous (fun e : ℝ => ((p.1 + s * e, p.2) : Plane)) := by fun_prop
      have := this.tendsto 0
      simp only [mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨e, ⟨⟨a1, a2⟩, b1, b2⟩, he⟩ :=
      (((T (-1)).eventually E).and ((T 1).eventually E)).and self_mem_nhdsWithin |>.exists
    have he : 0 < e := he
    rw [mem_side_v hv] at hp
    have hy : min (v i).2 (v (finRotate n i)).2 ≤ p.2 ∧ p.2 < max (v i).2 (v (finRotate n i)).2 := by
      refine ⟨hp.2.1, lt_of_le_of_ne hp.2.2 fun h3 => ?_⟩
      rcases max_choice (v i).2 (v (finRotate n i)).2 with h4 | h4 <;> rw [h4] at h3
      · exact h1 (Prod.ext hp.1 h3)
      · exact h2 (Prod.ext (hp.1.trans hv) h3)
    have off : ∀ q : Plane, q.1 ≠ p.1 → (∀ j, j ≠ i → q ∉ side v j) → q ∉ curve v := by
      intro q h3 h4 h5
      obtain ⟨j, h5⟩ := mem_iUnion.1 h5
      by_cases h6 : j = i
      · subst h6; exact h3 (((mem_side_v hv q).1 h5).1.trans hp.1.symm)
      · exact h4 j h6 h5
    refine ⟨_, a1, _, b1, off _ (by simp only; linarith) fun j h3 => (a2 j h3).1,
      off _ (by simp only; linarith) fun j h3 => (b2 j h3).1, ?_⟩
    unfold par
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h3 : ∀ j ∈ Finset.univ.erase i, c v j (p.1 + -1 * e, p.2) = c v j (p.1 + 1 * e, p.2) := by
      intro j hj'
      have h4 := Finset.ne_of_mem_erase hj'
      rw [(a2 j h4).2.1 le_rfl, (b2 j h4).2.1 le_rfl]
    rw [Finset.sum_congr rfl h3]
    have h4 : c v i (p.1 + -1 * e, p.2) = 1 := ite_eq_left ⟨hv, by simp only; linarith [hp.1], hy.1, hy.2⟩
    have h5 : c v i (p.1 + 1 * e, p.2) = 0 := ite_eq_right fun h => by
      have := h.2.1; simp only at this; linarith [hp.1]
    rw [h4, h5]; ring
  · -- a horizontal edge: one point below, one above
    have hh := (h.horizontal_or_vertical i).resolve_right hv
    have T : ∀ s : ℝ, Tendsto (fun e : ℝ => ((p.1, p.2 + s * e) : Plane)) (𝓝[>] 0) (𝓝 p) := by
      intro s
      have : Continuous (fun e : ℝ => ((p.1, p.2 + s * e) : Plane)) := by fun_prop
      have := this.tendsto 0
      simp only [mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨e, ⟨⟨a1, a2⟩, b1, b2⟩, he⟩ :=
      (((T (-1)).eventually E).and ((T 1).eventually E)).and self_mem_nhdsWithin |>.exists
    have he : 0 < e := he
    rw [mem_side_h hh] at hp
    have off : ∀ q : Plane, q.2 ≠ p.2 → (∀ j, j ≠ i → q ∉ side v j) → q ∉ curve v := by
      intro q h3 h4 h5
      obtain ⟨j, h5⟩ := mem_iUnion.1 h5
      by_cases h6 : j = i
      · subst h6; exact h3 (((mem_side_h hh q).1 h5).1.trans hp.1.symm)
      · exact h4 j h6 h5
    refine ⟨_, a1, _, b1, off _ (by simp only; linarith) fun j h3 => (a2 j h3).1,
      off _ (by simp only; linarith) fun j h3 => (b2 j h3).1, ?_⟩
    have ci : ∀ q, c v i q = 0 := fun q => ite_eq_right fun h => hv h.1
    have k1 : par v (p.1, p.2 + 1 * e) = par v p := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h4 : j = i
      · subst h4; rw [ci, ci]
      · exact (b2 j h4).2.1 (by simp only; linarith)
    have k2 : par v (p.1, p.2 + -1 * e) = par v p + ∑ j, up v p j := by
      unfold par; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h4 : j = i
      · subst h4; rw [ci, ci, up, ite_eq_right hv, add_zero]
      · exact (a2 j h4).2.2 (by simp only; linarith)
    rw [k1, k2, sum_up]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_right hv]
      unfold ch
      rw [← hh]
      have h3 : p.1 ≠ (v i).1 := fun h3 => h1 (Prod.ext h3 hp.1)
      have h4 : p.1 ≠ (v (finRotate n i)).1 := fun h4 => h2 (Prod.ext h4 (hp.1.trans hh))
      rcases lt_or_gt_of_ne h3 with h5 | h5 <;> rcases lt_or_gt_of_ne h4 with h6 | h6
      · exact absurd hp.2.1 (not_le.2 (lt_min h5 h6))
      · rw [ite_eq_left ⟨hp.1.symm, h5⟩, ite_eq_right fun h => h6.not_gt h.2]; rfl
      · rw [ite_eq_right fun h => h5.not_gt h.2, ite_eq_left ⟨hp.1.symm, h6⟩]; rfl
      · exact absurd hp.2.2 (not_le.2 (max_lt h5 h6))
    · intro j _ h4
      split_ifs with h5
      · rfl
      · exact hor_off h h5 (hj j h4)
    · intro h4; exact absurd (Finset.mem_univ i) h4

/-- **every point of the polygon touches both parities** -/
theorem touches (h : OrthogonalPolygon v) (a : ZMod 2) : curve v ⊆ closure {p | p ∉ curve v ∧ par v p = a} := by
  refine iUnion_subset fun i => ?_
  refine (segment_subset_closure_openSegment).trans (closure_minimal ?_ isClosed_closure)
  intro p hp
  have hp' : p ∈ side v i := openSegment_subset_segment _ _ _ hp
  have h1 : p ≠ v i := by
    rintro rfl; exact next_ne h i (left_mem_openSegment_iff.1 hp)
  have h2 : p ≠ v (finRotate n i) := by
    rintro rfl; exact next_ne h i (right_mem_openSegment_iff.1 hp)
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨q, q1, q', q2, q3, q4, q5⟩ := two_sides h hp' h1 h2 hU
  by_cases h3 : par v q = a
  · exact ⟨q, q1, q3, h3⟩
  · refine ⟨q', q2, q4, ?_⟩
    have : ∀ x y z : ZMod 2, x = y + 1 → x ≠ z → y = z := by decide
    exact this _ _ _ q5 h3

/-- a point with odd parity has corners to its right, not to its right, above, and not above -/
theorem box (h : OrthogonalPolygon v) {p : Plane} (hp : par v p = 1) :
    (∃ i, p.1 < (v i).1) ∧ (∃ i, (v i).1 ≤ p.1) ∧ (∃ i, p.2 < (v i).2) ∧ ∃ i, (v i).2 ≤ p.2 := by
  have h0 : ∃ i, c v i p ≠ 0 := by
    by_contra h1; push Not at h1
    have : par v p = 0 := Finset.sum_eq_zero fun i _ => h1 i
    rw [this] at hp; exact absurd hp (by decide)
  obtain ⟨i, hi⟩ := h0
  have hi : (v i).1 = (v (finRotate n i)).1 ∧ p.1 < (v i).1 ∧
    min (v i).2 (v (finRotate n i)).2 ≤ p.2 ∧ p.2 < max (v i).2 (v (finRotate n i)).2 := by
    by_contra h1; exact hi (ite_eq_right h1)
  refine ⟨⟨i, hi.2.1⟩, ?_, ?_, ?_⟩
  · by_contra h1; push Not at h1
    let t : Fin n → ZMod 2 := fun j => if (v j).2 ≤ p.2 then 1 else 0
    have h2 : par v p = ∑ j, (t j + t (finRotate n j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c, t]
      by_cases hv : (v j).1 = (v (finRotate n j)).1
      · have h3 := h1 j
        rw [hv] at h3
        rcases le_or_gt (v j).2 p.2 with h4 | h4 <;> rcases le_or_gt (v (finRotate n j)).2 p.2 with h5 | h5
        · rw [ite_eq_right fun h => (max_le h4 h5).not_gt h.2.2.2, ite_eq_left h4, ite_eq_left h5]; rfl
        · rw [ite_eq_left ⟨hv, hv ▸ h3, (min_le_left _ _).trans h4, h5.trans_le (le_max_right _ _)⟩,
            ite_eq_left h4, ite_eq_right h5.not_ge]; rfl
        · rw [ite_eq_left ⟨hv, hv ▸ h3, (min_le_right _ _).trans h5, h4.trans_le (le_max_left _ _)⟩,
            ite_eq_right h4.not_ge, ite_eq_left h5]; rfl
        · rw [ite_eq_right fun h => (lt_min h4 h5).not_ge h.2.2.1, ite_eq_right h4.not_ge, ite_eq_right h5.not_ge]; rfl
      · have hh := (h.horizontal_or_vertical j).resolve_right hv
        simp only [hv, false_and, ite_false, hh]; exact (two _).symm
    rw [h2, Finset.sum_add_distrib, Equiv.sum_comp (finRotate n) t, two] at hp
    exact absurd hp (by decide)
  · rcases lt_max_iff.1 hi.2.2.2 with h1 | h1 <;> exact ⟨_, h1⟩
  · rcases min_le_iff.1 hi.2.2.1 with h1 | h1 <;> exact ⟨_, h1⟩

/-- going round -/
theorem round (h : OrthogonalPolygon v) {A : Fin n → Prop} (h1 : ∀ i, A i → A (finRotate n i)) {j : Fin n} (hj : A j) :
    ∀ i, A i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.three; omega⟩
  have h2 : ∀ k : ℕ, A (j + Fin.ofNat (m + 1) k) := by
    intro k
    induction k with
    | zero => simpa using hj
    | succ k ih =>
      have e : Fin.ofNat (m + 1) (k + 1) = Fin.ofNat (m + 1) k + 1 := by ext; simp [Fin.val_add, Fin.ofNat]
      have := h1 _ ih
      rw [finRotate_apply, add_assoc, ← e] at this; exact this
  intro i
  have e : Fin.ofNat (m + 1) (i - j).val = i - j := by
    ext; exact Nat.mod_eq_of_lt (i - j).isLt
  have := h2 (i - j).val
  rwa [e, add_sub_cancel] at this

end

/-! ## The gallery is a region in the package's sense -/

theorem inside_iff {n : ℕ} (v : Fin n → Plane) (p : Plane) : Inside v p ↔ p ∈ {p | p ∉ curve v ∧ par v p = 1} := by
  rw [Inside, odd_iff]; rfl

section
variable {n₀ h : ℕ} {n : Fin h → ℕ} (A : Gallery n₀ h n)

theorem not_inside {m : ℕ} {v : Fin m → Plane} {p : Plane} (h1 : p ∉ curve v) (h2 : ¬ Inside v p) :
    p ∈ {p | p ∉ curve v ∧ par v p = 0} := by
  refine ⟨h1, (z01 _).1 fun h3 => h2 ?_⟩
  rw [inside_iff]; exact ⟨h1, h3⟩

/-- the outer polygon runs outside every hole -/
theorem outer_out (k : Fin h) : curve A.outer ⊆ {p | p ∉ curve (A.hole k) ∧ par (A.hole k) p = 0} := by
  have hO := A.outer_polygon
  have hH := A.hole_polygon k
  have apart : ∀ p ∈ curve A.outer, p ∉ curve (A.hole k) := fun p h1 h2 => (A.hole_inside k p h2).1 h1
  -- one edge is on one side
  have one : ∀ i, ∀ p ∈ side A.outer i, ∀ q ∈ side A.outer i, par (A.hole k) p = 0 → par (A.hole k) q = 0 := by
    intro i p hp q hq h0
    have hc : IsPreconnected (side A.outer i) := (convex_segment _ _).isPreconnected
    have hd : Disjoint {p | p ∉ curve (A.hole k) ∧ par (A.hole k) p = 0}
        {p | p ∉ curve (A.hole k) ∧ par (A.hole k) p = 1} := by
      rw [Set.disjoint_left]; rintro z ⟨_, h1⟩ ⟨_, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
    have hs : side A.outer i ⊆ {p | p ∉ curve (A.hole k) ∧ par (A.hole k) p = 0} ∪
        {p | p ∉ curve (A.hole k) ∧ par (A.hole k) p = 1} := by
      intro z hz
      have h1 := apart z (mem_iUnion.2 ⟨i, hz⟩)
      by_cases h2 : par (A.hole k) z = 1
      · exact .inr ⟨h1, h2⟩
      · exact .inl ⟨h1, (z01 _).1 h2⟩
    rcases hc.subset_or_subset (isOpen_par hH 0) (isOpen_par hH 1) hd hs with h1 | h1
    · exact (h1 hq).2
    · have := (h1 hp).2; rw [h0] at this; exact absurd this (by decide)
  have : Nonempty (Fin n₀) := ⟨⟨0, by have := hO.three; omega⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => (A.outer i).1
  -- the corner farthest to the right
  have h0 : par (A.hole k) (A.outer j) = 0 := by
    refine (z01 _).1 fun h1 => ?_
    obtain ⟨⟨i, hi⟩, _⟩ := box hH h1
    have h2 : A.hole k i ∈ curve (A.hole k) := mem_iUnion.2 ⟨i, left_mem_segment _ _ _⟩
    obtain ⟨⟨l, hl⟩, _⟩ := box hO ((odd_iff _ _).1 (A.hole_inside k _ h2).2)
    exact absurd (hi.trans hl) (not_lt.2 (hj l))
  have all : ∀ i, par (A.hole k) (A.outer i) = 0 :=
    round hO (A := fun i => par (A.hole k) (A.outer i) = 0)
      (fun i hi => one i _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _) hi) h0
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  exact ⟨apart p hp, one i _ (left_mem_segment _ _ _) _ hi (all i)⟩

/-- **Every outer polygon with holes satisfies the hypotheses of the package's theorem.** -/
theorem region_isRegion (C : Fin (h + 1) → Rooms.Polygon) (h0 : (C 0).carrier = curve A.outer)
    (hs : ∀ k, (C (Fin.succ k)).carrier = curve (A.hole k)) : Rooms.IsRegion C A.region := by
  set I : Set Plane := {p | p ∉ curve A.outer ∧ par A.outer p = 1} with hI
  let X : Fin h → Set Plane := fun k => {p | p ∉ curve (A.hole k) ∧ par (A.hole k) p = 0}
  let U : Set Plane := I ∩ ⋂ k, X k
  have oI : IsOpen I := isOpen_par A.outer_polygon 1
  have oX : ∀ k, IsOpen (X k) := fun k => isOpen_par (A.hole_polygon k) 0
  have oU : IsOpen U := oI.inter (isOpen_iInter_of_finite oX)
  have UP : U ⊆ A.region := by
    rintro p ⟨h1, h2⟩
    refine ⟨.inr ((inside_iff _ _).2 h1), fun k h3 => ?_⟩
    have := ((inside_iff _ _).1 h3).2
    rw [(mem_iInter.1 h2 k).2] at this; exact absurd this (by decide)
  have hclosed : IsClosed A.region := by
    have : A.region = {p | p ∉ curve A.outer ∧ par A.outer p = 0}ᶜ ∩
        ⋂ k, {p | p ∉ curve (A.hole k) ∧ par (A.hole k) p = 1}ᶜ := by
      ext p
      simp only [Gallery.region, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
      refine and_congr ?_ (forall_congr' fun k => not_congr (inside_iff _ _))
      constructor
      · rintro (h1 | h1) ⟨h2, h3⟩
        · exact h2 h1
        · have := (odd_iff _ _).1 h1.2; rw [h3] at this; exact absurd this (by decide)
      · intro h1
        by_contra h2; push Not at h2
        exact h1 (not_inside h2.1 h2.2)
    rw [this]
    exact (isOpen_par A.outer_polygon 0).isClosed_compl.inter
      (isClosed_iInter fun k => (isOpen_par (A.hole_polygon k) 1).isClosed_compl)
  -- every point of the floor touches `U`
  have PU : A.region ⊆ closure U := by
    rintro p ⟨h1, h2⟩
    have ev : (∃ᶠ q in 𝓝 p, q ∈ I) → (∀ k, ∀ᶠ q in 𝓝 p, q ∈ X k) → p ∈ closure U := by
      intro h3 h4
      rw [mem_closure_iff_frequently]
      exact (h3.and_eventually (eventually_all.2 h4)).mono fun q hq => ⟨hq.1, mem_iInter.2 hq.2⟩
    rcases h1 with h1 | h1
    · refine ev ?_ fun k => (oX k).mem_nhds (outer_out A k h1)
      exact mem_closure_iff_frequently.1 (touches A.outer_polygon 1 h1)
    · have h1' := (inside_iff _ _).1 h1
      by_cases h3 : ∃ k, p ∈ curve (A.hole k)
      · obtain ⟨k, hk⟩ := h3
        have h4 : ∃ᶠ q in 𝓝 p, q ∈ X k := mem_closure_iff_frequently.1 (touches (A.hole_polygon k) 0 hk)
        have h5 : ∀ l, l ≠ k → ∀ᶠ q in 𝓝 p, q ∈ X l := fun l hl =>
          (oX l).mem_nhds (not_inside (A.holes_apart k l hl.symm p hk).1 (h2 l))
        have h6 : ∀ᶠ q in 𝓝 p, ∀ l, l ≠ k → q ∈ X l := by
          refine eventually_all.2 fun l => ?_
          by_cases hl : l = k
          · exact .of_forall fun q h => absurd hl h
          · exact (h5 l hl).mono fun q hq _ => hq
        rw [mem_closure_iff_frequently]
        refine (h4.and_eventually (h6.and (oI.mem_nhds h1'))).mono fun q hq => ⟨hq.2.2, mem_iInter.2 fun l => ?_⟩
        by_cases hl : l = k
        · subst hl; exact hq.1
        · exact hq.2.1 l hl
      · push Not at h3
        exact subset_closure ⟨h1', mem_iInter.2 fun k => not_inside (h3 k) (h2 k)⟩
  have Uint : U ⊆ interior A.region := interior_maximal UP oU
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the polygons do not meet
    intro i j
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;> intro hij <;>
      rw [Set.disjoint_left] <;> intro p <;> simp only [h0, hs]
    · exact absurd rfl hij
    · exact fun h1 h2 => (A.hole_inside l p h2).1 h1
    · exact fun h1 h2 => (A.hole_inside k p h1).1 h2
    · exact fun h1 => (A.holes_apart k l (fun h => hij (by rw [h])) p h1).1
  · -- bounded and closed
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    have hO := A.outer_polygon
    have : Nonempty (Fin n₀) := ⟨⟨0, by have := hO.three; omega⟩⟩
    obtain ⟨a, ha⟩ := Finite.exists_min fun i => (A.outer i).1
    obtain ⟨b, hb⟩ := Finite.exists_max fun i => (A.outer i).1
    obtain ⟨a', ha'⟩ := Finite.exists_min fun i => (A.outer i).2
    obtain ⟨b', hb'⟩ := Finite.exists_max fun i => (A.outer i).2
    have hbox : ∀ i, A.outer i ∈ Icc (A.outer a).1 (A.outer b).1 ×ˢ Icc (A.outer a').2 (A.outer b').2 := fun i =>
      ⟨⟨ha i, hb i⟩, ha' i, hb' i⟩
    refine (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (A.outer a).1 (A.outer b).1 ×ˢ Icc (A.outer a').2 (A.outer b').2)).isBounded.subset ?_
    rintro p ⟨h1 | h1, _⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset (hbox _) (hbox _) hi
    · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, l, hl⟩ := box hO ((inside_iff _ _).1 h1).2
      exact ⟨⟨(ha j).trans hj, hi.le.trans (hb i)⟩, (ha' l).trans hl, hk.le.trans (hb' k)⟩
  · -- closure of the interior
    exact (hclosed.closure_subset_iff.2 interior_subset).antisymm (PU.trans (closure_mono Uint))
  · -- the boundary
    rw [hclosed.frontier_eq]
    ext p
    have hC : p ∈ (⋃ i, (C i).carrier) ↔ p ∈ curve A.outer ∨ ∃ k, p ∈ curve (A.hole k) := by
      rw [mem_iUnion, Fin.exists_fin_succ, h0]; simp only [hs]
    rw [hC]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3; push Not at h3
      refine h2 (Uint ⟨(inside_iff _ _).1 (h1.1.resolve_left h3.1), mem_iInter.2 fun k => ?_⟩)
      exact not_inside (h3.2 k) (h1.2 k)
    · rintro (h1 | ⟨k, h1⟩)
      · refine ⟨⟨.inl h1, fun k h2 => ?_⟩, fun h2 => ?_⟩
        · have := (outer_out A k h1).2
          rw [((inside_iff _ _).1 h2).2] at this; exact absurd this (by decide)
        · have h3 := mem_closure_iff_frequently.1 (touches A.outer_polygon 0 h1)
          obtain ⟨q, q1, q2⟩ := (h3.and_eventually (isOpen_interior.mem_nhds h2)).exists
          rcases (interior_subset q2).1 with h4 | h4
          · exact q1.1 h4
          · have := ((inside_iff _ _).1 h4).2; rw [q1.2] at this; exact absurd this (by decide)
      · refine ⟨⟨.inr (A.hole_inside k p h1), fun l h2 => ?_⟩, fun h2 => ?_⟩
        · by_cases hl : l = k
          · subst hl; exact h2.1 h1
          · exact (A.holes_apart k l (fun h => hl h.symm) p h1).2 h2
        · have h3 := mem_closure_iff_frequently.1 (touches (A.hole_polygon k) 1 h1)
          obtain ⟨q, q1, q2⟩ := (h3.and_eventually (isOpen_interior.mem_nhds h2)).exists
          exact (interior_subset q2).2 k ((inside_iff _ _).2 q1)

end

theorem statement_true : Statement := by
  intro n₀ h n A
  obtain ⟨C₀, a1, a2, a3⟩ := A.outer_polygon.toRooms
  choose C b1 b2 b3 using fun k => (A.hole_polygon k).toRooms
  obtain ⟨G, g1, g2, g3⟩ := orthogonal_art_gallery_with_holes h (Fin.cons C₀ C) A.region
    (region_isRegion A _ (by simpa using a3) (fun k => by simpa using b3 k))
  refine ⟨G, ?_, ?_, g3⟩
  · intro g hg
    obtain ⟨i, j, hj⟩ := g1 g hg
    revert j
    refine Fin.cases ?_ (fun k => ?_) i
    · intro j hj
      obtain ⟨i, hi⟩ := a2 j
      exact .inl ⟨i, hj.trans hi⟩
    · intro j hj
      obtain ⟨i, hi⟩ := b2 k j
      exact .inr ⟨k, i, hj.trans hi⟩
  · refine g2.trans (Nat.div_le_div_right (Nat.add_le_add_right ?_ h))
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact Nat.add_le_add a1 (Finset.sum_le_sum fun k _ => b1 k)

#print axioms region_isRegion
#print axioms statement_true

end OwnB
