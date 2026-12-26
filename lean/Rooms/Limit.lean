module

public import Rooms.Perturb
public import Rooms.Guards
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.Convex.Topology

/-! # The limit (section 9 of the text)

Guards for the moved rooms, for a sequence `ε → 0`, are guards for the room itself. -/

@[expose] public section

open Finset Filter Topology RightAngle

set_option linter.unusedSectionVars false

namespace Rooms

theorem ccw_combo (p q v x : Pt) {a b : ℝ} (h : a + b = 1) :
    ccw p q (a • v + b • x) = a * ccw p q v + b * ccw p q x := by
  obtain rfl : a = 1 - b := by linarith
  simp only [ccw, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem ccw_self_left (p q : Pt) : ccw p q p = 0 := by simp only [ccw]; ring
theorem ccw_self_right (p q : Pt) : ccw p q q = 0 := by simp only [ccw]; ring

theorem continuous_ccw (p q : Pt) : Continuous fun x => ccw p q x := by
  unfold ccw; fun_prop

theorem ccw_lim {ι : Type*} {l : Filter ι} {p q r : ι → Pt} {p0 q0 r0 : Pt}
    (hp : Tendsto p l (𝓝 p0)) (hq : Tendsto q l (𝓝 q0)) (hr : Tendsto r l (𝓝 r0)) :
    Tendsto (fun i => ccw (p i) (q i) (r i)) l (𝓝 (ccw p0 q0 r0)) := by
  have f1 : ∀ {p : ι → Pt} {p0 : Pt}, Tendsto p l (𝓝 p0) → Tendsto (fun i => (p i).1) l (𝓝 p0.1) :=
    fun h => (continuous_fst.tendsto _).comp h
  have f2 : ∀ {p : ι → Pt} {p0 : Pt}, Tendsto p l (𝓝 p0) → Tendsto (fun i => (p i).2) l (𝓝 p0.2) :=
    fun h => (continuous_snd.tendsto _).comp h
  unfold ccw
  exact (((f1 hq).sub (f1 hp)).mul ((f2 hr).sub (f2 hp))).sub
    (((f2 hq).sub (f2 hp)).mul ((f1 hr).sub (f1 hp)))

theorem dense_ccw {p q : Pt} (h : p ≠ q) : Dense {x | ccw p q x ≠ 0} := by
  intro x
  by_cases hx : ccw p q x = 0
  swap
  · exact subset_closure hx
  have h0 : 0 < (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
    by_contra h1
    have h2 : q.1 - p.1 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    have h3 : q.2 - p.2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    exact h (Prod.ext (by linarith) (by linarith))
  let f : ℝ → Pt := fun t => (x.1 - t * (q.2 - p.2), x.2 + t * (q.1 - p.1))
  have hf : Tendsto f (𝓝[≠] 0) (𝓝 x) := by
    have : ContinuousAt f 0 := by fun_prop
    have h1 := this.tendsto
    simp only [f, zero_mul, sub_zero, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hf ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h1 : ccw p q (f t) = ccw p q x + t * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by
    simp only [ccw, f]; ring
  change ccw p q (f t) ≠ 0
  rw [h1, hx, zero_add]
  exact mul_ne_zero ht h0.ne'

namespace Pos
variable {W : Type*} [Fintype W] [DecidableEq W] {c : Pos W} {σ : Equiv.Perm W} {P : Set Pt}

variable (c) in
/-- The corner with a given name. -/
def pc : W ⊕ W → Pt := Sum.elim c.b c.w

theorem Raw.pc_inj (h : Raw c σ P) : Function.Injective c.pc := by
  have key : ∀ E F, c.X E = c.X F → ∀ y, (y = c.YW E ∨ y = c.YB E) → (y = c.YW F ∨ y = c.YB F) →
      E = F := by
    intro E F h1 y h2 h3
    by_contra h4
    have a1 : min (c.YW E) (c.YB E) ≤ y ∧ y ≤ max (c.YW E) (c.YB E) := by
      rcases h2 with rfl | rfl <;> simp
    have a2 : min (c.YW F) (c.YB F) ≤ y ∧ y ≤ max (c.YW F) (c.YB F) := by
      rcases h3 with rfl | rfl <;> simp
    rcases h.dV E F h4 h1 with h5 | h5 <;> linarith [a1.1, a1.2, a2.1, a2.2]
  rintro (E | E) (F | F) h1 <;> have e1 := congrArg Prod.fst h1 <;> have e2 := congrArg Prod.snd h1 <;>
    simp only [pc, Sum.elim_inl, Sum.elim_inr, b, w] at e1 e2
  · rw [key E F e1 _ (.inr rfl) (.inr e2)]
  · have := key E F e1 _ (.inr rfl) (.inl e2)
    subst this; exact absurd e2.symm (h.neY E)
  · have := key E F e1 _ (.inl rfl) (.inr e2)
    subst this; exact absurd e2 (h.neY E)
  · rw [key E F e1 _ (.inl rfl) (.inl e2)]

theorem Raw.pc_tendsto (h : Raw c σ P) (v : W ⊕ W) :
    Tendsto (fun ε => (c.mv σ ε).pc v) (𝓝[>] 0) (𝓝 (c.pc v)) := by
  have hc : ∀ p q : ℝ, Tendsto (fun ε => p + ε * q) (𝓝[>] 0) (𝓝 p) := by
    intro p q
    have : ContinuousAt (fun ε : ℝ => p + ε * q) 0 := by fun_prop
    have h := this.tendsto
    simp only [zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  rcases v with E | E
  · exact (hc _ _).prodMk_nhds (hc _ _)
  · have h1 : c.YW E = c.YB (σ.symm E) := by
      have := h.hor (σ.symm E); rwa [Equiv.apply_symm_apply] at this
    simp only [pc, Sum.elim_inr, w, h1]
    exact (hc _ _).prodMk_nhds (hc _ _)

theorem Raw.ccw_tendsto (h : Raw c σ P) (u v : W ⊕ W) (x : Pt) :
    Tendsto (fun ε => ccw ((c.mv σ ε).pc u) ((c.mv σ ε).pc v) x) (𝓝[>] 0)
      (𝓝 (ccw (c.pc u) (c.pc v) x)) :=
  ccw_lim (h.pc_tendsto u) (h.pc_tendsto v) tendsto_const_nhds

theorem Raw.ccw3_tendsto (h : Raw c σ P) (u v z : W ⊕ W) :
    Tendsto (fun ε => ccw ((c.mv σ ε).pc u) ((c.mv σ ε).pc v) ((c.mv σ ε).pc z)) (𝓝[>] 0)
      (𝓝 (ccw (c.pc u) (c.pc v) (c.pc z))) :=
  ccw_lim (h.pc_tendsto u) (h.pc_tendsto v) (h.pc_tendsto z)

theorem mem_pts_iff {c : Pos W} {p : Pt} : p ∈ c.pts ↔ ∃ v, c.pc v = p := by
  constructor
  · rintro (⟨E, rfl⟩ | ⟨E, rfl⟩)
    · exact ⟨.inr E, rfl⟩
    · exact ⟨.inl E, rfl⟩
  · rintro ⟨E | E, rfl⟩
    · exact b_mem E
    · exact w_mem E

variable (c) in
/-- Generic points: also not at the height of a horizontal edge. -/
structure Gen' (x : Pt) : Prop where
  gen : c.Gen x
  hor : ∀ F, c.YB F ≠ x.2

theorem dense_gen' : Dense {x | c.Gen' x} := by
  have h1 : Dense (⋂ v : {v : (W ⊕ W) × (W ⊕ W) // c.pc v.1 ≠ c.pc v.2},
      {x | ccw (c.pc v.1.1) (c.pc v.1.2) x ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun v => ?_) fun v => dense_ccw v.2
    exact isOpen_ne_fun (continuous_ccw _ _) continuous_const
  have h2 : ∀ a : ℝ, Dense {x : Pt | a ≠ x.1} := by
    intro a
    refine (dense_ccw (p := (a, 0)) (q := (a, 1)) (by simp)).mono ?_
    intro x hx e
    apply hx
    simp only [ccw]; rw [← e]; ring
  have h3 : ∀ a : ℝ, Dense {x : Pt | a ≠ x.2} := by
    intro a
    refine (dense_ccw (p := (0, a)) (q := (1, a)) (by simp)).mono ?_
    intro x hx e
    apply hx
    simp only [ccw]; rw [← e]; ring
  have o1 : IsOpen (⋂ v : {v : (W ⊕ W) × (W ⊕ W) // c.pc v.1 ≠ c.pc v.2},
      {x | ccw (c.pc v.1.1) (c.pc v.1.2) x ≠ 0}) :=
    isOpen_iInter_of_finite fun v => isOpen_ne_fun (continuous_ccw _ _) continuous_const
  have h4 : Dense (⋂ v : W ⊕ W, {x : Pt | (c.pc v).1 ≠ x.1}) :=
    dense_iInter_of_isOpen (fun v => isOpen_ne_fun continuous_const continuous_fst) fun v => h2 _
  have o4 : IsOpen (⋂ v : W ⊕ W, {x : Pt | (c.pc v).1 ≠ x.1}) :=
    isOpen_iInter_of_finite fun v => isOpen_ne_fun continuous_const continuous_fst
  have h5 : Dense (⋂ F : W, {x : Pt | c.YB F ≠ x.2}) :=
    dense_iInter_of_isOpen (fun v => isOpen_ne_fun continuous_const continuous_snd) fun v => h3 _
  refine (((h1.inter_of_isOpen_left h4 o1).inter_of_isOpen_left h5 (o1.inter o4))).mono ?_
  rintro x ⟨⟨a1, a2⟩, a3⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at a1 a2 a3
  refine ⟨⟨?_, ?_⟩, a3⟩
  · intro p hp q hq hpq
    obtain ⟨u, rfl⟩ := mem_pts_iff.1 hp
    obtain ⟨v, rfl⟩ := mem_pts_iff.1 hq
    exact a1 ⟨(u, v), hpq⟩
  · intro p hp
    obtain ⟨u, rfl⟩ := mem_pts_iff.1 hp
    exact a2 u

theorem Raw.ev_gen (h : Raw c σ P) {x : Pt} (hx : c.Gen x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (c.mv σ ε).Gen x := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, u ≠ v →
      ccw ((c.mv σ ε).pc u) ((c.mv σ ε).pc v) x ≠ 0 := by
    rw [eventually_all]; intro u
    rw [eventually_all]; intro v
    by_cases huv : u = v
    · simp [huv]
    · filter_upwards [(h.ccw_tendsto u v x).eventually_ne (hx.line _ (mem_pts_iff.2 ⟨u, rfl⟩) _
        (mem_pts_iff.2 ⟨v, rfl⟩) (h.pc_inj.ne huv))] with ε h2 _
      exact h2
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, ((c.mv σ ε).pc u).1 ≠ x.1 := by
    rw [eventually_all]; intro u
    exact ((continuous_fst.tendsto _).comp (h.pc_tendsto u)).eventually_ne
      (hx.vert _ (mem_pts_iff.2 ⟨u, rfl⟩))
  filter_upwards [h1, h2] with ε h1 h2
  constructor
  · intro p hp q hq hpq
    obtain ⟨u, rfl⟩ := mem_pts_iff.1 hp
    obtain ⟨v, rfl⟩ := mem_pts_iff.1 hq
    exact h1 u v (by rintro rfl; exact hpq rfl)
  · intro p hp
    obtain ⟨u, rfl⟩ := mem_pts_iff.1 hp
    exact h2 u

theorem cr_tendsto {ι : Type*} {l : Filter ι} {p q : ι → Pt} {p0 q0 x : Pt}
    (hp : Tendsto p l (𝓝 p0)) (hq : Tendsto q l (𝓝 q0)) (h1 : p0.1 ≠ x.1) (h2 : q0.1 ≠ x.1)
    (h3 : ccw p0 q0 x ≠ 0) : ∀ᶠ i in l, cr (p i) (q i) x = cr p0 q0 x := by
  have t1 := ccw_lim hp hq (tendsto_const_nhds (x := x))
  have t2 := (continuous_fst.tendsto _).comp hp
  have t3 := (continuous_fst.tendsto _).comp hq
  have key : ∀ {f : ι → ℝ} {a b : ℝ}, Tendsto f l (𝓝 a) → a ≠ b →
      ∀ᶠ i in l, (f i < b ↔ a < b) ∧ (b < f i ↔ b < a) := by
    intro f a b hf hab
    rcases lt_or_gt_of_ne hab with h | h
    · filter_upwards [hf.eventually_lt_const h] with i hi
      exact ⟨iff_of_true hi h, iff_of_false (not_lt.2 (le_of_lt hi)) (not_lt.2 h.le)⟩
    · filter_upwards [hf.eventually_const_lt h] with i hi
      exact ⟨iff_of_false (not_lt.2 (le_of_lt hi)) (not_lt.2 h.le), iff_of_true hi h⟩
  filter_upwards [key t1 h3, key t2 h1, key t3 h2] with i a1 a2 a3
  simp only [Function.comp] at a1 a2 a3
  simp only [cr, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem Raw.ev_count (h : Raw c σ P) {x : Pt} (hx : c.Gen' x) : open Classical in
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ E, cr ((c.mv σ ε).b E) ((c.mv σ ε).w (σ E)) x =
      if x ∈ P then 1 else 0 := by
  classical
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ E, cr ((c.mv σ ε).b E) ((c.mv σ ε).w (σ E)) x =
      cr (c.b E) (c.w (σ E)) x := by
    rw [eventually_all]; intro E
    refine cr_tendsto (h.pc_tendsto (.inl E)) (h.pc_tendsto (.inr (σ E))) (hx.gen.vert _ (b_mem E))
      (hx.gen.vert _ (w_mem _)) (hx.gen.line _ (b_mem E) _ (w_mem _) ?_)
    exact h.pc_inj.ne (a₁ := .inl E) (a₂ := .inr (σ E)) (by simp)
  filter_upwards [h1] with ε h1
  rw [sum_congr rfl fun E _ => h1 E]
  have h2 := h.mem x.1 x.2 (fun F => hx.gen.vert _ (b_mem F)) hx.hor
  rw [Prod.mk.eta] at h2
  rw [← h2, cnt, sum_filter]
  refine sum_congr rfl fun E _ => ?_
  have v1 : c.X E ≠ x.1 := hx.gen.vert _ (b_mem E)
  have v2 : c.X (σ E) ≠ x.1 := hx.gen.vert _ (w_mem (σ E))
  have v3 := hx.hor E
  have e : ccw (c.b E) (c.w (σ E)) x = (c.X (σ E) - c.X E) * (x.2 - c.YB E) := by
    simp only [ccw, b, w, h.hor]; ring
  simp only [cr, e]
  change (if c.X E < x.1 ∧ x.1 < c.X (σ E) ∧ _ then (1 : ℤ) else 0) -
    (if c.X (σ E) < x.1 ∧ x.1 < c.X E ∧ _ then 1 else 0) = _
  rcases lt_or_gt_of_ne v1 with a1 | a1 <;> rcases lt_or_gt_of_ne v2 with a2 | a2 <;>
    rcases lt_or_gt_of_ne v3 with a3 | a3
  · simp [a1, a2, not_lt.2 a1.le, not_lt.2 a2.le]
  · simp [a1, a2, not_lt.2 a1.le, not_lt.2 a2.le]
  · simp [a1, a2, not_lt.2 a1.le, not_lt.2 a2.le, a3, mul_pos (sub_pos.2 (a1.trans a2)) (sub_pos.2 a3)]
  · simp [a1, a2, not_lt.2 a1.le, not_lt.2 a2.le, not_lt.2 a3.le,
      (mul_neg_of_pos_of_neg (sub_pos.2 (a1.trans a2)) (sub_neg.2 a3)).le]
  · simp [a1, a2, not_lt.2 a1.le, not_lt.2 a2.le, a3, mul_neg_of_neg_of_pos (sub_neg.2 (a2.trans a1)) (sub_pos.2 a3)]
  · simp [a1, a2, not_lt.2 a1.le, not_lt.2 a2.le, not_lt.2 a3.le,
      (mul_pos_of_neg_of_neg (sub_neg.2 (a2.trans a1)) (sub_neg.2 a3)).le]
  · simp [a1, a2, not_lt.2 a1.le, not_lt.2 a2.le]
  · simp [a1, a2, not_lt.2 a1.le, not_lt.2 a2.le]

/-- What a guard set of the moved room gives, with names of corners. -/
def Works (c : Pos W) (σ : Equiv.Perm W) (G : Finset (W ⊕ W)) (E A R L : W) (x : Pt) (ε : ℝ) : Prop :=
  (c.mv σ ε).Good E A R L ∧
    InQuad ((c.mv σ ε).b E) ((c.mv σ ε).w A) ((c.mv σ ε).b R) ((c.mv σ ε).w L) x ∧
    (∀ y, (c.mv σ ε).Gen y →
      InQuad ((c.mv σ ε).b E) ((c.mv σ ε).w A) ((c.mv σ ε).b R) ((c.mv σ ε).w L) y →
      ∑ E, cr ((c.mv σ ε).b E) ((c.mv σ ε).w (σ E)) y ≠ 0) ∧
    (.inl E ∈ G ∨ .inr A ∈ G ∨ .inl R ∈ G ∨ .inr L ∈ G)

theorem continuous_inQuad (a b r l : Pt) : IsOpen {x | InQuad a b r l x} := by
  have h : ∀ p q : Pt, IsOpen {x | 0 < ccw p q x} := fun p q =>
    isOpen_lt continuous_const (continuous_ccw p q)
  exact (h a b).inter ((h b r).inter ((h r l).inter (h l a)))

/-- The guard sees `x` in the limit. -/
theorem Raw.sees (h : Raw c σ P) (hP : IsClosed P) {G : Finset (W ⊕ W)} {E A R L : W} {x : Pt}
    (hx : c.Gen' x) (hw : ∃ᶠ ε in 𝓝[>] (0 : ℝ), Works c σ G E A R L x ε) :
    ∃ v ∈ G, segment ℝ (c.pc v) x ⊆ P := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a = c.pc (.inl E) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = c.pc (.inr A) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c.pc (.inl R) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = c.pc (.inr L) := ⟨_, rfl⟩
  -- the limit quad is convex, `x` lies strictly inside
  have lim3 : ∀ u v z : W ⊕ W, (∀ ε, Works c σ G E A R L x ε →
      0 < ccw ((c.mv σ ε).pc u) ((c.mv σ ε).pc v) ((c.mv σ ε).pc z)) →
      0 ≤ ccw (c.pc u) (c.pc v) (c.pc z) := fun u v z h1 =>
    ge_of_tendsto_of_frequently (h.ccw3_tendsto u v z) (hw.mono fun ε h2 => (h1 ε h2).le)
  have q1 := lim3 (.inl E) (.inr A) (.inl R) fun ε h1 => h1.1.abr
  have q2 := lim3 (.inl E) (.inr A) (.inr L) fun ε h1 => h1.1.abl
  have q3 := lim3 (.inl R) (.inr L) (.inl E) fun ε h1 => h1.1.rla
  have q4 := lim3 (.inl R) (.inr L) (.inr A) fun ε h1 => h1.1.rlb
  have lim2 : ∀ u v : W ⊕ W, u ≠ v → (∀ ε, Works c σ G E A R L x ε →
      0 < ccw ((c.mv σ ε).pc u) ((c.mv σ ε).pc v) x) → 0 < ccw (c.pc u) (c.pc v) x := by
    intro u v huv h1
    refine lt_of_le_of_ne (ge_of_tendsto_of_frequently (h.ccw_tendsto u v x)
      (hw.mono fun ε h2 => (h1 ε h2).le)) (Ne.symm ?_)
    exact hx.gen.line _ (mem_pts_iff.2 ⟨u, rfl⟩) _ (mem_pts_iff.2 ⟨v, rfl⟩) (h.pc_inj.ne huv)
  have x1 := lim2 (.inl E) (.inr A) (by simp) fun ε h1 => h1.2.1.1
  have x2 := lim2 (.inr A) (.inl R) (by simp) fun ε h1 => h1.2.1.2.1
  have x3 := lim2 (.inl R) (.inr L) (by simp) fun ε h1 => h1.2.1.2.2.1
  have x4 := lim2 (.inr L) (.inl E) (by simp) fun ε h1 => h1.2.1.2.2.2
  rw [← ha, ← hb, ← hr] at q1
  rw [← ha, ← hb, ← hl] at q2
  rw [← hr, ← hl, ← ha] at q3
  rw [← hr, ← hl, ← hb] at q4
  rw [← ha, ← hb] at x1
  rw [← hb, ← hr] at x2
  rw [← hr, ← hl] at x3
  rw [← hl, ← ha] at x4
  -- the inside of the limit quad lies in `P`
  have hin : ∀ z, InQuad a b r l z → z ∈ P := by
    have h1 : ∀ z, InQuad a b r l z → c.Gen' z → z ∈ P := by
      intro z hz hz'
      have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), InQuad ((c.mv σ ε).b E) ((c.mv σ ε).w A) ((c.mv σ ε).b R)
          ((c.mv σ ε).w L) z := by
        rw [ha, hb, hr, hl] at hz
        filter_upwards [(h.ccw_tendsto _ _ z).eventually_const_lt hz.1,
          (h.ccw_tendsto _ _ z).eventually_const_lt hz.2.1,
          (h.ccw_tendsto _ _ z).eventually_const_lt hz.2.2.1,
          (h.ccw_tendsto _ _ z).eventually_const_lt hz.2.2.2] with ε a1 a2 a3 a4
        exact ⟨a1, a2, a3, a4⟩
      obtain ⟨ε, e1, e2, e3, e4⟩ :=
        (hw.and_eventually (ev.and ((h.ev_gen hz'.gen).and (h.ev_count hz')))).exists
      have := e1.2.2.1 z e3 e2
      rw [e4] at this
      by_contra h5; simp [h5] at this
    intro z hz
    have h2 := dense_gen' (c := c) |>.open_subset_closure_inter (continuous_inQuad a b r l) hz
    have h3 : {x | InQuad a b r l x} ∩ {x | c.Gen' x} ⊆ P := fun y hy => h1 y hy.1 hy.2
    exact hP.closure_subset_iff.2 h3 h2
  -- so the open segment from a corner to `x` lies in `P`
  have hseg : ∀ v : Pt, 0 ≤ ccw a b v → 0 ≤ ccw b r v → 0 ≤ ccw r l v → 0 ≤ ccw l a v →
      segment ℝ v x ⊆ P := by
    intro v v1 v2 v3 v4
    refine (segment_subset_closure_openSegment).trans (hP.closure_subset_iff.2 ?_)
    rintro z ⟨s, t, hs, ht, hst, rfl⟩
    apply hin
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ccw_combo _ _ _ _ hst]
    · nlinarith [mul_nonneg hs.le v1, mul_pos ht x1]
    · nlinarith [mul_nonneg hs.le v2, mul_pos ht x2]
    · nlinarith [mul_nonneg hs.le v3, mul_pos ht x3]
    · nlinarith [mul_nonneg hs.le v4, mul_pos ht x4]
  obtain ⟨ε, h1⟩ := hw.exists
  rcases h1.2.2.2 with h2 | h2 | h2 | h2
  · refine ⟨_, h2, ?_⟩
    rw [← ha]
    exact hseg a (ccw_self_left _ _).ge (by rw [ccw_rot]; exact q1) q3 (ccw_self_right _ _).ge
  · refine ⟨_, h2, ?_⟩
    rw [← hb]
    exact hseg b (ccw_self_right _ _).ge (ccw_self_left _ _).ge q4
      (by rw [← ccw_rot l a b, ← ccw_rot a b l]; rw [ccw_rot]; exact q2)
  · refine ⟨_, h2, ?_⟩
    rw [← hr]
    exact hseg r q1 (ccw_self_right _ _).ge (ccw_self_left _ _).ge (by rw [ccw_rot]; exact q3)
  · refine ⟨_, h2, ?_⟩
    rw [← hl]
    exact hseg l q2 (by rw [← ccw_rot b r l, ← ccw_rot r l b, ccw_rot]; exact q4)
      (ccw_self_right _ _).ge (ccw_self_left _ _).ge

/-- **A fixed set of names of corners that works in the moved rooms for arbitrarily small `ε` guards the
room.** -/
theorem Raw.guards_of (h : Raw c σ P) (hP : closure (interior P) = P) {G : Finset (W ⊕ W)}
    (hG : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, (c.mv σ ε).Gen x →
      ∑ E, cr ((c.mv σ ε).b E) ((c.mv σ ε).w (σ E)) x ≠ 0 → ∃ E A R L, Works c σ G E A R L x ε) :
    ∀ x ∈ P, ∃ v ∈ G, segment ℝ (c.pc v) x ⊆ P := by
  classical
  have hcl : IsClosed P := by rw [← hP]; exact isClosed_closure
  -- generic points
  have h2 : ∀ x ∈ P, c.Gen' x → ∃ v ∈ G, segment ℝ (c.pc v) x ⊆ P := by
    intro x hx hx'
    have h3 : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ q : W × W × W × W, Works c σ G q.1 q.2.1 q.2.2.1 q.2.2.2 x ε := by
      refine (hG.and_eventually ((h.ev_gen hx'.gen).and (h.ev_count hx'))).mono ?_
      rintro ε ⟨a1, a2, a3⟩
      obtain ⟨E, A, R, L, h4⟩ := a1 x a2 (by rw [a3]; simp [hx])
      exact ⟨(E, A, R, L), h4⟩
    have h4 : ∃ q : W × W × W × W, ∃ᶠ ε in 𝓝[>] (0 : ℝ),
        Works c σ G q.1 q.2.1 q.2.2.1 q.2.2.2 x ε := by
      by_contra hcon
      rw [not_exists] at hcon
      apply h3
      have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q : W × W × W × W,
          ¬ Works c σ G q.1 q.2.1 q.2.2.1 q.2.2.2 x ε := by
        rw [eventually_all]; intro q; exact not_frequently.1 (hcon q)
      filter_upwards [this] with ε h5
      push Not; exact h5
    obtain ⟨q, hq⟩ := h4
    exact h.sees hcl hx' hq
  -- all points
  let V : Set Pt := ⋃ v ∈ G, {x | segment ℝ (c.pc v) x ⊆ P}
  have hV : IsClosed V := by
    refine isClosed_biUnion_finset fun v _ => ?_
    have : {x | segment ℝ (c.pc v) x ⊆ P} =
        ⋂ t ∈ Set.Icc (0 : ℝ) 1, (fun x => (1 - t) • c.pc v + t • x) ⁻¹' P := by
      ext x
      change segment ℝ (c.pc v) x ⊆ P ↔ _
      rw [segment_eq_image]
      simp only [Set.image_subset_iff, Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_biInter fun t _ => hcl.preimage (by fun_prop)
  have h3 : P ⊆ V := by
    have h4 : interior P ⊆ closure (interior P ∩ {x | c.Gen' x}) :=
      dense_gen'.open_subset_closure_inter isOpen_interior
    have h5 : interior P ∩ {x | c.Gen' x} ⊆ V := by
      rintro x ⟨h6, h7⟩
      obtain ⟨v, h8, h9⟩ := h2 x (interior_subset h6) h7
      exact Set.mem_biUnion h8 h9
    calc P = closure (interior P) := hP.symm
      _ ⊆ closure (closure (interior P ∩ {x | c.Gen' x})) := closure_mono h4
      _ = closure (interior P ∩ {x | c.Gen' x}) := closure_closure
      _ ⊆ V := hV.closure_subset_iff.2 h5
  intro x hx
  obtain ⟨v, h4, h5⟩ := Set.mem_iUnion₂.1 (h3 hx)
  exact ⟨v, h4, h5⟩

/-- **Guards for a room that need not be in general position.** -/
theorem Raw.guards (T3 : Theorem3Statement) [Nonempty W] (h : Raw c σ P) (hP : closure (interior P) = P)
    {T : Type*} [Fintype T] {lam : W → T} (l0 : Function.Surjective lam)
    (l1 : ∀ E, lam (σ E) = lam E)
    (l2 : ∀ E F, lam E = lam F → ∀ p : W → Prop, (∀ x, p (σ x) ↔ p x) → (p E ↔ p F)) :
    ∃ G : Finset (W ⊕ W), 4 * G.card + 1 ≤ 2 * Fintype.card W + Fintype.card T ∧
      ∀ x ∈ P, ∃ v ∈ G, segment ℝ (c.pc v) x ⊆ P := by
  classical
  have h1 : ∃ G : Finset (W ⊕ W), ∃ᶠ ε in 𝓝[>] (0 : ℝ),
      4 * G.card + 1 ≤ 2 * Fintype.card W + Fintype.card T ∧
      ∀ x, (c.mv σ ε).Gen x → ∑ E, cr ((c.mv σ ε).b E) ((c.mv σ ε).w (σ E)) x ≠ 0 →
        ∃ E A R L, Works c σ G E A R L x ε := by
    by_contra hcon
    rw [not_exists] at hcon
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ G : Finset (W ⊕ W), ¬ (
        4 * G.card + 1 ≤ 2 * Fintype.card W + Fintype.card T ∧
        ∀ x, (c.mv σ ε).Gen x → ∑ E, cr ((c.mv σ ε).b E) ((c.mv σ ε).w (σ E)) x ≠ 0 →
          ∃ E A R L, Works c σ G E A R L x ε) := by
      rw [eventually_all]; intro G
      exact not_frequently.1 (hcon G)
    obtain ⟨ε, h3, h4⟩ := (h2.and h.layout).exists
    obtain ⟨G, h5, h6⟩ := h4.guards T3 l0 l1 l2
    refine h3 G ⟨h5, fun x hx hx1 => ?_⟩
    obtain ⟨E, A, R, L, h7, h8, h9, h10⟩ := h6 x hx hx1
    exact ⟨E, A, R, L, h7, h8, h9, h10⟩
  obtain ⟨G, hG⟩ := h1
  obtain ⟨ε0, hG0, _⟩ := hG.exists
  exact ⟨G, hG0, h.guards_of hP (hG.mono fun _ h1 => h1.2)⟩

end Pos
end Rooms
