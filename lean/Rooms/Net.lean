module

public import Rooms.Limit

/-! # From the walls of a region to an oriented room

`Net c σ P`: the walls and the horizontal edges of the polygons (each polygon directed in one of
the two ways) and the region `P` they bound.  `Net.sign`: the polygons whose direction has `P` on
the left, and the count of the horizontal edges below a point. -/

@[expose] public section

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace Rooms

theorem conn {P S : Set Pt} (hS : IsPreconnected S) (h : ∀ z ∈ S, z ∉ frontier P) {a b : Pt}
    (ha : a ∈ S) (hb : b ∈ S) : a ∈ P ↔ b ∈ P := by
  have key : ∀ a ∈ S, ∀ b ∈ S, a ∈ P → b ∈ P := by
    intro a ha b hb h1
    by_contra h2
    have h3 : ∀ z ∈ S, z ∈ interior P ∨ z ∈ (closure P)ᶜ := by
      intro z hz
      by_cases h4 : z ∈ closure P
      · left; by_contra h5; exact h z hz ⟨h4, h5⟩
      · exact .inr h4
    obtain ⟨z, _, h4, h5⟩ := hS (interior P) (closure P)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl h3
      ⟨a, ha, (h3 a ha).resolve_right fun h4 => h4 (subset_closure h1)⟩
      ⟨b, hb, (h3 b hb).resolve_left fun h4 => h2 (interior_subset h4)⟩
    exact h5 (interior_subset_closure h4)
  exact ⟨key a ha b hb, key b hb a ha⟩

theorem free_v {P : Set Pt} {x y y' : ℝ} (h : ∀ t ∈ Set.uIcc y y', (x, t) ∉ frontier P) :
    (x, y) ∈ P ↔ (x, y') ∈ P := by
  refine conn (S := {x} ×ˢ Set.uIcc y y') (isPreconnected_singleton.prod isPreconnected_uIcc) ?_ ?_ ?_
  · rintro ⟨u, t⟩ ⟨h1, h2⟩
    rw [Set.mem_singleton_iff] at h1; simp only at h1; subst h1; exact h t h2
  · exact ⟨rfl, Set.left_mem_uIcc⟩
  · exact ⟨rfl, Set.right_mem_uIcc⟩

theorem free_h {P : Set Pt} {x x' y : ℝ} (h : ∀ t ∈ Set.uIcc x x', (t, y) ∉ frontier P) :
    (x, y) ∈ P ↔ (x', y) ∈ P := by
  refine conn (S := Set.uIcc x x' ×ˢ {y}) (isPreconnected_uIcc.prod isPreconnected_singleton) ?_ ?_ ?_
  · rintro ⟨u, t⟩ ⟨h1, h2⟩
    rw [Set.mem_singleton_iff] at h2; simp only at h2; subst h2; exact h u h1
  · exact ⟨Set.left_mem_uIcc, rfl⟩
  · exact ⟨Set.right_mem_uIcc, rfl⟩

/-- At a boundary point near which the boundary lies on a horizontal line, exactly one side of the
line belongs to the region. -/
theorem cross {P U : Set Pt} (hP : closure (interior P) = P) (hU : IsOpen U) (hc : Convex ℝ U)
    {z a b : Pt} (hz : z ∈ U) (hzf : z ∈ frontier P) (hf : ∀ w ∈ U, w ∈ frontier P → w.2 = z.2)
    (ha : a ∈ U) (ha' : z.2 < a.2) (hb : b ∈ U) (hb' : b.2 < z.2) : a ∈ P ↔ b ∉ P := by
  have hcl : IsClosed P := by rw [← hP]; exact isClosed_closure
  have h1 : ∀ w ∈ U, z.2 < w.2 → (w ∈ P ↔ a ∈ P) := by
    intro w hw hw'
    have hs : Convex ℝ (U ∩ {w : Pt | z.2 < w.2}) :=
      hc.inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear _)
    exact conn hs.isPreconnected (fun v hv hv' => (hf v hv.1 hv').not_gt hv.2) ⟨hw, hw'⟩ ⟨ha, ha'⟩
  have h2 : ∀ w ∈ U, w.2 < z.2 → (w ∈ P ↔ b ∈ P) := by
    intro w hw hw'
    have hs : Convex ℝ (U ∩ {w : Pt | w.2 < z.2}) :=
      hc.inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear _)
    exact conn hs.isPreconnected (fun v hv hv' => (hf v hv.1 hv').not_lt hv.2) ⟨hw, hw'⟩ ⟨hb, hb'⟩
  have hd : Dense {w : Pt | w.2 ≠ z.2} := by
    refine (dense_ccw (p := (0, z.2)) (q := (1, z.2)) (by simp)).mono ?_
    intro x hx e
    apply hx
    simp only [ccw]; rw [e]; ring
  constructor
  · intro h3 h4
    have h5 : U ∩ {w : Pt | w.2 ≠ z.2} ⊆ P := by
      rintro w ⟨hw, hw'⟩
      rcases lt_or_gt_of_ne hw' with h6 | h6
      · exact (h2 w hw h6).2 h4
      · exact (h1 w hw h6).2 h3
    have h6 : U ⊆ P := (hd.open_subset_closure_inter hU).trans (hcl.closure_subset_iff.2 h5)
    exact hzf.2 (mem_interior.2 ⟨U, h6, hU, hz⟩)
  · intro h3
    by_contra h4
    have h5 : z ∈ closure (interior P) := by rw [hP]; exact hcl.frontier_subset hzf
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h5 U hU hz
    obtain ⟨v, hv, hv'⟩ := hd.inter_open_nonempty (U ∩ interior P) (hU.inter isOpen_interior)
      ⟨w, hw, hw'⟩
    have h6 : v ∈ P := interior_subset hv.2
    rcases lt_or_gt_of_ne hv' with h7 | h7
    · exact h3 ((h2 v hv.1 h7).1 h6)
    · exact h4 ((h1 v hv.1 h7).1 h6)

/-- If the ends of an interval keep a distance from `a`, it contains `a` as soon as it contains a
point near `a`. -/
theorem gap_mem {p q a t δ : ℝ} (hp : p = a ∨ 2 * δ < |p - a|) (hq : q = a ∨ 2 * δ < |q - a|)
    (h0 : 0 < δ) (h : t ∈ Set.uIcc p q) (ht : |t - a| ≤ δ) : a ∈ Set.uIcc p q := by
  rw [Set.mem_uIcc] at h ⊢
  rw [abs_le] at ht
  have hp' : p ≤ a ∨ a + 2 * δ < p := by
    rcases hp with h1 | h1
    · exact .inl h1.le
    · rcases lt_abs.1 h1 with h2 | h2
      · right; linarith
      · left; linarith
  have hp'' : a ≤ p ∨ p < a - 2 * δ := by
    rcases hp with h1 | h1
    · exact .inl h1.ge
    · rcases lt_abs.1 h1 with h2 | h2
      · left; linarith
      · right; linarith
  have hq' : q ≤ a ∨ a + 2 * δ < q := by
    rcases hq with h1 | h1
    · exact .inl h1.le
    · rcases lt_abs.1 h1 with h2 | h2
      · right; linarith
      · left; linarith
  have hq'' : a ≤ q ∨ q < a - 2 * δ := by
    rcases hq with h1 | h1
    · exact .inl h1.ge
    · rcases lt_abs.1 h1 with h2 | h2
      · left; linarith
      · right; linarith
  rcases h with h | h
  · left
    constructor
    · rcases hp' with h1 | h1
      · exact h1
      · linarith
    · rcases hq'' with h1 | h1
      · exact h1
      · linarith
  · right
    constructor
    · rcases hq' with h1 | h1
      · exact h1
      · linarith
    · rcases hp'' with h1 | h1
      · exact h1
      · linarith

theorem sep_uIcc {a b a' b' t : ℝ} (h : Sep a b a' b') (h1 : t ∈ Set.uIcc a b)
    (h2 : t ∈ Set.uIcc a' b') : False := by
  simp only [Set.uIcc, Set.mem_Icc] at h1 h2
  rcases h with h | h
  · have := h1.2.trans_lt (h.trans_le h2.1); exact lt_irrefl _ this
  · have := h2.2.trans_lt (h.trans_le h1.1); exact lt_irrefl _ this

namespace Pos
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The walls `E` (from `w E` to `b E`) and the horizontal edges `F` (from `b F` to `w (σ F)`) of
the polygons that bound the region `P`. -/
structure Net (c : Pos W) (σ : Equiv.Perm W) (P : Set Pt) : Prop where
  hor : ∀ E, c.YW (σ E) = c.YB E
  neX : ∀ E, c.X (σ E) ≠ c.X E
  neY : ∀ E, c.YW E ≠ c.YB E
  dV : ∀ E F, E ≠ F → c.X E = c.X F → Sep (c.YW E) (c.YB E) (c.YW F) (c.YB F)
  dH : ∀ E F, E ≠ F → c.YB E = c.YB F → Sep (c.X E) (c.X (σ E)) (c.X F) (c.X (σ F))
  dHV : ∀ E F, F ≠ E → σ F ≠ E → c.X E ∈ Set.uIcc (c.X F) (c.X (σ F)) →
    c.YB F ∉ Set.uIcc (c.YW E) (c.YB E)
  cpt : IsCompact P
  reg : closure (interior P) = P
  bd : ∀ z, z ∈ frontier P ↔ (∃ E, z.1 = c.X E ∧ z.2 ∈ Set.uIcc (c.YW E) (c.YB E)) ∨
    ∃ F, z.2 = c.YB F ∧ z.1 ∈ Set.uIcc (c.X F) (c.X (σ F))

variable {c : Pos W} {σ : Equiv.Perm W} {P : Set Pt}

/-- `x` lies strictly between the ends of the horizontal edge `F`. -/
def Over (c : Pos W) (σ : Equiv.Perm W) (F : W) (x : ℝ) : Prop :=
  (c.X F < x ∧ x < c.X (σ F)) ∨ (c.X (σ F) < x ∧ x < c.X F)

theorem Over.mem {F : W} {x : ℝ} (h : c.Over σ F x) : x ∈ Set.uIcc (c.X F) (c.X (σ F)) := by
  rw [Set.mem_uIcc]
  rcases h with h | h
  · exact .inl ⟨h.1.le, h.2.le⟩
  · exact .inr ⟨h.1.le, h.2.le⟩

theorem Over.ne {F : W} {x : ℝ} (h : c.Over σ F x) : x ≠ c.X F ∧ x ≠ c.X (σ F) := by
  rcases h with h | h
  · exact ⟨h.1.ne', h.2.ne⟩
  · exact ⟨h.2.ne, h.1.ne'⟩

/-- `δ` is small. -/
structure Small (c : Pos W) (δ : ℝ) : Prop where
  pos : 0 < δ
  x : ∀ E F, c.X E = c.X F ∨ 2 * δ < |c.X E - c.X F|
  y : ∀ E F, c.YB E = c.YB F ∨ 2 * δ < |c.YB E - c.YB F|

theorem exists_small (c : Pos W) : ∃ δ, c.Small δ := by
  have key : ∀ f : W → ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ E F, f E = f F ∨ 2 * δ < |f E - f F| := by
    intro f
    rw [eventually_all]; intro E
    rw [eventually_all]; intro F
    by_cases h : f E = f F
    · simp [h]
    · have h1 : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝 0) := by
        have : ContinuousAt (fun δ : ℝ => 2 * δ) 0 := by fun_prop
        have h := this.tendsto
        simp only [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      filter_upwards [h1.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 h))] with δ h2
      exact .inr h2
  obtain ⟨δ, h1, h2, h3⟩ := ((key c.X).and ((key c.YB).and self_mem_nhdsWithin)).exists
  exact ⟨δ, h3, h1, h2⟩

section
variable {δ : ℝ} (N : Net c σ P) (hδ : c.Small δ)
include N hδ

theorem Net.yw (E : W) (F : W) : c.YW E = c.YB F ∨ 2 * δ < |c.YW E - c.YB F| := by
  have := N.hor (σ.symm E)
  rw [Equiv.apply_symm_apply] at this
  rw [this]; exact hδ.y _ _

omit N in
theorem Small.not_x {E F : W} {t : ℝ} (ht : t = δ ∨ t = -δ) : c.X E ≠ c.X F + t := by
  have h0 := hδ.pos
  intro h
  have h1 : |c.X E - c.X F| = δ := by
    rw [h]; rcases ht with rfl | rfl
    · rw [add_sub_cancel_left, abs_of_pos h0]
    · rw [add_sub_cancel_left, abs_neg, abs_of_pos h0]
  rcases hδ.x E F with h2 | h2
  · rw [h2, sub_self, abs_zero] at h1; linarith
  · rw [h1] at h2; linarith

omit N in
theorem Small.not_y {E F : W} {t : ℝ} (ht : t = δ ∨ t = -δ) : c.YB E ≠ c.YB F + t := by
  have h0 := hδ.pos
  intro h
  have h1 : |c.YB E - c.YB F| = δ := by
    rw [h]; rcases ht with rfl | rfl
    · rw [add_sub_cancel_left, abs_of_pos h0]
    · rw [add_sub_cancel_left, abs_neg, abs_of_pos h0]
  rcases hδ.y E F with h2 | h2
  · rw [h2, sub_self, abs_zero] at h1; linarith
  · rw [h1] at h2; linarith

omit N hδ in
theorem abs_t {t : ℝ} (h0 : 0 < δ) (ht : t = δ ∨ t = -δ) (a : ℝ) : |a + t - a| ≤ δ := by
  rw [add_sub_cancel_left]
  rcases ht with rfl | rfl
  · rw [abs_of_pos h0]
  · rw [abs_neg, abs_of_pos h0]

/-- The points just above (just below) a horizontal edge are all in `P` or all outside. -/
theorem Net.along {F : W} {x x' t : ℝ} (hx : c.Over σ F x) (hx' : c.Over σ F x')
    (ht : t = δ ∨ t = -δ) : (x, c.YB F + t) ∈ P ↔ (x', c.YB F + t) ∈ P := by
  refine free_h fun u hu hf => ?_
  have hu' : c.Over σ F u := by
    rw [Set.mem_uIcc] at hu
    rcases hx with hx | hx <;> rcases hx' with hx' | hx' <;> rcases hu with hu | hu
    · exact .inl ⟨hx.1.trans_le hu.1, hu.2.trans_lt hx'.2⟩
    · exact .inl ⟨hx'.1.trans_le hu.1, hu.2.trans_lt hx.2⟩
    · linarith [hx.1.trans hx.2, hx'.1.trans hx'.2]
    · linarith [hx.1.trans hx.2, hx'.1.trans hx'.2]
    · linarith [hx.1.trans hx.2, hx'.1.trans hx'.2]
    · linarith [hx.1.trans hx.2, hx'.1.trans hx'.2]
    · exact .inr ⟨hx.1.trans_le hu.1, hu.2.trans_lt hx'.2⟩
    · exact .inr ⟨hx'.1.trans_le hu.1, hu.2.trans_lt hx.2⟩
  rcases (N.bd _).1 hf with ⟨E, h1, h2⟩ | ⟨G, h1, _⟩
  · simp only at h1 h2
    have h3 : c.YB F ∈ Set.uIcc (c.YW E) (c.YB E) :=
      gap_mem (N.yw hδ E F) (hδ.y E F) hδ.pos h2 (abs_t hδ.pos ht _)
    refine N.dHV E F ?_ ?_ (h1 ▸ hu'.mem) h3
    · rintro rfl; exact hu'.ne.1 h1
    · rintro rfl; exact hu'.ne.2 h1
  · exact hδ.not_y ht h1.symm

/-- Exactly one of the two sides of a horizontal edge belongs to `P`. -/
theorem Net.sides {F : W} {x : ℝ} (hx : c.Over σ F x) (hx' : ∀ E, c.X E ≠ x) :
    (x, c.YB F + δ) ∈ P ↔ (x, c.YB F - δ) ∉ P := by
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ E, r < |c.X E - x| := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ E, r < |c.X E - x| := by
      rw [eventually_all]; intro E
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const
        (abs_pos.2 (sub_ne_zero.2 (hx' E)))
    obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, h3, h2⟩
  have h0 := hδ.pos
  have hb : ∀ z : Pt, z ∈ Set.Ioo (x - r) (x + r) ×ˢ Set.Ioo (c.YB F - 2 * δ) (c.YB F + 2 * δ) ↔
      (x - r < z.1 ∧ z.1 < x + r) ∧ c.YB F - 2 * δ < z.2 ∧ z.2 < c.YB F + 2 * δ := fun z => Iff.rfl
  refine cross (U := Set.Ioo (x - r) (x + r) ×ˢ Set.Ioo (c.YB F - 2 * δ) (c.YB F + 2 * δ))
    (z := (x, c.YB F)) N.reg (isOpen_Ioo.prod isOpen_Ioo) ((convex_Ioo _ _).prod (convex_Ioo _ _))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hb]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
  · exact (N.bd _).2 (.inr ⟨F, rfl, hx.mem⟩)
  · intro w hw hf
    rw [hb] at hw
    rcases (N.bd _).1 hf with ⟨E, h1, _⟩ | ⟨G, h1, _⟩
    · exfalso
      have := hr E
      rw [← h1] at this
      rcases lt_abs.1 this with h2 | h2 <;> linarith [hw.1.1, hw.1.2]
    · simp only
      rcases hδ.y G F with h2 | h2
      · rw [h1, h2]
      · exfalso
        rw [← h1] at h2
        rcases lt_abs.1 h2 with h2 | h2 <;> linarith [hw.2.1, hw.2.2]
  · rw [hb]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
  · simp only; linarith
  · rw [hb]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
  · simp only; linarith

/-- The points beside a wall. -/
theorem Net.beside {E : W} {t y y' : ℝ} (ht : t = δ ∨ t = -δ)
    (hy : ∀ u ∈ Set.uIcc y y', (c.YW E < u ∧ u < c.YB E) ∨ (c.YB E < u ∧ u < c.YW E)) :
    (c.X E + t, y) ∈ P ↔ (c.X E + t, y') ∈ P := by
  refine free_v fun u hu hf => ?_
  have hu := hy u hu
  have hu1 : u ∈ Set.uIcc (c.YW E) (c.YB E) := by
    rw [Set.mem_uIcc]
    rcases hu with h | h
    · exact .inl ⟨h.1.le, h.2.le⟩
    · exact .inr ⟨h.1.le, h.2.le⟩
  have hu2 : u ≠ c.YW E ∧ u ≠ c.YB E := by
    rcases hu with h | h
    · exact ⟨h.1.ne', h.2.ne⟩
    · exact ⟨h.2.ne, h.1.ne'⟩
  rcases (N.bd _).1 hf with ⟨G, h1, _⟩ | ⟨G, h1, h2⟩
  · exact hδ.not_x ht h1.symm
  · simp only at h1 h2
    have h3 : c.X E ∈ Set.uIcc (c.X G) (c.X (σ G)) :=
      gap_mem (hδ.x G E) (hδ.x (σ G) E) hδ.pos h2 (abs_t hδ.pos ht _)
    refine N.dHV E G ?_ ?_ h3 (h1 ▸ hu1)
    · rintro rfl; exact hu2.2 h1
    · rintro rfl; exact hu2.1 (h1.trans (N.hor G).symm)

/-- Near a corner of the room only the two edges at the corner are boundary; so three of the four
quarters around the corner are in `P` together or outside together. -/
theorem Net.corner {E H : W} {p q S T : ℝ} (hS : S = δ ∨ S = -δ) (hT : T = δ ∨ T = -δ)
    (h1 : Set.uIcc (c.X H) (c.X (σ H)) = Set.uIcc p (c.X E))
    (h2 : Set.uIcc (c.YW E) (c.YB E) = Set.uIcc q (c.YB H))
    (hp : 0 < (p - c.X E) * S) (hq : 0 < (q - c.YB H) * T) :
    ((c.X E - S, c.YB H + T) ∈ P ↔ (c.X E - S, c.YB H - T) ∈ P) ∧
    ((c.X E - S, c.YB H - T) ∈ P ↔ (c.X E + S, c.YB H - T) ∈ P) := by
  have h0 := hδ.pos
  have hSS : S * S = δ * δ := by rcases hS with rfl | rfl <;> ring
  have hTT : T * T = δ * δ := by rcases hT with rfl | rfl <;> ring
  have hdd : 0 < δ * δ := mul_pos h0 h0
  have side : ∀ {p a u S : ℝ}, 0 < (p - a) * S → u ∈ Set.uIcc p a → 0 ≤ (u - a) * S := by
    intro p a u S hp hu
    rw [Set.mem_uIcc] at hu
    rcases lt_or_ge 0 S with h3 | h3
    · have h4 : a < p := by
        by_contra h5; nlinarith
      rcases hu with hu | hu
      · nlinarith
      · nlinarith
    · have h4 : p < a := by
        by_contra h5; nlinarith
      rcases hu with hu | hu
      · nlinarith
      · nlinarith
  have near : ∀ z ∈ frontier P, |z.1 - c.X E| ≤ δ → |z.2 - c.YB H| ≤ δ →
      (z.2 = c.YB H ∧ 0 ≤ (z.1 - c.X E) * S) ∨ (z.1 = c.X E ∧ 0 ≤ (z.2 - c.YB H) * T) := by
    intro z hz a1 a2
    rcases (N.bd _).1 hz with ⟨G, h3, h4⟩ | ⟨G, h3, h4⟩
    · right
      have h5 : c.X G = c.X E := by
        rcases hδ.x G E with h5 | h5
        · exact h5
        · rw [← h3] at h5; linarith
      have h6 : c.YB H ∈ Set.uIcc (c.YW G) (c.YB G) :=
        gap_mem (N.yw hδ G H) (hδ.y G H) h0 h4 a2
      have h7 : G = E := by
        by_contra h7
        exact sep_uIcc (N.dV G E h7 h5) h6 (by rw [h2]; exact Set.right_mem_uIcc)
      subst h7
      rw [h2] at h4
      exact ⟨h3, side hq h4⟩
    · left
      have h5 : c.YB G = c.YB H := by
        rcases hδ.y G H with h5 | h5
        · exact h5
        · rw [← h3] at h5; linarith
      have h6 : c.X E ∈ Set.uIcc (c.X G) (c.X (σ G)) :=
        gap_mem (hδ.x G E) (hδ.x (σ G) E) h0 h4 a1
      have h7 : G = H := by
        by_contra h7
        exact sep_uIcc (N.dH G H h7 h5) h6 (by rw [h1]; exact Set.right_mem_uIcc)
      subst h7
      rw [h1] at h4
      exact ⟨h3, side hp h4⟩
  have habs : ∀ {a u S : ℝ}, (S = δ ∨ S = -δ) → u ∈ Set.uIcc (a - S) (a + S) → |u - a| ≤ δ := by
    intro a u S hS hu
    rw [Set.mem_uIcc] at hu
    rw [abs_le]
    rcases hS with rfl | rfl <;> rcases hu with hu | hu <;> constructor <;> linarith
  have hself : ∀ {a S : ℝ}, (S = δ ∨ S = -δ) → |a - S - a| ≤ δ := by
    intro a S hS
    rw [abs_le]
    rcases hS with rfl | rfl <;> constructor <;> linarith
  constructor
  · refine free_v fun u hu hf => ?_
    rw [Set.uIcc_comm] at hu
    rcases near _ hf (hself hS) (habs hT hu) with ⟨_, h4⟩ | ⟨h3, _⟩
    · simp only at h4; nlinarith
    · simp only at h3
      have : S = 0 := by linarith
      rw [this] at hSS; linarith
  · refine free_h fun u hu hf => ?_
    rcases near _ hf (habs hS hu) (hself hT) with ⟨h3, _⟩ | ⟨_, h4⟩
    · simp only at h3
      have : T = 0 := by linarith
      rw [this] at hTT; linarith
    · simp only at h4; nlinarith

end

/-- `δ` with the sign of the direction of the horizontal edge `F`. -/
noncomputable def dd (c : Pos W) (σ : Equiv.Perm W) (δ : ℝ) (F : W) : ℝ :=
  if c.X F < c.X (σ F) then δ else -δ

theorem dd_or (δ : ℝ) (F : W) : c.dd σ δ F = δ ∨ c.dd σ δ F = -δ := by
  unfold dd; split_ifs <;> simp

/-- `P` lies on the left of the directed edge `F`. -/
def Lft (c : Pos W) (σ : Equiv.Perm W) (P : Set Pt) (δ : ℝ) (F : W) : Prop :=
  (c.X F + c.dd σ δ F, c.YB F + c.dd σ δ F) ∈ P

section
variable {δ : ℝ} (N : Net c σ P) (hδ : c.Small δ)
include N hδ

theorem Net.wide (F : W) : (c.X F < c.X (σ F) ∧ c.X F + 2 * δ < c.X (σ F)) ∨
    (c.X (σ F) < c.X F ∧ c.X (σ F) + 2 * δ < c.X F) := by
  rcases hδ.x F (σ F) with h | h
  · exact absurd h.symm (N.neX F)
  · have := hδ.pos
    rcases lt_abs.1 h with h | h
    · right; constructor <;> linarith
    · left; constructor <;> linarith

theorem Net.lft_iff {F : W} {x : ℝ} (hx : c.Over σ F x) :
    c.Lft σ P δ F ↔ (x, c.YB F + c.dd σ δ F) ∈ P := by
  refine N.along hδ ?_ hx (dd_or δ F)
  have := hδ.pos
  unfold dd
  rcases N.wide hδ F with h | h
  · rw [ite_eq_left h.1]; left; constructor <;> linarith
  · rw [ite_eq_right (not_lt.2 h.1.le)]; right; constructor <;> linarith

/-- The direction is the same for all edges of a polygon. -/
theorem Net.lft_step (F : W) : c.Lft σ P δ (σ F) ↔ c.Lft σ P δ F := by
  have h0 := hδ.pos
  obtain ⟨E, hE⟩ : ∃ E, E = σ F := ⟨_, rfl⟩
  rw [← hE]
  obtain ⟨T, hT⟩ : ∃ T, T = if c.YW E < c.YB E then δ else -δ := ⟨_, rfl⟩
  have hT' : T = δ ∨ T = -δ := by rw [hT]; split_ifs <;> simp
  have hTn : -T = δ ∨ -T = -δ := by rcases hT' with h | h <;> simp [h]
  have hy : c.YB F = c.YW E := by rw [hE, N.hor]
  have wy : (c.YW E + 2 * δ < c.YB E ∧ T = δ) ∨ (c.YB E + 2 * δ < c.YW E ∧ T = -δ) := by
    rcases N.yw hδ E E with h | h
    · exact absurd h (N.neY E)
    · rcases lt_abs.1 h with h | h
      · right; refine ⟨by linarith, ?_⟩; rw [hT, ite_eq_right (by linarith)]
      · left; refine ⟨by linarith, ?_⟩; rw [hT, ite_eq_left (by linarith)]
  -- the end of `F`
  have hA : c.Lft σ P δ F ↔ (c.X E - T, c.YB F + T) ∈ P := by
    have ho : c.Over σ F (c.X E - c.dd σ δ F) := by
      rw [hE]
      unfold dd
      rcases N.wide hδ F with h | h
      · rw [ite_eq_left h.1]; left; constructor <;> linarith
      · rw [ite_eq_right (not_lt.2 h.1.le)]; right; constructor <;> linarith
    rw [N.lft_iff hδ ho]
    by_cases hDT : c.dd σ δ F = T
    · rw [hDT]
    · have hD : c.dd σ δ F = -T := by
        rcases dd_or (c := c) (σ := σ) δ F with h | h <;> rcases hT' with h' | h' <;>
          rw [h, h'] at hDT ⊢ <;> first | exact absurd rfl hDT | simp
      have hc := N.corner hδ (E := E) (H := F) (p := c.X F) (q := c.YB E) hT' hT' (by rw [hE])
        (by rw [Set.uIcc_comm, hy]) (by
          have : c.dd σ δ F = -T := hD
          unfold dd at this
          rcases N.wide hδ F with h | h
          · rw [ite_eq_left h.1] at this; rw [hE]; nlinarith
          · rw [ite_eq_right (not_lt.2 h.1.le)] at this; rw [hE]; nlinarith) (by
          rw [hy]
          rcases wy with h | h <;> rw [h.2] <;> nlinarith)
      rw [hD, sub_neg_eq_add, ← sub_eq_add_neg]
      exact (hc.1.trans hc.2).symm
  -- the start of `E`
  have hB : c.Lft σ P δ E ↔ (c.X E - T, c.YB E - T) ∈ P := by
    unfold Lft
    by_cases hDT : c.dd σ δ E = -T
    · rw [hDT, ← sub_eq_add_neg, ← sub_eq_add_neg]
    · have hD : c.dd σ δ E = T := by
        rcases dd_or (c := c) (σ := σ) δ E with h | h <;> rcases hT' with h' | h' <;>
          rw [h, h'] at hDT ⊢ <;> simp at hDT ⊢
      have hc := N.corner hδ (E := E) (H := E) (p := c.X (σ E)) (q := c.YW E) hT' hTn
        (Set.uIcc_comm _ _) rfl (by
          have : c.dd σ δ E = T := hD
          unfold dd at this
          rcases N.wide hδ E with h | h
          · rw [ite_eq_left h.1] at this; nlinarith
          · rw [ite_eq_right (not_lt.2 h.1.le)] at this; nlinarith) (by
          rcases wy with h | h <;> rw [h.2] <;> nlinarith)
      rw [hD]
      rw [sub_neg_eq_add, ← sub_eq_add_neg] at hc
      exact (hc.1.trans hc.2).symm
  rw [hA, hB, hy, sub_eq_add_neg]
  refine (N.beside hδ hTn fun u hu => ?_).symm
  rw [Set.mem_uIcc] at hu
  rcases wy with h | h <;> rw [h.2] at hu <;> rcases hu with hu | hu
  · left; constructor <;> linarith
  · linarith
  · linarith
  · right; constructor <;> linarith

/-- The sign with which the horizontal edge `F` counts at the abscissa `x`. -/
noncomputable def sF (c : Pos W) (σ : Equiv.Perm W) (F : W) (x : ℝ) : ℤ :=
  (if c.X F < x then 1 else 0) - (if c.X (σ F) < x then 1 else 0)

open Classical in
/-- **The count of the horizontal edges below a point**, each polygon taken in the direction which
has `P` on the left. -/
theorem Net.count {x : ℝ} (hx : ∀ E, c.X E ≠ x) : ∀ n y, (∀ F, c.YB F ≠ y) →
    (univ.filter fun F => c.YB F < y).card = n →
    ∑ F with c.YB F < y, (if c.Lft σ P δ F then c.sF σ F x else -c.sF σ F x) =
      if (x, y) ∈ P then 1 else 0 := by
  have h0 := hδ.pos
  -- the boundary on the vertical line
  have hbd : ∀ t, (x, t) ∈ frontier P → ∃ F, t = c.YB F ∧ x ∈ Set.uIcc (c.X F) (c.X (σ F)) := by
    intro t ht
    rcases (N.bd _).1 ht with ⟨E, h1, _⟩ | h
    · exact absurd h1.symm (hx E)
    · exact h
  have hs0 : ∀ F, ¬ c.Over σ F x → c.sF σ F x = 0 := by
    intro F h
    unfold Over at h; push Not at h
    unfold sF
    rcases lt_or_gt_of_ne (hx F) with h1 | h1 <;> rcases lt_or_gt_of_ne (hx (σ F)) with h2 | h2
    · simp [h1, h2]
    · exact absurd h2 (not_lt.2 (h.1 h1))
    · exact absurd h1 (not_lt.2 (h.2 h2))
    · simp [not_lt.2 h1.le, not_lt.2 h2.le]
  have hover : ∀ F, x ∈ Set.uIcc (c.X F) (c.X (σ F)) → c.Over σ F x := by
    intro F h
    rw [Set.mem_uIcc] at h
    rcases h with h | h
    · exact .inl ⟨lt_of_le_of_ne h.1 (hx _), lt_of_le_of_ne h.2 (hx _).symm⟩
    · exact .inr ⟨lt_of_le_of_ne h.1 (hx _), lt_of_le_of_ne h.2 (hx _).symm⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hy hn
    by_cases hne : (univ.filter fun F => c.YB F < y).Nonempty
    swap
    · -- nothing below
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, sum_empty]
      obtain ⟨M, hM⟩ := (N.cpt.image continuous_snd).bddBelow
      have h1 : (x, min M y - 1) ∉ P := by
        intro h1
        have := hM ⟨_, h1, rfl⟩
        have h2 := min_le_left M y
        simp only at this; linarith
      have h2 : (x, y) ∈ P ↔ (x, min M y - 1) ∈ P := by
        refine free_v fun t ht hf => ?_
        obtain ⟨F, h2, _⟩ := hbd t hf
        have h3 := min_le_right M y
        have h4 : t ≤ y := by
          rw [Set.mem_uIcc] at ht
          rcases ht with ht | ht <;> linarith [ht.1, ht.2]
        have h5 : F ∈ univ.filter fun F => c.YB F < y := by
          simp only [mem_filter, mem_univ, true_and]
          exact lt_of_le_of_ne (h2 ▸ h4) (hy F)
        rw [hne] at h5; simp at h5
      rw [ite_eq_right (fun h => h1 (h2.1 h))]
    · obtain ⟨F0, h1, h2⟩ := exists_max_image _ c.YB hne
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      have hylt : ∀ F, c.YB F < c.YB F0 - δ ↔ c.YB F < c.YB F0 := by
        intro F
        constructor
        · intro h; linarith
        · intro h
          rcases hδ.y F F0 with h3 | h3
          · linarith
          · rcases lt_abs.1 h3 with h4 | h4 <;> linarith
      have hle : ∀ F, c.YB F < y ↔ c.YB F ≤ c.YB F0 := fun F => ⟨h2 F, fun h => h.trans_lt h1⟩
      -- the point below the highest edge
      have hlow := ih _ (by
        rw [← hn]
        refine card_lt_card ⟨?_, fun h => ?_⟩
        · intro F hF
          simp only [mem_filter, mem_univ, true_and] at hF ⊢
          exact ((hylt F).1 hF).trans h1
        · have := h (mem_filter.2 ⟨mem_univ F0, h1⟩)
          simp only [mem_filter, mem_univ, true_and, hylt, lt_irrefl] at this) (c.YB F0 - δ)
        (fun F h => hδ.not_y (E := F) (F := F0) (.inr rfl) (by rw [h]; ring)) rfl
      simp only [hylt] at hlow
      -- from there to just above it nothing else happens
      have hup : (x, y) ∈ P ↔ (x, c.YB F0 + δ) ∈ P := by
        refine free_v fun t ht hf => ?_
        obtain ⟨F, h3, _⟩ := hbd t hf
        have h4 : c.YB F0 < t := by
          rw [Set.mem_uIcc] at ht
          rcases ht with ht | ht <;> linarith [ht.1, ht.2]
        have h5 : ¬ c.YB F < y := fun h => by have := h2 F h; linarith
        have h6 : t ≤ c.YB F0 + δ := by
          rw [Set.mem_uIcc] at ht
          rcases ht with ht | ht
          · exact ht.2
          · exact absurd (lt_of_le_of_ne (h3 ▸ ht.2) (hy F)) h5
        rcases hδ.y F F0 with h7 | h7
        · linarith
        · rcases lt_abs.1 h7 with h8 | h8 <;> linarith
      have hsum : ∑ F with c.YB F < y, (if c.Lft σ P δ F then c.sF σ F x else -c.sF σ F x) =
          ∑ F with c.YB F < c.YB F0, (if c.Lft σ P δ F then c.sF σ F x else -c.sF σ F x) +
          ∑ F with c.YB F = c.YB F0, (if c.Lft σ P δ F then c.sF σ F x else -c.sF σ F x) := by
        rw [← sum_union]
        · congr 1; ext F
          simp only [mem_filter, mem_univ, true_and, mem_union, hle]
          exact le_iff_lt_or_eq
        · rw [disjoint_filter]; intro F _ h3 h4; exact h3.ne h4
      rw [hsum, hlow]
      by_cases hex : ∃ F, c.YB F = c.YB F0 ∧ c.Over σ F x
      · obtain ⟨F, h3, h4⟩ := hex
        have h5 : ∑ F with c.YB F = c.YB F0, (if c.Lft σ P δ F then c.sF σ F x else -c.sF σ F x) =
            if c.Lft σ P δ F then c.sF σ F x else -c.sF σ F x := by
          refine sum_eq_single F ?_ ?_
          · intro G hG hGF
            have h6 : c.sF σ G x = 0 := hs0 G fun h7 =>
              sep_uIcc (N.dH G F hGF ((mem_filter.1 hG).2.trans h3.symm)) h7.mem h4.mem
            rw [h6]; simp
          · intro h; exact absurd (show F ∈ univ.filter fun F => c.YB F = c.YB F0 by simp [h3]) h
        rw [h5]
        have h6 := N.sides hδ h4 hx
        have h7 := N.lft_iff hδ h4
        rw [h3] at h6 h7
        rcases N.wide hδ F with h8 | h8
        · have e1 : c.dd σ δ F = δ := by unfold dd; rw [ite_eq_left h8.1]
          have e2 : c.sF σ F x = 1 := by
            rcases h4 with h9 | h9
            · unfold sF; simp [h9.1, not_lt.2 h9.2.le]
            · linarith [h9.1, h9.2, h8.1]
          rw [e1] at h7
          rw [e2]
          by_cases h9 : (x, c.YB F0 + δ) ∈ P
          · simp [h7, h9, hup, h6.1 h9]
          · have h10 : (x, c.YB F0 - δ) ∈ P := by_contra fun h => h9 (h6.2 h)
            simp [h7, h9, hup, h10]
        · have e1 : c.dd σ δ F = -δ := by unfold dd; rw [ite_eq_right (not_lt.2 h8.1.le)]
          have e2 : c.sF σ F x = -1 := by
            rcases h4 with h9 | h9
            · linarith [h9.1, h9.2, h8.1]
            · unfold sF; simp [h9.1, not_lt.2 h9.2.le]
          rw [e1, ← sub_eq_add_neg] at h7
          rw [e2]
          by_cases h9 : (x, c.YB F0 + δ) ∈ P
          · simp [h7, h9, hup, h6.1 h9]
          · have h10 : (x, c.YB F0 - δ) ∈ P := by_contra fun h => h9 (h6.2 h)
            simp [h7, h9, hup, h10]
      · push Not at hex
        have h5 : ∑ F with c.YB F = c.YB F0, (if c.Lft σ P δ F then c.sF σ F x else -c.sF σ F x) = 0 := by
          refine sum_eq_zero fun F hF => ?_
          rw [hs0 F (hex F (mem_filter.1 hF).2)]; simp
        have h6 : (x, c.YB F0 - δ) ∈ P ↔ (x, c.YB F0 + δ) ∈ P := by
          refine free_v fun t ht hf => ?_
          obtain ⟨F, h3, h4⟩ := hbd t hf
          rcases hδ.y F F0 with h7 | h7
          · exact hex F h7 (hover F h4)
          · rw [Set.mem_uIcc] at ht
            rcases lt_abs.1 h7 with h8 | h8 <;> rcases ht with ht | ht <;> linarith [ht.1, ht.2]
        rw [h5, add_zero]
        simp only [hup, h6]

end

end Pos
end Rooms
