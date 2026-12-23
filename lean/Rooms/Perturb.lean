module

public import Rooms.Sweep
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Topology.Algebra.Order.Field

/-! # Rooms not in general position

`Raw c σ P`: a room as it is, with the count of the horizontal edges below a point.  Every edge is
moved a little, the vertical ones by `ε * (height of the lower end)`, the horizontal ones by
`ε * (abscissa of the left end)`.  For small `ε > 0` this is a `Layout` (`Raw.layout`). -/

@[expose] public section

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace Rooms

/-- The intervals from `a` to `b` and from `a'` to `b'` are disjoint. -/
def Sep (a b a' b' : ℝ) : Prop := max a b < min a' b' ∨ max a' b' < min a b

namespace Pos
variable {W : Type*} [Fintype W] [DecidableEq W]

open Classical in
/-- A room, not in general position. -/
structure Raw (c : Pos W) (σ : Equiv.Perm W) (P : Set Pt) : Prop where
  hor : ∀ E, c.YW (σ E) = c.YB E
  neX : ∀ E, c.X (σ E) ≠ c.X E
  neY : ∀ E, c.YW E ≠ c.YB E
  dV : ∀ E F, E ≠ F → c.X E = c.X F → Sep (c.YW E) (c.YB E) (c.YW F) (c.YB F)
  dH : ∀ E F, E ≠ F → c.YB E = c.YB F → Sep (c.X E) (c.X (σ E)) (c.X F) (c.X (σ F))
  mem : ∀ x y, (∀ F, c.X F ≠ x) → (∀ F, c.YB F ≠ y) →
    c.cnt σ (univ.filter fun F => c.YB F < y) x = if (x, y) ∈ P then 1 else 0

/-- The moved room. -/
noncomputable def mv (c : Pos W) (σ : Equiv.Perm W) (ε : ℝ) : Pos W where
  X E := c.X E + ε * min (c.YW E) (c.YB E)
  YB E := c.YB E + ε * min (c.X E) (c.X (σ E))
  YW E := c.YB (σ.symm E) + ε * min (c.X (σ.symm E)) (c.X E)

theorem lex_eventually (a b u v : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (a + ε * u < b + ε * v ↔ a < b ∨ (a = b ∧ u < v)) := by
  have hc : ∀ p q : ℝ, Tendsto (fun ε => p + ε * q) (𝓝[>] 0) (𝓝 p) := by
    intro p q
    have : ContinuousAt (fun ε : ℝ => p + ε * q) 0 := by fun_prop
    have h := this.tendsto
    simp only [zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy a b with h | h | h
  · filter_upwards [(hc a u).eventually_lt (hc b v) h] with ε h1
    simp [h1, h]
  · subst h
    filter_upwards [self_mem_nhdsWithin] with ε h1
    have h1 : 0 < ε := h1
    simp only [lt_irrefl, false_or, true_and, add_lt_add_iff_left]
    exact mul_lt_mul_iff_right₀ h1
  · filter_upwards [(hc b v).eventually_lt (hc a u) h] with ε h1
    simp [not_lt.2 h1.le, not_lt.2 h.le, h.ne']

variable {c : Pos W} {σ : Equiv.Perm W} {P : Set Pt}

/-- A real number between two finite sets that avoids a third one. -/
theorem exists_gap (lo hi Y : Finset ℝ) (h : ∀ a ∈ lo, ∀ b ∈ hi, a < b) :
    ∃ m, (∀ a ∈ lo, a < m) ∧ (∀ b ∈ hi, m < b) ∧ m ∉ Y := by
  obtain ⟨m, h1, h2⟩ := Order.exists_between_finsets lo hi h
  obtain ⟨m', h3, h4⟩ := Order.exists_between_finsets {m} (hi ∪ Y.filter fun y => m < y) (by
    intro a ha b hb
    rw [mem_singleton] at ha; subst ha
    rcases mem_union.1 hb with hb | hb
    · exact h2 b hb
    · exact (mem_filter.1 hb).2)
  have h5 := h3 m (mem_singleton_self m)
  refine ⟨m', fun a ha => (h1 a ha).trans h5, fun b hb => h4 b (mem_union_left _ hb), fun h => ?_⟩
  exact lt_irrefl _ (h4 m' (mem_union_right _ (mem_filter.2 ⟨h, h5⟩)))

open Classical in
/-- A vertical line that may change the side of the walls with the same abscissa `a` once: the
count is still 0 or 1. -/
theorem Raw.count01 (h : Raw c σ P) (L : W → Prop)
    (dn : ∀ F G, L G → (c.X F < c.X G ∨ (c.X F = c.X G ∧
      min (c.YW F) (c.YB F) < min (c.YW G) (c.YB G))) → L F) {y : ℝ} (hy : ∀ F, c.YB F ≠ y) :
    ∑ F with c.YB F < y, ((if L F then (1 : ℤ) else 0) - (if L (σ F) then 1 else 0)) = 0 ∨
    ∑ F with c.YB F < y, ((if L F then (1 : ℤ) else 0) - (if L (σ F) then 1 else 0)) = 1 := by
  have m01 : ∀ x y, (if (x, y) ∈ P then (1 : ℤ) else 0) = 0 ∨ (if (x, y) ∈ P then (1 : ℤ) else 0) = 1 := by
    intro x y; split_ifs <;> simp
  by_cases hb : ∃ F1 F2, L F1 ∧ ¬ L F2 ∧ c.X F1 = c.X F2
  swap
  · -- a straight line
    push Not at hb
    obtain ⟨x, h1, h2⟩ := Order.exists_between_finsets ((univ.filter L).image c.X)
      ((univ.filter fun F => ¬ L F).image c.X) (by
        intro a ha b hb'
        obtain ⟨F, hF, rfl⟩ := mem_image.1 ha
        obtain ⟨G, hG, rfl⟩ := mem_image.1 hb'
        simp only [mem_filter, mem_univ, true_and] at hF hG
        rcases lt_trichotomy (c.X F) (c.X G) with h3 | h3 | h3
        · exact h3
        · exact absurd h3 (hb F G hF hG)
        · exact absurd (dn G F hF (.inl h3)) hG)
    have hL : ∀ F, L F ↔ c.X F < x := by
      intro F
      constructor
      · intro h3; exact h1 _ (mem_image_of_mem _ (by simp [h3]))
      · intro h3; by_contra h4
        exact lt_asymm h3 (h2 _ (mem_image_of_mem _ (by simp [h4])))
    have hx : ∀ F, c.X F ≠ x := by
      intro F e
      by_cases h3 : L F
      · exact absurd ((hL F).1 h3) (by rw [e]; exact lt_irrefl _)
      · have := h2 _ (mem_image_of_mem c.X (mem_filter.2 ⟨mem_univ F, h3⟩))
        rw [e] at this; exact lt_irrefl _ this
    simp only [hL]
    have := h.mem x y hx hy
    unfold cnt at this
    rw [this]; exact m01 _ _
  · obtain ⟨F1, F2, hF1, hF2, h12⟩ := hb
    obtain ⟨a, ha⟩ : ∃ a, a = c.X F1 := ⟨_, rfl⟩
    rw [← ha] at h12
    have hlt : ∀ F, c.X F < a → L F := fun F h1 => dn F F1 hF1 (.inl (ha ▸ h1))
    have hgt : ∀ F, a < c.X F → ¬ L F := fun F h1 h2 => hF2 (dn F2 F h2 (.inl (h12 ▸ h1)))
    obtain ⟨z, z1, z2, z3⟩ := exists_gap
      ((univ.filter fun F => c.X F = a ∧ L F).image fun F => max (c.YW F) (c.YB F))
      ((univ.filter fun F => c.X F = a ∧ ¬ L F).image fun F => min (c.YW F) (c.YB F))
      (univ.image c.YB) (by
        intro u hu v hv
        obtain ⟨F, hF, rfl⟩ := mem_image.1 hu
        obtain ⟨G, hG, rfl⟩ := mem_image.1 hv
        simp only [mem_filter, mem_univ, true_and] at hF hG
        rcases h.dV F G (by rintro rfl; exact hG.2 hF.2) (hF.1.trans hG.1.symm) with h3 | h3
        · exact h3
        · exact absurd (dn G F hF.2 (.inr ⟨hG.1.trans hF.1.symm, lt_of_le_of_lt min_le_max h3⟩)) hG.2)
    have zlo : ∀ F, c.X F = a → L F → max (c.YW F) (c.YB F) < z := fun F h1 h2 =>
      z1 _ (mem_image_of_mem _ (by simp [h1, h2]))
    have zhi : ∀ F, c.X F = a → ¬ L F → z < min (c.YW F) (c.YB F) := fun F h1 h2 =>
      z2 _ (mem_image_of_mem _ (by simp [h1, h2]))
    have hz : ∀ F, c.YB F ≠ z := fun F e => z3 (e ▸ mem_image_of_mem _ (mem_univ F))
    obtain ⟨p, p1, p2⟩ := c.exists_right a
    obtain ⟨q, q1, q2⟩ := c.exists_left a
    have hp : ∀ F, c.X F ≠ p := by
      intro F e
      rcases lt_or_ge a (c.X F) with h3 | h3
      · exact absurd (p2 F h3) (by rw [e]; exact lt_irrefl _)
      · linarith
    have hq : ∀ F, c.X F ≠ q := by
      intro F e
      rcases lt_or_ge (c.X F) a with h3 | h3
      · exact absurd (q2 F h3) (by rw [e]; exact lt_irrefl _)
      · linarith
    -- at a wall end below `z` the line is at `p`, above `z` it is at `q`
    have lowp : ∀ F, (c.YW F < z ∨ c.YB F < z) → (L F ↔ c.X F < p) := by
      intro F h1
      rcases lt_trichotomy (c.X F) a with h2 | h2 | h2
      · simp [hlt F h2, h2.trans p1]
      · have : L F := by
          by_contra h3
          have := zhi F h2 h3
          rcases h1 with h1 | h1
          · exact lt_asymm h1 (this.trans_le (min_le_left _ _))
          · exact lt_asymm h1 (this.trans_le (min_le_right _ _))
        simp [this, h2, p1]
      · simp [hgt F h2, (p2 F h2).le]
    have highq : ∀ F, (z < c.YW F ∨ z < c.YB F) → (L F ↔ c.X F < q) := by
      intro F h1
      rcases lt_trichotomy (c.X F) a with h2 | h2 | h2
      · simp [hlt F h2, q2 F h2]
      · have : ¬ L F := by
          intro h3
          have := zlo F h2 h3
          rcases h1 with h1 | h1
          · exact lt_asymm h1 ((le_max_left _ _).trans_lt this)
          · exact lt_asymm h1 ((le_max_right _ _).trans_lt this)
        simp [this, h2, q1.le]
      · simp [hgt F h2, (q1.trans h2).le]
    have sump : ∀ t, t ≤ z → ∑ F with c.YB F < t, ((if L F then (1 : ℤ) else 0) -
        (if L (σ F) then 1 else 0)) = c.cnt σ (univ.filter fun F => c.YB F < t) p := by
      intro t ht
      unfold cnt
      refine sum_congr rfl fun F hF => ?_
      have hF : c.YB F < t := (mem_filter.1 hF).2
      simp only [lowp F (.inr (hF.trans_le ht)), lowp (σ F) (.inl (by rw [h.hor]; exact hF.trans_le ht))]
    rcases lt_or_ge z y with h1 | h1
    swap
    · rw [sump y h1, h.mem p y hp hy]; exact m01 _ _
    -- the two lines have the same count below `z`
    have hpq : c.cnt σ (univ.filter fun F => c.YB F < z) p =
        c.cnt σ (univ.filter fun F => c.YB F < z) q := by
      have e1 : ∀ F, (if c.X F < p then (1 : ℤ) else 0) = (if c.X F < q then 1 else 0) +
          if c.X F = a then 1 else 0 := by
        intro F
        rcases lt_trichotomy (c.X F) a with h2 | h2 | h2
        · simp [h2.trans p1, q2 F h2, h2.ne]
        · simp [h2, p1, q1.le]
        · simp [not_lt.2 (p2 F h2).le, not_lt.2 (q1.trans h2).le, h2.ne']
      unfold cnt
      simp only [e1]
      rw [← sub_eq_zero, ← sum_sub_distrib]
      have e2 : ∑ F with c.YB F < z, (((if c.X F < q then (1 : ℤ) else 0) + (if c.X F = a then 1 else 0) -
          ((if c.X (σ F) < q then 1 else 0) + if c.X (σ F) = a then 1 else 0)) -
          ((if c.X F < q then 1 else 0) - if c.X (σ F) < q then 1 else 0)) =
          ∑ F, (if c.YB F < z ∧ c.X F = a then (1 : ℤ) else 0) -
          ∑ F, (if c.YB F < z ∧ c.X (σ F) = a then 1 else 0) := by
        rw [← sum_sub_distrib, sum_filter]
        refine sum_congr rfl fun F _ => ?_
        by_cases h2 : c.YB F < z
        · simp only [h2, ite_true, true_and]; ring
        · simp [h2]
      rw [e2, sub_eq_zero]
      have e3 : ∑ F, (if c.YB F < z ∧ c.X (σ F) = a then (1 : ℤ) else 0) =
          ∑ F, (if c.YW F < z ∧ c.X F = a then 1 else 0) := by
        rw [← Equiv.sum_comp σ fun F => if c.YW F < z ∧ c.X F = a then (1 : ℤ) else 0]
        exact sum_congr rfl fun F _ => by rw [h.hor]
      rw [e3]
      refine sum_congr rfl fun F _ => ?_
      by_cases h2 : c.X F = a
      · by_cases h3 : L F
        · have := zlo F h2 h3
          simp [h2, (le_max_left _ _).trans_lt this, (le_max_right _ _).trans_lt this]
        · have := zhi F h2 h3
          simp [h2, not_lt.2 (this.trans_le (min_le_left _ _)).le,
            not_lt.2 (this.trans_le (min_le_right _ _)).le]
      · simp [h2]
    have split : ∀ g : W → ℤ, ∑ F with c.YB F < y, g F =
        ∑ F with c.YB F < z, g F + ∑ F with z < c.YB F ∧ c.YB F < y, g F := by
      intro g
      rw [← sum_union]
      · congr 1; ext F; simp only [mem_filter, mem_univ, true_and, mem_union]
        constructor
        · intro h2
          rcases lt_or_gt_of_ne (hz F) with h3 | h3
          · exact .inl h3
          · exact .inr ⟨h3, h2⟩
        · rintro (h2 | h2)
          · exact h2.trans h1
          · exact h2.2
      · rw [disjoint_filter]; intro F _ h2 h3; exact lt_asymm h2 h3.1
    have e4 : ∑ F with c.YB F < y, ((if L F then (1 : ℤ) else 0) - (if L (σ F) then 1 else 0)) =
        c.cnt σ (univ.filter fun F => c.YB F < y) q := by
      rw [split, sump z le_rfl, hpq]
      unfold cnt
      rw [split fun E => (if c.X E < q then (1 : ℤ) else 0) - if c.X (σ E) < q then 1 else 0]
      congr 1
      refine sum_congr rfl fun F hF => ?_
      have hF := (mem_filter.1 hF).2.1
      simp only [highq F (.inr hF), highq (σ F) (.inl (by rw [h.hor]; exact hF))]
    rw [e4, h.mem q y hq hy]; exact m01 _ _

open Classical in
/-- **General position.** -/
theorem Raw.layout (h : Raw c σ P) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (c.mv σ ε).Layout σ := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ E F : W, ((c.mv σ ε).X E < (c.mv σ ε).X F ↔
      c.X E < c.X F ∨ (c.X E = c.X F ∧ min (c.YW E) (c.YB E) < min (c.YW F) (c.YB F))) := by
    rw [eventually_all]; intro E
    rw [eventually_all]; intro F
    exact lex_eventually _ _ _ _
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ E F : W, ((c.mv σ ε).YB E < (c.mv σ ε).YB F ↔
      c.YB E < c.YB F ∨ (c.YB E = c.YB F ∧ min (c.X E) (c.X (σ E)) < min (c.X F) (c.X (σ F)))) := by
    rw [eventually_all]; intro E
    rw [eventually_all]; intro F
    exact lex_eventually _ _ _ _
  filter_upwards [h1, h2] with ε hX hY
  have sepmin : ∀ {a b a' b' : ℝ}, Sep a b a' b' → min a b ≠ min a' b' := by
    intro a b a' b' h3 e
    rcases h3 with h3 | h3
    · exact absurd (lt_of_le_of_lt min_le_max h3) (by rw [e]; exact lt_irrefl _)
    · exact absurd (lt_of_le_of_lt min_le_max h3) (by rw [e]; exact lt_irrefl _)
  have key : ∀ E x, (∀ F, (c.mv σ ε).X F ≠ x) →
      (((c.mv σ ε).X E < x ∧ x < (c.mv σ ε).X (σ E)) ∨ ((c.mv σ ε).X (σ E) < x ∧ x < (c.mv σ ε).X E)) →
      (c.mv σ ε).cnt σ (univ.filter fun F => (c.mv σ ε).YB F < (c.mv σ ε).YB E) x =
        if (c.mv σ ε).X E < x then 0 else 1 := by
    intro E x hx hE
    let L : W → Prop := fun F => (c.mv σ ε).X F < x
    have dn : ∀ F G, L G → (c.X F < c.X G ∨ (c.X F = c.X G ∧
        min (c.YW F) (c.YB F) < min (c.YW G) (c.YB G))) → L F :=
      fun F G h3 h4 => ((hX F G).2 h4).trans h3
    -- the other edges at the same height do not lie over `x`
    have hother : ∀ F, F ≠ E → c.YB F = c.YB E → (L F ↔ L (σ F)) := by
      intro F h3 h4
      have a1 : ∀ A B, c.X A < c.X B → L B → L A := fun A B h5 h6 => dn A B h6 (.inl h5)
      rcases h.dH F E h3 h4 with h5 | h5
      · have b1 := (le_max_left _ _).trans_lt (h5.trans_le (min_le_left _ _))
        have b2 := (le_max_right _ _).trans_lt (h5.trans_le (min_le_left _ _))
        have b3 := (le_max_left _ _).trans_lt (h5.trans_le (min_le_right _ _))
        have b4 := (le_max_right _ _).trans_lt (h5.trans_le (min_le_right _ _))
        rcases hE with hE | hE
        · simp [a1 _ _ b1 hE.1, a1 _ _ b2 hE.1]
        · simp [a1 _ _ b3 hE.1, a1 _ _ b4 hE.1]
      · have b1 := (le_max_left _ _).trans_lt (h5.trans_le (min_le_left _ _))
        have b2 := (le_max_right _ _).trans_lt (h5.trans_le (min_le_left _ _))
        have b3 := (le_max_left _ _).trans_lt (h5.trans_le (min_le_right _ _))
        have b4 := (le_max_right _ _).trans_lt (h5.trans_le (min_le_right _ _))
        rcases hE with hE | hE
        · have e1 : ¬ L F := fun h6 => lt_asymm hE.2 (a1 _ _ b2 h6)
          have e2 : ¬ L (σ F) := fun h6 => lt_asymm hE.2 (a1 _ _ b4 h6)
          simp [e1, e2]
        · have e1 : ¬ L F := fun h6 => lt_asymm hE.2 (a1 _ _ b1 h6)
          have e2 : ¬ L (σ F) := fun h6 => lt_asymm hE.2 (a1 _ _ b3 h6)
          simp [e1, e2]
    let s : W → ℤ := fun F => (if L F then (1 : ℤ) else 0) - (if L (σ F) then 1 else 0)
    have hs : ∀ F, F ≠ E → c.YB F = c.YB E → s F = 0 := fun F h3 h4 => by
      simp only [s, hother F h3 h4, sub_self]
    have e1 : (c.mv σ ε).cnt σ (univ.filter fun F => (c.mv σ ε).YB F < (c.mv σ ε).YB E) x =
        ∑ F with c.YB F < c.YB E, s F := by
      unfold cnt
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun F _ => ?_
      by_cases h3 : c.YB F < c.YB E
      · rw [ite_eq_left ((hY F E).2 (.inl h3)), ite_eq_left h3]
      · rw [ite_eq_right h3]
        by_cases h4 : (c.mv σ ε).YB F < (c.mv σ ε).YB E
        · rw [ite_eq_left h4]
          have h5 := ((hY F E).1 h4).resolve_left h3
          exact hs F (by rintro rfl; exact lt_irrefl _ h4) h5.1
        · rw [ite_eq_right h4]
    obtain ⟨y, y1, y2, y3⟩ := exists_gap (univ.image c.YB |>.filter fun t => t < c.YB E) {c.YB E}
      (univ.image c.YB) (by simp)
    obtain ⟨y', y1', y2', y3'⟩ := exists_gap {c.YB E} (univ.image c.YB |>.filter fun t => c.YB E < t)
      (univ.image c.YB) (by simp)
    have hy : ∀ F, c.YB F ≠ y := fun F e => y3 (e ▸ mem_image_of_mem _ (mem_univ F))
    have hy' : ∀ F, c.YB F ≠ y' := fun F e => y3' (e ▸ mem_image_of_mem _ (mem_univ F))
    have y2 := y2 _ (mem_singleton_self _)
    have y1' := y1' _ (mem_singleton_self _)
    have f1 : ∀ F, c.YB F < y ↔ c.YB F < c.YB E := fun F =>
      ⟨fun h3 => h3.trans y2, fun h3 => y1 _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ F), h3⟩)⟩
    have f2 : ∀ F, c.YB F < y' ↔ c.YB F < c.YB E ∨ c.YB F = c.YB E := by
      intro F
      constructor
      · intro h3
        by_contra h4
        push Not at h4
        have := y2' _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ F), lt_of_le_of_ne h4.1 h4.2.symm⟩)
        exact lt_asymm this h3
      · rintro (h3 | h3)
        · exact h3.trans y1'
        · rw [h3]; exact y1'
    have g1 := h.count01 L dn hy
    have g2 := h.count01 L dn hy'
    have e2 : ∑ F with c.YB F < y', s F = ∑ F with c.YB F < c.YB E, s F + s E := by
      have : ∑ F, (if F = E then s F else 0) = s E := by simp
      rw [← this, sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun F _ => ?_
      by_cases h3 : F = E
      · subst h3; simp [y1']
      · by_cases h4 : c.YB F = c.YB E
        · simp [hs F h3 h4]
        · simp only [f2, h4, or_false, h3, ite_false, add_zero]
    change ∑ F with c.YB F < y, s F = 0 ∨ ∑ F with c.YB F < y, s F = 1 at g1
    change ∑ F with c.YB F < y', s F = 0 ∨ ∑ F with c.YB F < y', s F = 1 at g2
    simp only [f1] at g1
    rw [e2] at g2
    rw [e1]
    rcases hE with hE | hE
    · have : s E = 1 := by simp only [s, L, hE.1, not_lt.2 hE.2.le, ite_true, ite_false]; norm_num
      rw [ite_eq_left hE.1]; omega
    · have : s E = -1 := by simp only [s, L, hE.1, not_lt.2 hE.2.le, ite_true, ite_false]; norm_num
      rw [ite_eq_right (not_lt.2 hE.2.le)]; omega
  constructor
  · intro E F e
    by_contra h3
    rcases lt_trichotomy (c.X E) (c.X F) with h4 | h4 | h4
    · exact ((hX E F).2 (.inl h4)).ne e
    · rcases lt_or_gt_of_ne (sepmin (h.dV E F h3 h4)) with h5 | h5
      · exact ((hX E F).2 (.inr ⟨h4, h5⟩)).ne e
      · exact ((hX F E).2 (.inr ⟨h4.symm, h5⟩)).ne e.symm
    · exact ((hX F E).2 (.inl h4)).ne e.symm
  · intro E F e
    by_contra h3
    rcases lt_trichotomy (c.YB E) (c.YB F) with h4 | h4 | h4
    · exact ((hY E F).2 (.inl h4)).ne e
    · rcases lt_or_gt_of_ne (sepmin (h.dH E F h3 h4)) with h5 | h5
      · exact ((hY E F).2 (.inr ⟨h4, h5⟩)).ne e
      · exact ((hY F E).2 (.inr ⟨h4.symm, h5⟩)).ne e.symm
    · exact ((hY F E).2 (.inl h4)).ne e.symm
  · intro E
    simp only [mv, Equiv.symm_apply_apply]
  · exact fun E e => h.neX E (by rw [e])
  · intro E x hx h3 h4
    rw [key E x hx (.inl ⟨h3, h4⟩), ite_eq_left h3]
  · intro E x hx h3 h4
    rw [key E x hx (.inr ⟨h3, h4⟩), ite_eq_right (not_lt.2 h4.le)]

end Pos
end Rooms
