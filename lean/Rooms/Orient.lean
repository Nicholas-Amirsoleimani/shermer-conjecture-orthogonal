module

public import Rooms.Net

/-! # Every polygon in the direction that has the region on its left -/

@[expose] public section

open Finset RightAngle

set_option linter.unusedSectionVars false

noncomputable section

namespace Rooms

theorem Sep.swap1 {a b a' b' : ℝ} (h : Sep a b a' b') : Sep b a a' b' := by
  unfold Sep at *; rwa [max_comm b a, min_comm b a]
theorem Sep.swap2 {a b a' b' : ℝ} (h : Sep a b a' b') : Sep a b b' a' := by
  unfold Sep at *; rwa [max_comm b' a', min_comm b' a']

namespace Pos
variable {W : Type*} [Fintype W] [DecidableEq W] {c : Pos W} {σ : Equiv.Perm W} {P : Set Pt}

open Classical in
/-- The polygons that do not satisfy `d` are turned round. -/
def rev (c : Pos W) (d : W → Prop) : Pos W where
  X := c.X
  YW E := if d E then c.YW E else c.YB E
  YB E := if d E then c.YB E else c.YW E

open Classical in
/-- The permutation after some polygons have been turned round. -/
def revP (σ : Equiv.Perm W) (d : W → Prop) (hd : ∀ E, d (σ E) ↔ d E) : Equiv.Perm W where
  toFun E := if d E then σ E else σ.symm E
  invFun E := if d E then σ.symm E else σ E
  left_inv E := by
    have h : d (σ.symm E) ↔ d E := by have := hd (σ.symm E); rw [Equiv.apply_symm_apply] at this; exact this.symm
    by_cases h1 : d E <;> simp [h1, hd, h]
  right_inv E := by
    have h : d (σ.symm E) ↔ d E := by have := hd (σ.symm E); rw [Equiv.apply_symm_apply] at this; exact this.symm
    by_cases h1 : d E <;> simp [h1, hd, h]

variable {d : W → Prop} (hd : ∀ E, d (σ E) ↔ d E)

theorem d_symm {σ : Equiv.Perm W} (hd : ∀ E, d (σ E) ↔ d E) (E : W) : d (σ.symm E) ↔ d E := by
  have := hd (σ.symm E); rw [Equiv.apply_symm_apply] at this; exact this.symm

theorem revP_pos {E : W} (h : d E) : revP σ d hd E = σ E := by simp [revP, h]
theorem revP_neg {E : W} (h : ¬ d E) : revP σ d hd E = σ.symm E := by simp [revP, h]

theorem Net.symm_hor (N : Net c σ P) (E : W) : c.YB (σ.symm E) = c.YW E := by
  have := N.hor (σ.symm E); rw [Equiv.apply_symm_apply] at this; exact this.symm

open Classical in
theorem Net.raw_of (N : Net c σ P) (hd : ∀ E, d (σ E) ↔ d E)
    (hcount : ∀ {x : ℝ}, (∀ E, c.X E ≠ x) → ∀ y, (∀ F, c.YB F ≠ y) →
      ∑ F with c.YB F < y, (if d F then c.sF σ F x else -c.sF σ F x) = if (x, y) ∈ P then 1 else 0) :
    Raw (c.rev d) (revP σ d hd) P := by
  have hs := d_symm hd
  -- the horizontal edge which starts at the black end of `E` in the new direction
  let e : W → W := fun E => if d E then E else σ.symm E
  have he : ∀ E, (c.rev d).YB E = c.YB (e E) := by
    intro E
    by_cases h : d E
    · simp [rev, e, h]
    · simp [rev, e, h, N.symm_hor]
  have hesep : ∀ E, d (e E) ↔ d E := by
    intro E; by_cases h : d E <;> simp [e, h, hs]
  have heinj : ∀ E F, e E = e F → E = F := by
    intro E F h
    have h1 : d E ↔ d F := by rw [← hesep E, ← hesep F, h]
    by_cases h2 : d E
    · simpa [e, h2, h1.1 h2] using h
    · have h3 : ¬ d F := fun h3 => h2 (h1.2 h3)
      simpa [e, h2, h3] using h
  constructor
  · intro E
    by_cases h : d E
    · rw [revP_pos hd h]; simp [rev, h, hd, N.hor]
    · rw [revP_neg hd h]; simp [rev, h, hs, N.symm_hor]
  · intro E
    by_cases h : d E
    · rw [revP_pos hd h]; exact N.neX E
    · rw [revP_neg hd h]
      have := N.neX (σ.symm E); rw [Equiv.apply_symm_apply] at this; exact this.symm
  · intro E
    by_cases h : d E
    · simpa [rev, h] using N.neY E
    · simpa [rev, h] using (N.neY E).symm
  · intro E F h1 h2
    have := N.dV E F h1 h2
    by_cases h : d E <;> by_cases h' : d F <;> simp only [rev, h, h', ite_true, ite_false]
    · exact this
    · exact this.swap2
    · exact this.swap1
    · exact this.swap1.swap2
  · intro E F h1 h2
    rw [he, he] at h2
    have := N.dH (e E) (e F) (fun h => h1 (heinj _ _ h)) h2
    change Sep (c.X E) (c.X _) (c.X F) (c.X _)
    by_cases h : d E <;> by_cases h' : d F
    · rw [revP_pos hd h, revP_pos hd h']; simpa [e, h, h'] using this
    · rw [revP_pos hd h, revP_neg hd h']
      simp only [e, h, h', ite_true, ite_false, Equiv.apply_symm_apply] at this
      exact this.swap2
    · rw [revP_neg hd h, revP_pos hd h']
      simp only [e, h, h', ite_true, ite_false, Equiv.apply_symm_apply] at this
      exact this.swap1
    · rw [revP_neg hd h, revP_neg hd h']
      simp only [e, h, h', ite_false, Equiv.apply_symm_apply] at this
      exact this.swap1.swap2
  · intro x y hx hy
    have hy' : ∀ F, c.YB F ≠ y := by
      intro F
      by_cases h : d F
      · have := hy F; rwa [he, show e F = F by simp [e, h]] at this
      · have := hy (σ F)
        rwa [he, show e (σ F) = F by simp [e, hd, h]] at this
    rw [← hcount hx y hy', cnt, sum_filter, sum_filter]
    have e1 : ∀ F, (if (c.rev d).YB F < y then ((if (c.rev d).X F < x then (1 : ℤ) else 0) -
        (if (c.rev d).X (revP σ d hd F) < x then 1 else 0)) else 0) =
        (if d F then (if c.YB F < y then c.sF σ F x else 0) else 0) +
        (fun G => if d G then 0 else if c.YB (σ.symm G) < y then -c.sF σ (σ.symm G) x else 0) F := by
      intro F
      by_cases h : d F
      · rw [he, show e F = F by simp [e, h], revP_pos hd h]
        simp only [h, ite_true, add_zero]; rfl
      · rw [he, show e F = σ.symm F by simp [e, h], revP_neg hd h]
        simp only [h, ite_false, zero_add, sF, Equiv.apply_symm_apply, neg_sub]; rfl
    rw [sum_congr rfl fun F _ => e1 F, sum_add_distrib, ← Equiv.sum_comp σ (fun G => if d G then 0
      else if c.YB (σ.symm G) < y then -c.sF σ (σ.symm G) x else 0), ← sum_add_distrib]
    refine sum_congr rfl fun F _ => ?_
    by_cases h : d F <;> by_cases h' : c.YB F < y <;> simp [h, h', hd]

theorem Net.raw (N : Net c σ P) {δ : ℝ} (hδ : c.Small δ) :
    Raw (c.rev (c.Lft σ P δ)) (revP σ (c.Lft σ P δ) (N.lft_step hδ)) P :=
  N.raw_of _ fun hx y hy => N.count hδ hx _ y hy rfl

/-- **Guards for the region bounded by a net of walls.** -/
theorem Net.guards (T3 : Theorem3Statement) [Nonempty W] (N : Net c σ P) {T : Type*} [Fintype T]
    {lam : W → T} (l0 : Function.Surjective lam) (l1 : ∀ E, lam (σ E) = lam E)
    (l2 : ∀ E F, lam E = lam F → ∀ p : W → Prop, (∀ x, p (σ x) ↔ p x) → (p E ↔ p F)) :
    ∃ G : Finset Pt, (∀ g ∈ G, ∃ E, g = c.b E ∨ g = c.w E) ∧
      4 * G.card + 1 ≤ 2 * Fintype.card W + Fintype.card T ∧
      ∀ x ∈ P, ∃ v ∈ G, segment ℝ v x ⊆ P := by
  classical
  obtain ⟨δ, hδ⟩ := c.exists_small
  have hd := N.lft_step hδ
  have hR := N.raw hδ
  obtain ⟨G, h1, h2⟩ := hR.guards T3 N.reg l0 (by
      intro E
      by_cases h : c.Lft σ P δ E
      · rw [revP_pos _ h, l1]
      · rw [revP_neg _ h]
        have := l1 (σ.symm E); rw [Equiv.apply_symm_apply] at this; exact this.symm) (by
      intro E F hEF p hp
      -- extend `p` from the polygon to all walls
      have hdc : ∀ x, lam x = lam E → (c.Lft σ P δ x ↔ c.Lft σ P δ E) := by
        intro x hx
        have := l2 x E hx (c.Lft σ P δ) hd
        exact this
      have key := l2 E F hEF (fun x => if lam x = lam E then p x else True) (fun x => by
        simp only [l1]
        by_cases hx : lam x = lam E
        · simp only [hx, ite_true]
          by_cases h : c.Lft σ P δ x
          · have := hp x; rwa [revP_pos _ h] at this
          · have h' : ¬ c.Lft σ P δ (σ x) := by rwa [hd]
            have := hp (σ x)
            rw [revP_neg _ h', Equiv.symm_apply_apply] at this; exact this.symm
        · simp [hx])
      simpa [hEF.symm] using key)
  refine ⟨G.image (c.rev (c.Lft σ P δ)).pc, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨v, _, rfl⟩ := mem_image.1 hg
    rcases v with E | E
    · refine ⟨E, ?_⟩
      by_cases h : c.Lft σ P δ E
      · left; simp [pc, b, rev, h]
      · right; simp [pc, b, w, rev, h]
    · refine ⟨E, ?_⟩
      by_cases h : c.Lft σ P δ E
      · right; simp [pc, w, rev, h]
      · left; simp [pc, b, w, rev, h]
  · have := card_image_le (s := G) (f := (c.rev (c.Lft σ P δ)).pc)
    omega
  · intro x hx
    obtain ⟨v, h3, h4⟩ := h2 x hx
    exact ⟨_, mem_image_of_mem _ h3, h4⟩

end Pos
end Rooms
