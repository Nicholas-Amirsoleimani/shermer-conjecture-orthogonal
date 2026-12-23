module

public import Rooms.Sweep
public import Rooms.Model

/-! # Turning numbers

`kap E`: the turning (in units of 90 degrees, left positive) at the two ends of the horizontal edge
`E`.  Sum of `kap` over one polygon = 4 if its highest edge is a ceiling, otherwise -4
(`Layout.turning`).  Proof by a sweep from below: below the line the polygon consists of arcs
`(σ E, ρ E)`; an arc that begins at the abscissa `a` and ends at `b` has turned by 2 if `a < b` and
by -2 if `b < a`, and the arcs do not cross. -/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace Rooms

/-- the sign of `b - a` -/
noncomputable def sg (a b : ℝ) : ℤ := if a < b then 1 else -1
/-- `a < b`, as a number -/
noncomputable def lt1 (a b : ℝ) : ℤ := if a < b then 1 else 0

/-- arcs from `f` to `g` and from `f'` to `g'` do not cross -/
def NC (f g f' g' : ℝ) : Prop := (2 : ℤ) ∣ lt1 f f' + lt1 f g' + lt1 g f' + lt1 g g'

theorem sg_join {f a b g : ℝ} (hfa : f ≠ a) (hbg : b ≠ g) (hfg : f ≠ g) (hab : a ≠ b) (hag : a ≠ g)
    (h1 : f < a ↔ f < b) (h2 : g < a ↔ g < b)
    (hn : NC f a b g) : 2 * sg f a - 2 * sg a b + 2 * sg b g = 2 * sg f g := by
  unfold NC lt1 at hn
  unfold sg
  rcases lt_or_gt_of_ne hfa with p1 | p1 <;> rcases lt_or_gt_of_ne hbg with p2 | p2 <;>
    rcases lt_or_gt_of_ne hfg with p3 | p3 <;> rcases lt_or_gt_of_ne hab with p4 | p4 <;>
    rcases lt_or_gt_of_ne hag with p6 | p6 <;> by_cases p5 : f < b <;> by_cases p8 : g < b <;>
    simp only [p1, p2, p3, p4, p5, p6, p8, not_lt.2 p1.le, not_lt.2 p2.le, not_lt.2 p3.le,
      not_lt.2 p4.le, not_lt.2 p6.le, ite_true, ite_false, iff_true, iff_false, not_true,
      not_false_eq_true] at hn h1 h2 ⊢ <;> first | rfl | (exfalso; linarith) |
      (exfalso; revert hn; norm_num; done)

theorem sg_symm {a b : ℝ} (h : a ≠ b) : sg b a = - sg a b := by
  unfold sg
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, not_lt.2 h.le]

namespace Pos
variable {W : Type*} [Fintype W] [DecidableEq W] {c : Pos W}

variable (c) in
/-- The turning at the two ends of the horizontal edge `E`, in units of 90 degrees. -/
noncomputable def kap (σ : Equiv.Perm W) (E : W) : ℤ :=
  2 - 2 * ((c.rB σ E : ℤ) + (c.rW σ (σ E) : ℤ))

/-- No wall that crosses the height of the horizontal edge `E` lies over `E`. -/
theorem Layout.nobody {σ : Equiv.Perm W} (h : c.Layout σ) {E A : W}
    (hA : (c.YB A < c.YB E) ↔ ¬ (c.YB (σ.symm A) < c.YB E)) (h1 : A ≠ E) (h2 : A ≠ σ E) :
    (c.X A < c.X E ↔ c.X A < c.X (σ E)) ∧ (c.X E < c.X A ↔ c.X (σ E) < c.X A) := by
  have e1 := h.injX.ne h1
  have e2 := h.injX.ne h2
  have e3 := h.injX.ne (h.ne E)
  obtain ⟨x, hx, hx'⟩ := c.exists_left (c.X A)
  obtain ⟨y, hy, hy'⟩ := c.exists_right (c.X A)
  -- the jump of the count at the wall `A`
  have key : c.cnt σ (univ.filter fun F => c.YB F < c.YB E) x ≠
      c.cnt σ (univ.filter fun F => c.YB F < c.YB E) y := by
    have hjump : ∀ F, (if c.X F < y then (1 : ℤ) else 0) =
        (if c.X F < x then 1 else 0) + if F = A then 1 else 0 := by
      intro F
      by_cases hF : F = A
      · subst hF; simp [hy, not_lt.2 hx.le]
      · rcases lt_or_gt_of_ne (h.injX.ne hF) with h3 | h3
        · simp [hF, hx' F h3, h3.trans hy]
        · simp [hF, not_lt.2 (hy' F h3).le, not_lt.2 (hx.trans h3).le]
    have hs : ∀ F, σ F = A ↔ F = σ.symm A := fun F => by
      rw [Equiv.eq_symm_apply]
    have : c.cnt σ (univ.filter fun F => c.YB F < c.YB E) y =
        c.cnt σ (univ.filter fun F => c.YB F < c.YB E) x +
        ((if c.YB A < c.YB E then 1 else 0) - (if c.YB (σ.symm A) < c.YB E then 1 else 0)) := by
      unfold cnt
      have a1 : ∀ B : W, (if c.YB B < c.YB E then (1 : ℤ) else 0) =
          ∑ F ∈ univ.filter fun F => c.YB F < c.YB E, if F = B then (1 : ℤ) else 0 := by
        intro B; rw [sum_ite_eq']; simp
      rw [a1, a1, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun F _ => ?_
      rw [hjump, hjump (σ F)]
      simp only [hs]; ring
    rw [this]
    by_cases h3 : c.YB A < c.YB E
    · have := hA.1 h3; simp [h3, this]
    · have h4 : c.YB (σ.symm A) < c.YB E := by_contra fun h4 => h3 (hA.2 h4)
      simp [h3, h4]
  have gx : ∀ F, c.X F ≠ x := by
    intro F hF
    rcases lt_trichotomy (c.X F) (c.X A) with h3 | h3 | h3
    · exact absurd (hx' F h3) (by rw [hF]; exact lt_irrefl _)
    · linarith
    · linarith
  have gy : ∀ F, c.X F ≠ y := by
    intro F hF
    rcases lt_trichotomy (c.X F) (c.X A) with h3 | h3 | h3
    · linarith
    · linarith
    · exact absurd (hy' F h3) (by rw [hF]; exact lt_irrefl _)
  rcases lt_or_gt_of_ne e1 with p1 | p1 <;> rcases lt_or_gt_of_ne e2 with p2 | p2
  · simp [p1, p2, p1.le, p2.le, not_lt.2 p1.le, not_lt.2 p2.le]
  · exfalso; apply key
    rw [h.ceil E x gx (hx' _ p2) (hx.trans p1), h.ceil E y gy (p2.trans hy) (hy' _ p1)]
  · exfalso; apply key
    rw [h.floor E x gx (hx' _ p1) (hx.trans p2), h.floor E y gy (p1.trans hy) (hy' _ p2)]
  · simp [p1, p2, not_lt.2 p1.le, not_lt.2 p2.le]

/-- The turning at `E` depends only on where the two walls go. -/
theorem Layout.kap_eq {σ : Equiv.Perm W} (h : c.Layout σ) (E : W) :
    c.kap σ E = sg (c.X E) (c.X (σ E)) * (2 - 2 * (if c.YB (σ.symm E) < c.YB E then 1 else 0) -
      2 * (if c.YB (σ E) < c.YB E then 1 else 0)) := by
  have h1 : c.YW E = c.YB (σ.symm E) := by
    have := h.hor (σ.symm E); rwa [Equiv.apply_symm_apply] at this
  have h2 := h.hor E
  have n1 := h.ne E
  have n2 : σ (σ E) ≠ σ E := h.ne (σ E)
  have n3 : c.YB (σ.symm E) ≠ c.YB E := h.injY.ne fun e => n1 (by
    rw [Equiv.symm_apply_eq] at e; exact e.symm)
  have n4 : c.YB (σ E) ≠ c.YB E := h.injY.ne n1
  have n5 : c.X E ≠ c.X (σ E) := h.injX.ne n1.symm
  simp only [kap, rB, rW, n1, n2, ite_false, Equiv.symm_apply_apply, h1, h2, sg]
  rcases lt_or_gt_of_ne n3 with a | a <;> rcases lt_or_gt_of_ne n4 with b | b <;>
    rcases lt_or_gt_of_ne n5 with d | d <;>
    simp [a, b, d, not_lt.2 a.le, not_lt.2 b.le, not_lt.2 d.le]

variable {T : Type*}

/-- The state of the sweep below the horizontal edges that are not in `D`: `ρ E` = the next edge of
the polygon after `E` that is not in `D`; `K E` = the turning between. -/
structure TInv (c : Pos W) (σ : Equiv.Perm W) (lam : W → T) (D : Finset W) (ρ : Equiv.Perm W)
    (K : W → ℤ) : Prop where
  low : ∀ E ∈ D, ∀ F, F ∉ D → c.YB E < c.YB F
  fix : ∀ E ∈ D, ρ E = E
  out : ∀ E, E ∉ D → ρ E ∉ D
  triv : ∀ E, E ∉ D → σ E ∉ D → ρ E = σ E ∧ K E = 0
  arc : ∀ E, E ∉ D → σ E ∈ D → K E = 2 * sg (c.X (σ E)) (c.X (ρ E))
  back : ∀ E, E ∉ D → σ E ∈ D → σ.symm (ρ E) ∈ D
  nc : ∀ E, E ∉ D → ∀ E', E' ∉ D → E ≠ E' → σ E ∈ D → σ E' ∈ D →
    NC (c.X (σ E)) (c.X (ρ E)) (c.X (σ E')) (c.X (ρ E'))
  lab : ∀ E, lam (ρ E) = lam E
  cyc : ∀ E, E ∉ D → ∀ F, F ∉ D → lam E = lam F →
    ∀ p : W → Prop, (∀ x, p (ρ x) ↔ p x) → (p E ↔ p F)
  opn : ∀ E, E ∉ D → open Classical in ∑ F with lam F = lam E, c.kap σ F =
    ∑ F with F ∉ D ∧ lam F = lam E, (c.kap σ F + K F)
  don : ∀ E ∈ D, (∀ F, lam F = lam E → c.YB F ≤ c.YB E) → open Classical in
    ∑ F with lam F = lam E, c.kap σ F = if c.X (σ E) < c.X E then 4 else -4

theorem TInv.start {σ : Equiv.Perm W} {lam : W → T} (h1 : ∀ E, lam (σ E) = lam E)
    (h2 : ∀ E F, lam E = lam F → ∀ p : W → Prop, (∀ x, p (σ x) ↔ p x) → (p E ↔ p F)) :
    TInv c σ lam ∅ σ fun _ => 0 := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, h1, fun E _ F _ => h2 E F,
    fun E _ => sum_congr (by ext; simp) (by simp), by simp⟩

/-- `NC` depends only on where the ends lie. -/
theorem NC.congr {f g f' g' h : ℝ} (n : NC f g f' g') (h1 : g < f' ↔ h < f') (h2 : g < g' ↔ h < g') :
    NC f h f' g' := by
  unfold NC lt1 at *; simpa only [← h1, ← h2] using n

theorem NC.congr' {f g f' g' h : ℝ} (n : NC f g f' g') (h1 : f < f' ↔ h < f') (h2 : f < g' ↔ h < g') :
    NC h g f' g' := by
  unfold NC lt1 at *; simpa only [← h1, ← h2] using n

theorem NC.join {f a b g f' g' : ℝ} (n : NC f a f' g') (n' : NC b g f' g')
    (h1 : a < f' ↔ b < f') (h2 : a < g' ↔ b < g') : NC f g f' g' := by
  unfold NC lt1 at *
  simp only [h1, h2] at n
  have := dvd_add n n'
  refine (Int.dvd_add_right (a := 2) (b := 2 * ((if b < f' then 1 else 0) + (if b < g' then 1 else 0)))
    (Dvd.intro _ rfl)).1 ?_
  convert this using 1; ring

theorem NC.triv {a b f' g' : ℝ} (h1 : a < f' ↔ b < f') (h2 : a < g' ↔ b < g') : NC a b f' g' := by
  unfold NC lt1
  simp only [h1, h2]
  exact ⟨(if b < f' then 1 else 0) + (if b < g' then 1 else 0), by ring⟩

/-- The same with the pair in second place. -/
theorem NC.swap {f g f' g' : ℝ} (n : NC f g f' g') (h1 : f ≠ f') (h2 : f ≠ g') (h3 : g ≠ f')
    (h4 : g ≠ g') : NC f' g' f g := by
  unfold NC at *
  have e : ∀ a b : ℝ, a ≠ b → lt1 b a = 1 - lt1 a b := by
    intro a b h; unfold lt1
    rcases lt_or_gt_of_ne h with h | h <;> simp [h, not_lt.2 h.le]
  rw [e _ _ h1, e _ _ h2, e _ _ h3, e _ _ h4]
  omega

theorem TInv.step {σ ρ : Equiv.Perm W} {lam : W → T} {D : Finset W} {K : W → ℤ} (hL : c.Layout σ)
    (h : TInv c σ lam D ρ K) {E0 : W} (hE0 : E0 ∉ D) (hmin : ∀ F, F ∉ D → c.YB E0 ≤ c.YB F) :
    ∃ ρ' K', TInv c σ lam (insert E0 D) ρ' K' := by
  classical
  have hD : ∀ F, c.YB F < c.YB E0 ↔ F ∈ D := fun F =>
    ⟨fun h1 => by_contra fun h2 => absurd (hmin F h2) (not_le.2 h1), fun h1 => h.low F h1 E0 hE0⟩
  obtain ⟨P, hP⟩ := ρ.surjective E0
  obtain ⟨G, hG⟩ : ∃ G, ρ E0 = G := ⟨_, rfl⟩
  have hPD : P ∉ D := fun h1 => hE0 (by rw [← hP, h.fix P h1]; exact h1)
  have hGD : G ∉ D := hG ▸ h.out E0 hE0
  have hne : σ E0 ≠ E0 := hL.ne E0
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = Equiv.swap E0 G * ρ := ⟨_, rfl⟩
  have r0 : ρ' E0 = E0 := by rw [hρ', Equiv.Perm.mul_apply, hG, Equiv.swap_apply_right]
  have rP : ρ' P = G := by rw [hρ', Equiv.Perm.mul_apply, hP, Equiv.swap_apply_left]
  have r : ∀ x, x ≠ E0 → x ≠ P → ρ' x = ρ x := by
    intro x h1 h2
    rw [hρ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e => h2 (ρ.injective (e.trans hP.symm))
    · exact fun e => h1 (ρ.injective (e.trans hG.symm))
  -- where the walls at the two ends of `E0` go
  have hkap := hL.kap_eq E0
  simp only [hD] at hkap
  have ha1 : σ P ∈ D → σ.symm E0 ∈ D := fun h1 => hP ▸ h.back P hPD h1
  have ha2 : σ P ∉ D → σ P = E0 ∧ K P = 0 := fun h1 => by
    obtain ⟨h2, h3⟩ := h.triv P hPD h1; exact ⟨h2.symm.trans hP, h3⟩
  have ha3 : σ P ∉ D → σ.symm E0 ∉ D := fun h1 => by
    rw [← (ha2 h1).1, Equiv.symm_apply_apply]; exact hPD
  have hb1 : σ E0 ∈ D → K E0 = 2 * sg (c.X (σ E0)) (c.X G) ∧ σ.symm G ∈ D := fun h1 =>
    ⟨hG ▸ h.arc E0 hE0 h1, hG ▸ h.back E0 hE0 h1⟩
  have hb2 : σ E0 ∉ D → σ E0 = G ∧ K E0 = 0 := fun h1 => by
    obtain ⟨h2, h3⟩ := h.triv E0 hE0 h1; exact ⟨h2.symm.trans hG, h3⟩
  have nb : ∀ A, A ≠ E0 → A ≠ σ E0 → (A ∈ D ↔ σ.symm A ∉ D) →
      (c.X A < c.X E0 ↔ c.X A < c.X (σ E0)) ∧ (c.X E0 < c.X A ↔ c.X (σ E0) < c.X A) :=
    fun A h1 h2 h3 => hL.nobody (by rw [hD, hD]; exact h3) h1 h2
  have xne : ∀ {A B : W}, A ≠ B → c.X A ≠ c.X B := fun h => hL.injX.ne h
  have dne : ∀ {A B : W}, A ∈ D → B ∉ D → A ≠ B := fun h1 h2 e => h2 (e ▸ h1)
  have labP : lam P = lam E0 := by rw [← hP]; exact (h.lab P).symm
  refine ⟨ρ', fun x => if x = P then K P + c.kap σ E0 + K E0 else K x, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- low
    intro E hE F hF
    simp only [mem_insert, not_or] at hE hF
    have h1 : c.YB E0 < c.YB F := lt_of_le_of_ne (hmin F hF.2) fun e => hF.1 (hL.injY e.symm)
    rcases hE with rfl | hE
    · exact h1
    · exact h.low E hE F hF.2
  · -- fix
    intro E hE
    rcases mem_insert.1 hE with rfl | hE
    · exact r0
    · rw [r E (dne hE hE0) (dne hE hPD)]; exact h.fix E hE
  · -- out
    intro E hE
    simp only [mem_insert, not_or] at hE ⊢
    by_cases h1 : E = P
    · subst h1; rw [rP]
      exact ⟨fun e => hE.1 (ρ.injective (hP.trans (e ▸ hG).symm)), hGD⟩
    · rw [r E hE.1 h1]
      exact ⟨fun e => h1 (ρ.injective (e.trans hP.symm)), h.out E hE.2⟩
  · -- triv
    intro E hE h1
    simp only [mem_insert, not_or] at hE h1
    have h2 : E ≠ P := by
      rintro rfl; exact h1.1 (ha2 h1.2).1
    rw [r E hE.1 h2]; simp only [h2, ite_false]
    exact h.triv E hE.2 h1.2
  · -- arc
    intro E hE h1
    simp only [mem_insert, not_or] at hE h1
    by_cases h2 : E = P
    · subst h2
      simp only [ite_true, rP, hkap]
      have hGE : G ≠ E0 := fun e => hE.1 (ρ.injective (hP.trans (e ▸ hG).symm))
      by_cases ha : σ E ∈ D <;> by_cases hb : σ E0 ∈ D
      · obtain ⟨b1, b2⟩ := hb1 hb
        have a1 := h.arc E hPD ha
        rw [hP] at a1
        rw [a1, b1]
        simp only [ha1 ha, hb, ite_true]
        have n1 := nb (σ E) (dne ha hE0) (fun e => hE.1 (σ.injective e))
          (by simp [ha, hPD])
        have n2 := nb G hGE (dne hb hGD).symm (by simp [hGD, b2])
        have hn := h.nc E hPD E0 hE0 hE.1 ha hb
        rw [hP, hG] at hn
        have := sg_join (xne (dne ha hE0)) (xne (dne hb hGD)) (xne (dne ha hGD)) (xne hne.symm)
          (xne hGE.symm) n1.1 n2.1 hn
        linarith
      · obtain ⟨b1, b2⟩ := hb2 hb
        have a1 := h.arc E hPD ha
        rw [hP] at a1
        rw [a1, b2, ← b1]
        simp only [ha1 ha, hb, ite_true, ite_false]
        have n1 := nb (σ E) (dne ha hE0) (dne ha hb) (by simp [ha, hPD])
        have : sg (c.X (σ E)) (c.X E0) = sg (c.X (σ E)) (c.X (σ E0)) := by
          simp only [sg, n1.1]
        rw [this]; ring
      · obtain ⟨b1, b2⟩ := hb1 hb
        obtain ⟨a1, a2⟩ := ha2 ha
        rw [a2, b1, a1]
        simp only [ha3 ha, hb, ite_true, ite_false]
        have n2 := nb G hGE (dne hb hGD).symm (by simp [hGD, b2])
        have : sg (c.X E0) (c.X G) = sg (c.X (σ E0)) (c.X G) := by
          simp only [sg, n2.2]
        rw [this]; ring
      · obtain ⟨b1, b2⟩ := hb2 hb
        obtain ⟨a1, a2⟩ := ha2 ha
        rw [a2, b2, a1, ← b1]
        simp only [ha3 ha, hb, ite_false]
        ring
    · have h3 : σ E ∈ D := by
        rcases h1 with h1 | h1
        · by_contra h4
          exact h2 (ρ.injective (((h.triv E hE.2 h4).1.trans h1).trans hP.symm))
        · exact h1
      rw [r E hE.1 h2]; simp only [h2, ite_false]
      exact h.arc E hE.2 h3
  · -- back
    intro E hE h1
    simp only [mem_insert, not_or] at hE h1 ⊢
    by_cases h2 : E = P
    · subst h2; rw [rP]
      by_cases hb : σ E0 ∈ D
      · exact .inr (hb1 hb).2
      · left; rw [← (hb2 hb).1]; simp
    · have h3 : σ E ∈ D := by
        rcases h1 with h1 | h1
        · by_contra h4
          exact h2 (ρ.injective (((h.triv E hE.2 h4).1.trans h1).trans hP.symm))
        · exact h1
      rw [r E hE.1 h2]; exact .inr (h.back E hE.2 h3)
  · -- the arcs do not cross
    have old : ∀ E, E ∉ insert E0 D → E ≠ P → σ E ∈ insert E0 D → σ E ∈ D := by
      intro E hE h2 h1
      simp only [mem_insert, not_or] at hE h1
      rcases h1 with h1 | h1
      · by_contra h4
        exact h2 (ρ.injective (((h.triv E hE.2 h4).1.trans h1).trans hP.symm))
      · exact h1
    have key : ∀ E', E' ∉ insert E0 D → E' ≠ P → σ E' ∈ insert E0 D → P ≠ E0 →
        NC (c.X (σ P)) (c.X G) (c.X (σ E')) (c.X (ρ E')) := by
      intro E' hE' h2 h1 hPE
      have h3 := old E' hE' h2 h1
      simp only [mem_insert, not_or] at hE'
      have h4 := h.out E' hE'.2
      have h5 : ρ E' ≠ E0 := fun e => h2 (ρ.injective (e.trans hP.symm))
      have h6 : ρ E' ≠ σ E0 := by
        intro e
        by_cases hb : σ E0 ∈ D
        · exact h4 (e ▸ hb)
        · exact hE'.1 (ρ.injective (e.trans ((hb2 hb).1.trans hG.symm)))
      have n1 := nb (σ E') (dne h3 hE0) (fun e => hE'.1 (σ.injective e)) (by simp [h3, hE'.2])
      have n2 := nb (ρ E') h5 h6 (by simp [h4, h.back E' hE'.2 h3])
      by_cases ha : σ P ∈ D <;> by_cases hb : σ E0 ∈ D
      · have m1 := h.nc P hPD E' hE'.2 h2.symm ha h3
        have m2 := h.nc E0 hE0 E' hE'.2 (Ne.symm hE'.1) hb h3
        rw [hP] at m1; rw [hG] at m2
        exact NC.join m1 m2 n1.2 n2.2
      · have m1 := h.nc P hPD E' hE'.2 h2.symm ha h3
        rw [hP] at m1
        rw [← (hb2 hb).1]
        exact NC.congr m1 n1.2 n2.2
      · have m2 := h.nc E0 hE0 E' hE'.2 (Ne.symm hE'.1) hb h3
        rw [hG] at m2
        rw [(ha2 ha).1]
        exact NC.congr' m2 n1.2.symm n2.2.symm
      · rw [(ha2 ha).1, ← (hb2 hb).1]
        exact NC.triv n1.2 n2.2
    intro E hE E' hE' hEE h1 h1'
    have hE2 := hE
    have hE2' := hE'
    simp only [mem_insert, not_or] at hE2 hE2'
    by_cases h2 : E = P
    · subst h2
      rw [rP, r E' hE2'.1 (Ne.symm hEE)]
      exact key E' hE' (Ne.symm hEE) h1' hE2.1
    by_cases h2' : E' = P
    · subst h2'
      rw [rP, r E hE2.1 h2]
      have h3 := old E hE h2 h1
      have h4 := h.out E hE2.2
      refine NC.swap (key E hE h2 h1 hE2'.1) (xne fun e => hEE (σ.injective e.symm)) (xne ?_)
        (xne (dne h3 hGD).symm) (xne fun e => hE2.1 (ρ.injective (hG.trans e).symm))
      by_cases ha : σ E' ∈ D
      · exact dne ha h4
      · rw [(ha2 ha).1]; exact fun e => h2 (ρ.injective (hP.trans e).symm)
    · rw [r E hE2.1 h2, r E' hE2'.1 h2']
      exact h.nc E hE2.2 E' hE2'.2 hEE (old E hE h2 h1) (old E' hE' h2' h1')
  · -- lab
    intro E
    by_cases h1 : E = E0
    · subst h1; rw [r0]
    by_cases h2 : E = P
    · subst h2; rw [rP, ← hG, h.lab, labP]
    · rw [r E h1 h2]; exact h.lab E
  · -- cyc
    intro E hE F hF hl p hp
    simp only [mem_insert, not_or] at hE hF
    have := h.cyc E hE.2 F hF.2 hl (fun x => p (if x = E0 then G else x)) (by
      intro x
      by_cases h1 : x = E0
      · subst h1
        rw [hG]; simp only [ite_true]
        by_cases h2 : G = x <;> simp [h2]
      by_cases h2 : x = P
      · subst h2
        rw [hP]; simp only [ite_true, h1, ite_false]
        have := hp x; rwa [rP] at this
      · have h3 : ρ x ≠ E0 := fun e => h2 (ρ.injective (e.trans hP.symm))
        simp only [h1, h3, ite_false]
        have := hp x; rwa [r x h1 h2] at this)
    simpa only [hE.1, hF.1, ite_false] using this
  · -- opn
    intro E hE
    simp only [mem_insert, not_or] at hE
    rw [h.opn E hE.2, sum_filter, sum_filter]
    by_cases hl : lam E0 = lam E
    · have hPE : P ≠ E0 := by
        intro e
        have := h.cyc E0 hE0 E hE.2 hl (fun x => x = E0) (fun x => by
          constructor
          · intro h1; rw [← e]; exact ρ.injective (h1.trans hP.symm)
          · intro h1; change x = E0 at h1; rw [h1, ← e]; rw [e] at hP ⊢; exact hP)
        exact hE.1 (this.1 rfl)
      have e1 : ∑ F, (if F ∉ insert E0 D ∧ lam F = lam E then
          c.kap σ F + (if F = P then K P + c.kap σ E0 + K E0 else K F) else 0) =
          ∑ F, ((if F ∉ D ∧ lam F = lam E then c.kap σ F + K F else 0) +
            ((if F = P then c.kap σ E0 + K E0 else 0) - (if F = E0 then c.kap σ E0 + K E0 else 0))) := by
        refine sum_congr rfl fun F _ => ?_
        by_cases h1 : F = E0
        · subst h1; simp [hE0, hl, hPE.symm]
        by_cases h2 : F = P
        · subst h2; simp [h1, hPD, labP, hl]; ring
        · simp [h1, h2]
      rw [e1, sum_add_distrib, sum_sub_distrib]
      simp
    · refine sum_congr rfl fun F _ => ?_
      by_cases h1 : F = E0
      · subst h1; simp [hl]
      by_cases h2 : F = P
      · subst h2; simp [labP, hl]
      · simp [h1, h2]
  · -- don
    intro E hE hmax
    rcases mem_insert.1 hE with rfl | hE
    · have hPE : P = E := by
        refine hL.injY (le_antisymm (hmax P labP) (hmin P hPD))
      subst hPE
      have hGP : G = P := hG.symm.trans hP
      subst hGP
      have hb : σ G ∈ D := by
        by_contra hb; exact hne (hb2 hb).1
      rw [h.opn G hE0]
      have : (univ.filter fun F => F ∉ D ∧ lam F = lam G) = {G} := by
        ext F
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          refine (h.cyc G hE0 F h1 h2.symm (fun x => x = G) fun x => ?_).1 rfl
          constructor
          · intro h1; exact ρ.injective (h1.trans hP.symm)
          · intro h1; change x = G at h1; rw [h1]; exact hP
        · rintro rfl; exact ⟨hE0, rfl⟩
      rw [this, sum_singleton, hkap, (hb1 hb).1]
      simp only [ha1 hb, hb, ite_true]
      rw [sg_symm (xne hne)]
      simp only [sg]
      split_ifs <;> norm_num
    · exact h.don E hE hmax

/-- **Turning numbers.** `lam` names the polygons (the cycles of `σ`). The sum of the turning over a
polygon is 4 if its highest horizontal edge is a ceiling, otherwise -4. -/
theorem Layout.turning {σ : Equiv.Perm W} (hL : c.Layout σ) {lam : W → T}
    (h1 : ∀ E, lam (σ E) = lam E)
    (h2 : ∀ E F, lam E = lam F → ∀ p : W → Prop, (∀ x, p (σ x) ↔ p x) → (p E ↔ p F))
    {E : W} (hmax : ∀ F, lam F = lam E → c.YB F ≤ c.YB E) : open Classical in
    ∑ F with lam F = lam E, c.kap σ F = if c.X (σ E) < c.X E then 4 else -4 := by
  have key : ∀ n, ∀ D : Finset W, Dᶜ.card = n → ∀ ρ K, TInv c σ lam D ρ K →
      ∃ ρ K, TInv c σ lam univ ρ K := by
    intro n
    induction n with
    | zero =>
      intro D hD ρ K h
      have : D = univ := by rwa [card_eq_zero, compl_eq_empty_iff] at hD
      subst this; exact ⟨ρ, K, h⟩
    | succ n ih =>
      intro D hD ρ K h
      obtain ⟨E0, h3, h4⟩ := exists_min_image Dᶜ c.YB (card_pos.1 (by omega))
      rw [mem_compl] at h3
      obtain ⟨ρ', K', h'⟩ := h.step hL h3 fun F hF => h4 F (mem_compl.2 hF)
      refine ih _ ?_ ρ' K' h'
      have := card_compl_add_card D
      have := card_compl_add_card (insert E0 D)
      rw [card_insert_of_notMem h3] at this
      omega
  obtain ⟨ρ, K, h⟩ := key _ ∅ rfl _ _ (TInv.start h1 h2)
  exact h.don E (mem_univ _) hmax

end Pos
end Rooms
