module

public import Rooms.Model

/-! # Every cutting has a model: the step -/

@[expose] public section

open RightAngle RightAngle.QuadComplex

set_option linter.unusedSectionVars false

namespace Rooms
namespace Pos
variable {W : Type*} {c : Pos W} [DecidableEq W]

section Swap
variable {σ : Equiv.Perm W} {E R : W} (h : c.Good E (σ E) R (σ R))
include h

theorem Good.w_ne : σ E ≠ σ R := fun e => h.ne (σ.injective e)
theorem Good.nfixE : σ E ≠ E := fun e => h.floor.ne (by rw [e])
theorem Good.nfixR : σ R ≠ R := fun e => h.ceil.ne (by rw [e])

theorem Good.s1E : (σ * Equiv.swap E R) E = σ R := by simp
theorem Good.s1R : (σ * Equiv.swap E R) R = σ E := by simp
theorem Good.s1 {F : W} (h1 : F ≠ E) (h2 : F ≠ R) : (σ * Equiv.swap E R) F = σ F := by
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem Good.s1L : (σ * Equiv.swap E R).symm (σ R) = E := by
  rw [Equiv.symm_apply_eq, h.s1E]
theorem Good.s1G : (σ * Equiv.swap E R).symm (σ E) = R := by
  rw [Equiv.symm_apply_eq, h.s1R]
theorem Good.s1' {F : W} (h1 : F ≠ σ E) (h2 : F ≠ σ R) :
    (σ * Equiv.swap E R).symm F = σ.symm F := by
  rw [Equiv.symm_apply_eq, h.s1, Equiv.apply_symm_apply]
  · intro e; exact h1 (by rw [← e]; simp)
  · intro e; exact h2 (by rw [← e]; simp)

theorem Good.rB_E : c.rB σ E = if c.YW E < c.YB E then 1 else 0 := by
  simp only [rB, h.nfixE, ite_false, h.floor, ite_true]
theorem Good.rB_R : c.rB σ R = if c.YB R < c.YW R then 1 else 0 := by
  simp only [rB, h.nfixR, ite_false, not_lt.2 h.ceil.le]
theorem Good.rW_G : c.rW σ (σ E) = if c.YB (σ E) < c.YW (σ E) then 1 else 0 := by
  have : σ (σ E) ≠ σ E := fun e => h.nfixE (σ.injective e)
  simp only [rW, this, ite_false, Equiv.symm_apply_apply, h.floor, ite_true]
theorem Good.rW_L : c.rW σ (σ R) = if c.YW (σ R) < c.YB (σ R) then 1 else 0 := by
  have : σ (σ R) ≠ σ R := fun e => h.nfixR (σ.injective e)
  simp only [rW, this, ite_false, Equiv.symm_apply_apply, not_lt.2 h.ceil.le]

theorem Good.rB_le (F : W) : c.rB (σ * Equiv.swap E R) F ≤ c.rB σ F := by
  by_cases h1 : F = E
  · subst h1
    rw [h.rB_E, rB, h.s1E]
    rcases h.left with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp [← e]
    · simp only [e1, ite_true]; split_ifs <;> simp
    · simp only [not_lt.2 e1.le, not_lt.2 e2.le, ite_false]; split_ifs <;> simp
  by_cases h2 : F = R
  · subst h2
    rw [h.rB_R, rB, h.s1R]
    rcases h.right with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp [← e]
    · simp only [e1, ite_true, not_lt.2 e2.le, ite_false]; split_ifs <;> simp
    · simp only [not_lt.2 e1.le, ite_false]; split_ifs <;> simp
  · rw [rB, h.s1 h1 h2]; exact le_rfl

theorem Good.rW_le (F : W) : c.rW (σ * Equiv.swap E R) F ≤ c.rW σ F := by
  by_cases h1 : F = σ E
  · subst h1
    rw [h.rW_G, rW, h.s1G]
    rcases h.right with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have : (σ * Equiv.swap E R) (σ E) = σ E := by
        conv_lhs => rw [← e]
        rw [h.s1R]
      simp [this]
    · simp only [e1, ite_true]; split_ifs <;> simp
    · simp only [not_lt.2 e1.le, not_lt.2 e2.le, ite_false]; split_ifs <;> simp
  by_cases h2 : F = σ R
  · subst h2
    rw [h.rW_L, rW, h.s1L]
    rcases h.left with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have : (σ * Equiv.swap E R) (σ R) = σ R := by
        conv_lhs => rw [← e]
        rw [h.s1E]
      simp [this]
    · simp only [e1, ite_true, not_lt.2 e2.le, ite_false]; split_ifs <;> simp
    · simp only [not_lt.2 e1.le, ite_false]; split_ifs <;> simp
  · have key : (σ * Equiv.swap E R) F = F ↔ σ F = F := by
      constructor <;> intro e
      · have := (Equiv.symm_apply_eq _).2 e.symm
        rw [h.s1' h1 h2] at this
        exact ((Equiv.symm_apply_eq _).1 this).symm
      · have := (Equiv.symm_apply_eq _).2 e.symm
        rw [← h.s1' h1 h2] at this
        exact ((Equiv.symm_apply_eq _).1 this).symm
    simp only [rW, key, h.s1' h1 h2]
    apply le_of_eq; congr

theorem Good.bv_left : c.bv E (σ R) ≤ c.rB σ E + c.rW σ (σ R) := by
  rw [h.rB_E, h.rW_L, Pos.bv]
  rcases h.left with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · simp [← e]
  · have : E ≠ σ R := fun e => e1.ne (congrArg _ e)
    simp only [this, ite_false, e1, ite_true, e2, not_lt.2 e2.le]; omega
  · have : E ≠ σ R := fun e => e1.ne (congrArg _ e.symm)
    simp only [this, ite_false, not_lt.2 e1.le, ite_true, e2, not_lt.2 e2.le]; omega

theorem Good.bv_right : c.bv R (σ E) ≤ c.rB σ R + c.rW σ (σ E) := by
  rw [h.rB_R, h.rW_G, Pos.bv]
  rcases h.right with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · simp [← e]
  · have : R ≠ σ E := fun e => e1.ne (congrArg _ e)
    simp only [this, ite_false, e1, ite_true, e2, not_lt.2 e2.le]; omega
  · have : R ≠ σ E := fun e => e1.ne (congrArg _ e.symm)
    simp only [this, ite_false, not_lt.2 e1.le, ite_true, e2, not_lt.2 e2.le]; omega

end Swap

theorem sum_two {M : Type*} [AddCommGroup M] [Fintype W] {A B : W → M} {E R : W} (hER : E ≠ R)
    (h : ∀ F, F ≠ E → F ≠ R → A F = B F) :
    ∑ F, A F = ∑ F, B F + (A E - B E) + (A R - B R) := by
  have : ∑ F, (A F - B F) = ∑ F ∈ ({E, R} : Finset W), (A F - B F) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro F _ hF
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hF
    rw [h F hF.1 hF.2, sub_self]
  rw [Finset.sum_pair hER, Finset.sum_sub_distrib] at this
  rw [add_assoc, ← this]; abel

variable [Fintype W]

theorem fin4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- One more quad `E, σ E, R, σ R` in front of a model `M`, and how the new model `M'` is made: `ι none` is
the new quad, `ι (some q)` the old quad `q`. -/
theorem Model.step {σ : Equiv.Perm W} {E R : W} (h : c.Good E (σ E) R (σ R))
    (M : Model c (σ * Equiv.swap E R)) : ∃ (M' : Model c σ) (ι : Option M.Q → M'.Q),
      Function.Bijective ι ∧
      (∀ i, M'.cw (ι none, i) = ![E, σ E, R, σ R] i) ∧
      (∀ s : Sd M.Q, M'.cw (ι (some s.1), s.2) = M.cw s) ∧
      M'.use E = some (ι none, 0) ∧ M'.use R = some (ι none, 2) ∧
      (∀ F, F ≠ E → F ≠ R → M'.use F = (M.use F).map fun s => (ι (some s.1), s.2)) ∧
      M'.C.glue (ι none, 0) = none ∧ M'.C.glue (ι none, 2) = none ∧
      M'.C.glue (ι none, 1) = ((M.use R).map fun s => (ι (some s.1), s.2)) ∧
      M'.C.glue (ι none, 3) = ((M.use E).map fun s => (ι (some s.1), s.2)) ∧
      (∀ s, M.use E = some s → M'.C.glue (ι (some s.1), s.2) = some (ι none, 3)) ∧
      (∀ s, M.use R = some s → M'.C.glue (ι (some s.1), s.2) = some (ι none, 1)) ∧
      (∀ s, M.use E ≠ some s → M.use R ≠ some s →
        M'.C.glue (ι (some s.1), s.2) = (M.C.glue s).map fun t => (ι (some t.1), t.2)) := by
  classical
  have hER := h.ne
  have hGL := h.w_ne
  have hGE := h.nfixE
  have hLR := h.nfixR
  have huE : ∀ s, M.use E = some s → s.Even ∧ M.C.glue s = none ∧ M.cw s = E ∧ M.cw s.nx = σ R :=
    fun s hs => by have := M.use_some E s hs; rwa [h.s1E] at this
  have huR : ∀ s, M.use R = some s → s.Even ∧ M.C.glue s = none ∧ M.cw s = R ∧ M.cw s.nx = σ E :=
    fun s hs => by have := M.use_some R s hs; rwa [h.s1R] at this
  have huv : ∀ s ∈ M.use E, s ∉ M.use R := fun s h1 h2 =>
    hER ((huE s h1).2.2.1.symm.trans (huR s h2).2.2.1)
  let C' : QuadComplex (Option M.Q) := addQuad M.C (M.use E) (M.use R)
    (fun s hs => ⟨(huE s hs).1, (huE s hs).2.1⟩) (fun s hs => ⟨(huR s hs).1, (huR s hs).2.1⟩) huv
  let cw' : Sd (Option M.Q) → W := fun s => match s with
    | (none, i) => ![E, σ E, R, σ R] i
    | (some q, i) => M.cw (q, i)
  let use' : W → Option (Sd (Option M.Q)) := fun F =>
    if F = E then some (none, 0) else if F = R then some (none, 2) else (M.use F).map sh
  have g0 : C'.glue (none, 0) = none := rfl
  have g2 : C'.glue (none, 2) = none := rfl
  have g3 : C'.glue (none, 3) = (M.use E).map sh := rfl
  have g1 : C'.glue (none, 1) = (M.use R).map sh := rfl
  have gs : ∀ s, C'.glue (sh s) = if M.use E = some s then some (none, 3) else
      if M.use R = some s then some (none, 1) else (M.C.glue s).map sh := fun s => rfl
  have gsome : ∀ s t, M.C.glue s = some t → C'.glue (sh s) = some (sh t) := by
    intro s t hst
    rw [gs, ite_eq_right, ite_eq_right, hst]; rfl
    · intro e; rw [(huR s e).2.1] at hst; cases hst
    · intro e; rw [(huE s e).2.1] at hst; cases hst
  have cs : ∀ s, cw' (sh s) = M.cw s := fun s => rfl
  have uE : use' E = some (none, 0) := by simp [use']
  have uR : use' R = some (none, 2) := by simp [use', hER.symm]
  have uF : ∀ F, F ≠ E → F ≠ R → use' F = (M.use F).map sh := fun F h1 h2 => by
    simp [use', h1, h2]
  refine ⟨{
    Q := Option M.Q
    fin := inferInstance
    C := C'
    cw := cw'
    use := use'
    good := ?_
    use_some := ?_
    use_none := ?_
    use_all := ?_
    glue_cw := ?_
    odd_none := ?_
    tile := ?_
    mono := ?_
    label := ?_
    colour := ?_ }, id, Function.bijective_id, fun _ => rfl, cs, uE, uR, uF, g0, g2, g1, g3,
    fun s hs => by change C'.glue (sh s) = _; rw [gs, ite_eq_left hs]; rfl,
    fun s hs => by
      change C'.glue (sh s) = _
      rw [gs, ite_eq_right (fun e : M.use E = some s => huv s e hs), ite_eq_left hs]; rfl,
    fun s h1 h2 => by change C'.glue (sh s) = _; rw [gs, ite_eq_right h1, ite_eq_right h2]; rfl⟩
  · intro q
    cases q with
    | none => exact h
    | some q => exact M.good q
  · -- use_some
    intro F s hs
    by_cases h1 : F = E
    · subst h1; rw [uE] at hs; cases hs
      exact ⟨.inl rfl, rfl, rfl, rfl⟩
    by_cases h2 : F = R
    · subst h2; rw [uR] at hs; cases hs
      exact ⟨.inr rfl, rfl, rfl, rfl⟩
    rw [uF F h1 h2] at hs
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨a1, a2, a3, a4⟩ := M.use_some F t ht
    refine ⟨a1, ?_, a3, ?_⟩
    · rw [gs, ite_eq_right, ite_eq_right, a2]; rfl
      · intro e; exact h2 (a3.symm.trans (huR t e).2.2.1)
      · intro e; exact h1 (a3.symm.trans (huE t e).2.2.1)
    · rw [sh_nx, cs, a4, h.s1 h1 h2]
  · -- use_none
    intro F hF
    by_cases h1 : F = E
    · subst h1; rw [uE] at hF; cases hF
    by_cases h2 : F = R
    · subst h2; rw [uR] at hF; cases hF
    rw [uF F h1 h2, Option.map_eq_none_iff] at hF
    obtain ⟨a1, a2⟩ := M.use_none F hF
    rw [h.s1 h1 h2] at a1
    refine ⟨a1, ?_⟩
    rintro ⟨q, i⟩
    cases q with
    | some q => exact a2 (q, i)
    | none =>
      rcases fin4 i with rfl | rfl | rfl | rfl
      · exact Ne.symm h1
      · intro e; change σ E = F at e; exact h1 (σ.injective (a1.trans e.symm))
      · exact Ne.symm h2
      · intro e; change σ R = F at e; exact h2 (σ.injective (a1.trans e.symm))
  · -- use_all
    rintro ⟨q, i⟩ he hg
    cases q with
    | none =>
      rcases he with e | e
      · change i = 0 at e; subst e; exact uE
      · change i = 2 at e; subst e; exact uR
    | some q =>
      change C'.glue (sh (q, i)) = none at hg
      rw [gs] at hg
      split_ifs at hg with a1 a2
      rw [Option.map_eq_none_iff] at hg
      have hu := M.use_all (q, i) he hg
      change use' (M.cw (q, i)) = _
      rw [uF, hu]; rfl
      · intro e; rw [e] at hu; exact a1 hu
      · intro e; rw [e] at hu; exact a2 hu
  · -- glue_cw
    have key : ∀ s t, C'.glue s = some t → s.1 = none → cw' s.nx = cw' t ∧ cw' t.nx = cw' s := by
      rintro ⟨q, i⟩ t hst rfl
      rcases fin4 i with rfl | rfl | rfl | rfl
      · rw [g0] at hst; cases hst
      · rw [g1] at hst
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hst
        exact ⟨(huR u hu).2.2.1.symm, (huR u hu).2.2.2⟩
      · rw [g2] at hst; cases hst
      · rw [g3] at hst
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hst
        exact ⟨(huE u hu).2.2.1.symm, (huE u hu).2.2.2⟩
    rintro ⟨q, i⟩ t hst
    cases q with
    | none => exact key _ t hst rfl
    | some q =>
      by_cases ht : t.1 = none
      · exact (key t _ (C'.symm _ _ hst) ht).symm
      change C'.glue (sh (q, i)) = some t at hst
      rw [gs] at hst
      split_ifs at hst with a1 a2
      · cases hst; exact absurd rfl ht
      · cases hst; exact absurd rfl ht
      · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hst
        exact M.glue_cw _ _ hu
  · -- odd_none
    rintro ⟨q, i⟩ he hg
    cases q with
    | none =>
      rcases fin4 i with rfl | rfl | rfl | rfl
      · exact absurd (.inl rfl) he
      · rw [g1, Option.map_eq_none_iff] at hg
        have := (M.use_none R hg).1
        rw [h.s1R] at this; exact this.symm
      · exact absurd (.inr rfl) he
      · rw [g3, Option.map_eq_none_iff] at hg
        have := (M.use_none E hg).1
        rw [h.s1E] at this; exact this.symm
    | some q =>
      change C'.glue (sh (q, i)) = none at hg
      rw [gs] at hg
      split_ifs at hg with a1 a2
      rw [Option.map_eq_none_iff] at hg
      exact M.odd_none (q, i) he hg
  · -- tile
    intro x hx
    rw [Fintype.sum_option]
    change _ = (if InQuad (c.b E) (c.w (σ E)) (c.b R) (c.w (σ R)) x then 1 else 0) +
      ∑ q, if InQuad (c.b (M.cw (q, 0))) (c.w (M.cw (q, 1))) (c.b (M.cw (q, 2)))
        (c.w (M.cw (q, 3))) x then 1 else 0
    rw [← M.tile x hx, ← quad_cr h.abr h.abl h.rla h.rlb (h.off hx),
      sum_two (A := fun F => cr (c.b F) (c.w (σ F)) x)
        (B := fun F => cr (c.b F) (c.w ((σ * Equiv.swap E R) F)) x) hER
        (fun F h1 h2 => by rw [h.s1 h1 h2])]
    simp only [h.s1E, h.s1R]
    rw [cr_swap (c.b E) (c.w (σ R)), cr_swap (c.b R) (c.w (σ E))]
    ring
  · -- mono
    rintro ⟨q, i⟩ he
    cases q with
    | none =>
      rcases fin4 i with rfl | rfl | rfl | rfl
      · exact absurd (.inl rfl) he
      · exact h.bv_right
      · exact absurd (.inr rfl) he
      · exact h.bv_left
    | some q =>
      exact (M.mono (q, i) he).trans (add_le_add (h.rB_le _) (h.rW_le _))
  · -- label
    intro T _ k hk
    obtain ⟨k', k1, k2⟩ := M.label T (fun q => k (some q)) fun s t hst => hk _ _ (gsome s t hst)
    have kE : ∀ s, M.use E = some s → k' E = k none := fun s hs => by
      have := k2 s
      rw [(huE s hs).2.2.1] at this
      exact this.trans (hk (none, 3) (sh s) (by rw [g3, hs]; rfl)).symm
    have kR : ∀ s, M.use R = some s → k' R = k none := fun s hs => by
      have := k2 s
      rw [(huR s hs).2.2.1] at this
      exact this.trans (hk (none, 1) (sh s) (by rw [g1, hs]; rfl)).symm
    -- the new labels
    let l : W → T := fun F => if F = E ∨ F = R then k none else k' F
    have lE : l E = k none := by simp [l]
    have lR : l R = k none := by simp [l]
    have lF : ∀ F, M.use F ≠ none → l F = k' F := by
      intro F hF
      by_cases h1 : F = E
      · subst h1
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hF
        rw [lE, kE s hs]
      by_cases h2 : F = R
      · subst h2
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hF
        rw [lR, kR s hs]
      · simp [l, h1, h2]
    have lF' : ∀ F, F ≠ E → F ≠ R → l F = k' F := fun F h1 h2 => by simp [l, h1, h2]
    have lG : l (σ E) = k none := by
      by_cases h1 : σ E = R
      · rw [h1, lR]
      have hu : M.use R ≠ none := fun e => h1 (by have := (M.use_none R e).1; rwa [h.s1R] at this)
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hu
      rw [lF' _ hGE h1, ← h.s1R, k1, kR s hs]
    have lL : l (σ R) = k none := by
      by_cases h1 : σ R = E
      · rw [h1, lE]
      have hu : M.use E ≠ none := fun e => h1 (by have := (M.use_none E e).1; rwa [h.s1E] at this)
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hu
      rw [lF' _ h1 hLR, ← h.s1E, k1, kE s hs]
    refine ⟨l, fun F => ?_, ?_⟩
    · by_cases h1 : F = E
      · subst h1; rw [lE, lG]
      by_cases h2 : F = R
      · subst h2; rw [lR, lL]
      rw [lF' F h1 h2, ← k1 F, h.s1 h1 h2]
      by_cases hu : M.use (σ F) = none
      · have := (M.use_none _ hu).1
        have e1 : σ F ≠ E := by
          intro e; rw [e, h.s1E, ← e] at this
          exact h2 (σ.injective this).symm
        have e2 : σ F ≠ R := by
          intro e; rw [e, h.s1R, ← e] at this
          exact h1 (σ.injective this).symm
        exact lF' _ e1 e2
      · exact lF _ hu
    · rintro ⟨q, i⟩
      cases q with
      | none =>
        rcases fin4 i with rfl | rfl | rfl | rfl
        · exact lE
        · exact lG
        · exact lR
        · exact lL
      | some q =>
        change l (M.cw (q, i)) = k (some q)
        rw [lF, k2]
        intro e
        exact (M.use_none _ e).2 (q, i) rfl
  · -- colour
    intro f hf g hg
    have gE : g E = f (none, 0) := hg E _ uE
    have gR : g R = f (none, 2) := hg R _ uR
    let g' : W → Col × Col := fun F => if F = E then ((f (none, 3)).2, (f (none, 3)).1) else
      if F = R then ((f (none, 1)).2, (f (none, 1)).1) else g F
    have g'E : g' E = ((f (none, 3)).2, (f (none, 3)).1) := by simp [g']
    have g'R : g' R = ((f (none, 1)).2, (f (none, 1)).1) := by simp [g', hER.symm]
    have g'F : ∀ F, F ≠ E → F ≠ R → g' F = g F := fun F h1 h2 => by simp [g', h1, h2]
    obtain ⟨LB, LW, l1, l2, l3, l4⟩ := M.colour (fun s => f (sh s))
      (fun s t hst => hf _ _ (gsome s t hst)) g' (by
        intro F s hs
        by_cases h1 : F = E
        · rw [h1] at hs
          rw [h1, g'E]
          exact (hf (none, 3) (sh s) (by rw [g3, hs]; rfl)).symm
        by_cases h2 : F = R
        · rw [h2] at hs
          rw [h2, g'R]
          exact (hf (none, 1) (sh s) (by rw [g1, hs]; rfl)).symm
        · rw [g'F F h1 h2]
          exact hg F _ (by rw [uF F h1 h2, hs]; rfl))
    have aE := l1 E
    have aR := l1 R
    rw [g'E, h.s1E] at aE
    rw [g'R, h.s1R] at aR
    simp only at aE aR
    let LB' : W → Finset Col := fun F => if F = E then insert (f (none, 0)).1 (LB F) else
      if F = R then insert (f (none, 2)).1 (LB F) else LB F
    let LW' : W → Finset Col := fun F => if F = σ E then insert (f (none, 0)).2 (LW F) else
      if F = σ R then insert (f (none, 2)).2 (LW F) else LW F
    have sB : ∀ F, LB F ⊆ LB' F := by
      intro F; simp only [LB']
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
    have sW : ∀ F, LW F ⊆ LW' F := by
      intro F; simp only [LW']
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
    have mE : (f (none, 0)).1 ∈ LB' E := by simp [LB']
    have mR : (f (none, 2)).1 ∈ LB' R := by simp [LB', hER.symm]
    have mG : (f (none, 0)).2 ∈ LW' (σ E) := by simp [LW']
    have mL : (f (none, 2)).2 ∈ LW' (σ R) := by simp [LW', hER.symm]
    let d : Prop → ℕ := fun p => if p then 1 else 0
    have dd : ∀ (p : Prop) [Decidable p], d p = if p then 1 else 0 := by
      intro p _; simp only [d]; congr
    have cB : ∀ F, (LB' F).card ≤ (LB F).card +
        ((if F = E then d ((f (none, 3)).2 ≠ (f (none, 0)).1) else 0) +
         (if F = R then d ((f (none, 1)).2 ≠ (f (none, 2)).1) else 0)) := by
      intro F
      by_cases h1 : F = E
      · subst h1
        simp only [LB', ite_true, hER, ite_false, add_zero, d]
        split_ifs with e
        · exact Finset.card_insert_le _ _
        · push Not at e
          rw [Finset.insert_eq_of_mem (e ▸ aE.1)]; simp
      by_cases h2 : F = R
      · subst h2
        simp only [LB', ite_true, h1, ite_false, zero_add, d]
        split_ifs with e
        · exact Finset.card_insert_le _ _
        · push Not at e
          rw [Finset.insert_eq_of_mem (e ▸ aR.1)]; simp
      · simp [LB', h1, h2]
    have cW : ∀ F, (LW' F).card ≤ (LW F).card +
        ((if F = σ E then d ((f (none, 0)).2 ≠ (f (none, 1)).1) else 0) +
         (if F = σ R then d ((f (none, 2)).2 ≠ (f (none, 3)).1) else 0)) := by
      intro F
      by_cases h1 : F = σ E
      · subst h1
        simp only [LW', ite_true, hGL, ite_false, add_zero, d]
        split_ifs with e
        · exact Finset.card_insert_le _ _
        · push Not at e
          rw [Finset.insert_eq_of_mem (e ▸ aR.2)]; simp
      by_cases h2 : F = σ R
      · subst h2
        simp only [LW', ite_true, h1, ite_false, zero_add, d]
        split_ifs with e
        · exact Finset.card_insert_le _ _
        · push Not at e
          rw [Finset.insert_eq_of_mem (e ▸ aE.2)]; simp
      · simp [LW', h1, h2]
    refine ⟨LB', LW', fun F => ?_, ?_, ?_, ?_⟩
    · by_cases h1 : F = E
      · subst h1; rw [gE]; exact ⟨mE, mG⟩
      by_cases h2 : F = R
      · subst h2; rw [gR]; exact ⟨mR, mL⟩
      have := l1 F
      rw [g'F F h1 h2, h.s1 h1 h2] at this
      exact ⟨sB _ this.1, sW _ this.2⟩
    · rintro ⟨q, i⟩ he
      cases q with
      | none =>
        rcases he with e | e
        · change i = 0 at e; subst e; exact ⟨mE, mG⟩
        · change i = 2 at e; subst e; exact ⟨mR, mL⟩
      | some q => exact ⟨sB _ (l2 (q, i) he).1, sW _ (l2 (q, i) he).2⟩
    · rintro ⟨q, i⟩ he
      cases q with
      | none =>
        rcases fin4 i with rfl | rfl | rfl | rfl
        · exact absurd (.inl rfl) he
        · exact ⟨sW _ aR.2, sB _ aR.1⟩
        · exact absurd (.inr rfl) he
        · exact ⟨sW _ aE.2, sB _ aE.1⟩
      | some q => exact ⟨sW _ (l3 (q, i) he).1, sB _ (l3 (q, i) he).2⟩
    · have hbr : QuadComplex.breaks f = (d ((f (none, 0)).2 ≠ (f (none, 1)).1) +
          d ((f (none, 1)).2 ≠ (f (none, 2)).1) + d ((f (none, 2)).2 ≠ (f (none, 3)).1) +
          d ((f (none, 3)).2 ≠ (f (none, 0)).1)) + QuadComplex.breaks (fun s => f (sh s)) := by
        simp only [QuadComplex.breaks, Finset.card_filter, Fintype.sum_prod_type,
          Fintype.sum_option, Fin.sum_univ_four, dd]
        rfl
      have h1 := Finset.sum_le_sum fun F (_ : F ∈ Finset.univ) => add_le_add (cB F) (cW F)
      have h2 : ∑ F, (((LB F).card + ((if F = E then d ((f (none, 3)).2 ≠ (f (none, 0)).1) else 0) +
         (if F = R then d ((f (none, 1)).2 ≠ (f (none, 2)).1) else 0))) + ((LW F).card +
         ((if F = σ E then d ((f (none, 0)).2 ≠ (f (none, 1)).1) else 0) +
         (if F = σ R then d ((f (none, 2)).2 ≠ (f (none, 3)).1) else 0)))) =
         ∑ F, ((LB F).card + (LW F).card) + (d ((f (none, 0)).2 ≠ (f (none, 1)).1) +
          d ((f (none, 1)).2 ≠ (f (none, 2)).1) + d ((f (none, 2)).2 ≠ (f (none, 3)).1) +
          d ((f (none, 3)).2 ≠ (f (none, 0)).1)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [h2] at h1
      rw [hbr]
      omega

/-- Every cutting has a model. -/
theorem Cuttable.model {σ : Equiv.Perm W} (h : c.Cuttable σ) : Nonempty (Model c σ) := by
  obtain ⟨S, hS⟩ := h
  induction hS with
  | nil => exact Model.start
  | cons h _ ih => exact ih.elim fun M => (M.step h).elim fun M' _ => ⟨M'⟩

end Pos
end Rooms
