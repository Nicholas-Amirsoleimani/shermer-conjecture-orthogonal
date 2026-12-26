module

public import Rooms.ModelStep
public import Rooms.ModelBal
public import Algorithm.Geo.Defs

/-!
# The complex of the cutting

Not needed to read the final theorem.  `modelL n S` adds the quads of the cutting `S` one by one, the last
quad first.  `modelL_ok`: its tables are those of a model of the cutting (`RepM`), so its glue table is the
table of a complex of quads (`CxRep`).  Every step of the program (`mstep`) is the step of the proof
(`Rooms.Pos.Model.step`); the new quad gets the next number.
-/

@[expose] public section

open RightAngle

/-! ## No quads -/

namespace Rooms.Pos
variable {W : Type*} {c : Pos W} [Fintype W] [DecidableEq W]

/-- A model of the finished cutting has no quads: an even side is an edge `b E → w (σ E)` or is glued, and
here every edge has become a wall. -/
theorem Model.empty (M : Model c (1 : Equiv.Perm W)) : IsEmpty M.Q := by
  refine ⟨fun q => ?_⟩
  cases h : M.use (M.cw (q, 0)) with
  | none => exact (M.use_none _ h).2 (q, 0) rfl
  | some s =>
    obtain ⟨h1, -, h3, h4⟩ := M.use_some _ _ h
    exact M.even_ne h1 (h3.trans h4.symm)

theorem Model.empty_use (M : Model c (1 : Equiv.Perm W)) (E : W) : M.use E = none := by
  cases h : M.use E with
  | none => rfl
  | some s => exact (M.empty.false s.1).elim

end Rooms.Pos

namespace Algorithm.Geo

/-! ## One step of the program -/

section Program
variable {e : Quad} {m : Mst} {k : ℕ}

theorem gt_upd {l : List ℕ} {u : ℕ} (a : ℕ) (hk : k < l.length) :
    gt (if u = 0 then l else l.set (u - 1) a) k = if u = k + 1 then a else gt l k := by
  by_cases h0 : u = 0
  · subst h0; simp
  · rw [ite_eq_right h0, gt_set]
    by_cases h : u = k + 1
    · subst h; simp [hk]
    · rw [ite_eq_right h, ite_eq_right]; omega

theorem length_upd (l : List ℕ) (u a : ℕ) :
    (if u = 0 then l else l.set (u - 1) a).length = l.length := by
  split_ifs <;> simp

@[simp] theorem mstep_q : (mstep e m).q = m.q + 1 := rfl

@[simp] theorem length_mstep_U : (mstep e m).U.length = m.U.length := by simp [mstep]

@[simp] theorem length_mstep_Gl : (mstep e m).Gl.length = m.Gl.length + 4 := by
  simp only [mstep, length_upd, List.length_append, List.length_cons, List.length_nil]

@[simp] theorem length_mstep_CW : (mstep e m).CW.length = m.CW.length + 4 := by simp [mstep]

/-- The new glue table: the two sides that were on the edges of the new quad are glued to it now. -/
theorem gt_mstep_Gl (hk : k < m.Gl.length + 4) : gt (mstep e m).Gl k =
    if gt m.U e.2.2.1 = k + 1 then 4 * m.q + 2 else if gt m.U e.1 = k + 1 then 4 * m.q + 4 else
      gt (m.Gl ++ [0, gt m.U e.2.2.1, 0, gt m.U e.1]) k := by
  simp only [mstep]
  rw [gt_upd, gt_upd]
  · simpa using hk
  · rw [length_upd]; simpa using hk

end Program

/-! ## One step of the proof -/

section Step
variable {Q : Type*} {nm : Q → ℕ}

theorem code_le {q : ℕ} (h : ∀ x, nm x < q) (o : Option (Sd Q)) : code nm o ≤ 4 * q := by
  cases o with
  | none => exact Nat.zero_le _
  | some s => exact side_lt h s

theorem code_eq_side (h : Function.Injective nm) {o : Option (Sd Q)} {s : Sd Q} :
    code nm o = 4 * nm s.1 + s.2 + 1 ↔ o = some s :=
  (code_inj h).eq_iff (b := some s)

variable {W : Type*} [Fintype W] [DecidableEq W] {num : W → ℕ} {n : ℕ} {c : Rooms.Pos W}
  {σ : Equiv.Perm W}

/-- One more quad: the step of the program is the step of the model. -/
theorem RepM.step (hn : Function.Injective num) (hl : ∀ E, num E < n) {E R : W}
    (h : c.Good E (σ E) R (σ R)) {M : Rooms.Pos.Model c (σ * Equiv.swap E R)} {m : Mst} {nm : M.Q → ℕ}
    (hM : RepM num n M m nm) : ∃ (M' : Rooms.Pos.Model c σ) (nm' : M'.Q → ℕ),
      RepM num n M' (mstep (num E, num (σ E), num R, num (σ R)) m) nm' := by
  obtain ⟨M', ι, hι, c0, cs, uE, uR, uF, g0, g2, g1, g3, gE, gR, gs⟩ := Rooms.Pos.Model.step h M
  let e := Equiv.ofBijective ι hι
  let nm' : M'.Q → ℕ := fun x => (e.symm x).elim m.q nm
  have e1 : ∀ a, e.symm (ι a) = a := fun a => e.symm_apply_apply a
  have n0 : nm' (ι none) = m.q := by simp only [nm', e1, Option.elim]
  have n1 : ∀ y, nm' (ι (some y)) = nm y := fun y => by simp only [nm', e1, Option.elim]
  have cm : ∀ o : Option (Sd M.Q), code nm' (o.map fun s => (ι (some s.1), s.2)) = code nm o := by
    rintro (_ | s)
    · rfl
    · simp only [Option.map_some, code_some, n1]
  have sides : ∀ s : Sd M'.Q, (∃ i, s = (ι none, i)) ∨ ∃ t : Sd M.Q, s = (ι (some t.1), t.2) := by
    rintro ⟨x, i⟩
    obtain ⟨a, rfl⟩ := hι.2 x
    cases a with
    | none => exact .inl ⟨i, rfl⟩
    | some y => exact .inr ⟨(y, i), rfl⟩
  have hlt := hM.cx.lt
  have hlen := hM.cx.len
  have lE := code_le hlt (M.use E)
  have lR := code_le hlt (M.use R)
  refine ⟨M', nm', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := hι.2 x
    obtain ⟨b, rfl⟩ := hι.2 y
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · rw [n0, n1] at hxy; exact absurd hxy (hlt b).ne'
    · rw [n0, n1] at hxy; exact absurd hxy (hlt a).ne
    · rw [n1, n1] at hxy; rw [hM.cx.inj hxy]
  · intro x
    obtain ⟨a, rfl⟩ := hι.2 x
    rw [mstep_q]
    rcases a with _ | a
    · rw [n0]; exact Nat.lt_succ_self _
    · rw [n1]; exact (hlt a).trans (Nat.lt_succ_self _)
  · rw [← Fintype.card_congr e, Fintype.card_option, hM.cx.card, mstep_q]
  · rw [length_mstep_Gl, hlen, mstep_q]; ring
  · intro s
    rcases sides s with ⟨i, rfl⟩ | ⟨t, rfl⟩
    · have hi := i.2
      rw [gt_mstep_Gl (by simp only [n0]; omega)]
      simp only [n0, hM.use]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ← hlen, gt_append_add]
      rcases Rooms.Pos.fin4 i with rfl | rfl | rfl | rfl
      · rw [g0]; rfl
      · rw [g1, cm]; rfl
      · rw [g2]; rfl
      · rw [g3, cm]; rfl
    · have ht := side_lt hlt t
      rw [gt_mstep_Gl (by simp only [n1]; omega)]
      dsimp only
      rw [n1, hM.use, hM.use, gt_append_left (by omega), hM.cx.glue]
      by_cases h1 : M.use R = some t
      · rw [ite_eq_left ((code_eq_side hM.cx.inj).2 h1), gR t h1, code_some, n0]; rfl
      · rw [ite_eq_right fun a => h1 ((code_eq_side hM.cx.inj).1 a)]
        by_cases h2 : M.use E = some t
        · rw [ite_eq_left ((code_eq_side hM.cx.inj).2 h2), gE t h2, code_some, n0]; rfl
        · rw [ite_eq_right fun a => h2 ((code_eq_side hM.cx.inj).1 a), gs t h2 h1, cm]
  · rw [length_mstep_CW, hM.cwl, mstep_q]; ring
  · intro s
    rcases sides s with ⟨i, rfl⟩ | ⟨t, rfl⟩
    · simp only [n0, mstep]
      rw [← hM.cwl, gt_append_add, c0]
      rcases Rooms.Pos.fin4 i with rfl | rfl | rfl | rfl <;> rfl
    · have ht := side_lt hlt t
      simp only [n1, mstep]
      rw [gt_append_left (by rw [hM.cwl]; exact ht), hM.cw, cs]
  · rw [length_mstep_U, hM.ul]
  · intro F
    simp only [mstep]
    rw [gt_set, gt_set, List.length_set, hM.ul]
    by_cases h1 : F = R
    · subst h1; rw [ite_eq_left ⟨rfl, hl _⟩, uR, code_some, n0]; rfl
    · rw [ite_eq_right fun a => h1 (hn a.1).symm]
      by_cases h2 : F = E
      · subst h2; rw [ite_eq_left ⟨rfl, hl _⟩, uE, code_some, n0]; rfl
      · rw [ite_eq_right fun a => h2 (hn a.1).symm, uF F h2 h1, cm, hM.use]

end Step

/-! ## The result -/

section Result
variable {W : Type*} [Fintype W] [DecidableEq W] {num : W → ℕ} {n : ℕ} {c : Rooms.Pos W}
  {σ : Equiv.Perm W}

/-- **The tables made by `modelL` are those of a model of the cutting.** -/
theorem modelL_ok (hn : Function.Injective num) (hl : ∀ E, num E < n) {S : List (W × W)}
    (hS : c.Cut σ S) : ∃ (M : Rooms.Pos.Model c σ) (nm : M.Q → ℕ),
      RepM num n M (modelL n (encS num σ S)) nm := by
  induction hS with
  | nil =>
    obtain ⟨M⟩ := Rooms.Pos.Model.start (c := c)
    have hE := M.empty
    refine ⟨M, fun _ => 0, ⟨fun x => (hE.false x).elim, fun x => (hE.false x).elim, ?_, rfl,
      fun s => (hE.false s.1).elim⟩, rfl, fun s => (hE.false s.1).elim, ?_, fun E => ?_⟩
    · exact Fintype.card_eq_zero
    · simp [encS, modelL]
    · rw [M.empty_use]; simp [encS, modelL]
  | cons h _ ih =>
    obtain ⟨M, nm, hM⟩ := ih
    exact hM.step hn hl h

namespace RepM
variable {M : Rooms.Pos.Model c σ} {m : Mst} {nm : M.Q → ℕ} (hM : RepM num n M m nm)
include hM

/-- The glue table is the table of the complex of the model. -/
theorem cxRep : CxRep M.C m.q m.Gl nm := hM.cx

/-- The wall at the second end of a side. -/
theorem cw_nx (s : Sd M.Q) : gt m.CW (nxs (4 * nm s.1 + s.2)) = num (M.cw s.nx) := by
  rw [nxs_side, hM.cw]

theorem side_lt_CW (s : Sd M.Q) : 4 * nm s.1 + (s.2 : ℕ) < m.CW.length := by
  rw [hM.cwl]; exact side_lt hM.cx.lt s

/-- Every place in the table of the walls belongs to a side. -/
theorem side_of_CW {a : ℕ} (ha : a < m.CW.length) : ∃ s : Sd M.Q, 4 * nm s.1 + (s.2 : ℕ) = a :=
  hM.cx.side_surj (by rwa [← hM.cwl])

theorem q_pos [Nonempty M.Q] : 0 < m.q := by
  rw [← hM.cx.card]; exact Fintype.card_pos

end RepM

/-- The glue table made by `modelL` is the table of the complex of a model of the cutting. -/
theorem modelL_cxRep (hn : Function.Injective num) (hl : ∀ E, num E < n) {S : List (W × W)}
    (hS : c.Cut σ S) : ∃ (M : Rooms.Pos.Model c σ) (nm : M.Q → ℕ),
      CxRep M.C (modelL n (encS num σ S)).q (modelL n (encS num σ S)).Gl nm := by
  obtain ⟨M, nm, hM⟩ := modelL_ok hn hl hS
  exact ⟨M, nm, hM.cxRep⟩

/-- The same from the tables of a room, as `cutL` gives them. -/
theorem RoomOk.model_ok {R : Rm} {σ0 : Equiv.Perm W} (hR : RoomOk R num c σ0) {S : List (W × W)}
    (hS : c.Cut σ0 S) : ∃ (M : Rooms.Pos.Model c σ0) (nm : M.Q → ℕ),
      RepM num R.n M (modelL R.n (encS num σ0 S)) nm :=
  modelL_ok hR.inj hR.lt hS

end Result

end Algorithm.Geo
