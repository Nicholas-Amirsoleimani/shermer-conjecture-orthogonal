module

public import RightAngle.NoFour

/-! # Trees of quads with names for the tracks (section 2)

`quad y a b c`: `y` is the name of the track which crosses the way of entry in this quad.
The track through the cut has the name `r`. So every track has exactly one name. -/

@[expose] public section

open Finset Classical

noncomputable section

namespace RightAngle

inductive LSide (V ι : Type*)
  | closed : LSide V ι
  | exit (p : ι) : LSide V ι
  | quad (y : V) (a b c : LSide V ι) : LSide V ι

/-- The kind of a junction `(t, u)`: `some true`: the closed side is an end of `u`;
`some false`: it is an end of `t`; `none`: four-way. `d, a, b, c`: 1 for closed sides. -/
def stat (d a b c : ℕ) : Option Bool :=
  if a + c = 0 then (if d + b = 0 then none else some false) else some true

@[simp] theorem Side.isClosed_quad {ι : Type*} (a b c : Side ι) : (Side.quad a b c).isClosed = 0 := rfl
@[simp] theorem Side.isClosed_exit {ι : Type*} (p : ι) : (Side.exit p).isClosed = 0 := rfl
@[simp] theorem Side.isClosed_closed {ι : Type*} : (Side.closed : Side ι).isClosed = 1 := rfl

namespace LSide
variable {V ι : Type*}

def forget : LSide V ι → Side ι
  | closed => .closed
  | exit p => .exit p
  | quad _ a b c => .quad a.forget b.forget c.forget

/-- the names of the tracks which begin inside -/
def labels : LSide V ι → List V
  | closed => []
  | exit _ => []
  | quad y a b c => y :: (a.labels ++ (b.labels ++ c.labels))

/-- the exits with their tracks -/
def ends (r : V) : LSide V ι → List (ι × V)
  | closed => []
  | exit p => [(p, r)]
  | quad y a b c => a.ends y ++ (b.ends r ++ c.ends y)

/-- the junctions -/
def juncs (d : ℕ) (r : V) : LSide V ι → List (V × V × Option Bool)
  | closed => []
  | exit _ => []
  | quad y a b c => (r, y, stat d a.forget.isClosed b.forget.isClosed c.forget.isClosed) ::
      (a.juncs 0 y ++ (b.juncs 0 r ++ c.juncs 0 y))

/-- Rainbow colouring in which the track `t` has the axis `phi t`. -/
def Rain (phi : V → Col) (g : ι → Finset Col) : V → LSide V ι → Col → Col → Prop
  | _, closed, _, _ => True
  | _, exit p, u, v => g p = {u, v}
  | r, quad y a b c, u, v => ∃ x w : Col, [u, v, x, w].Nodup ∧ v + x = phi y ∧
      Rain phi g y a x v ∧ Rain phi g r b w x ∧ Rain phi g y c u w

theorem ends_map_fst (A : LSide V ι) (r : V) : (A.ends r).map Prod.fst = A.forget.exits := by
  induction A generalizing r with
  | closed => rfl
  | exit p => rfl
  | quad y a b c iha ihb ihc => simp [ends, forget, Side.exits, iha, ihb, ihc]

theorem Rain.rainbow {phi : V → Col} {g : ι → Finset Col} {A : LSide V ι} :
    ∀ {r : V} {u v : Col}, A.Rain phi g r u v → A.forget.Rainbow u v g := by
  induction A with
  | closed => intros; trivial
  | exit p => intro r u v h; exact h
  | quad y a b c iha ihb ihc =>
    rintro r u v ⟨x, w, h1, _, h2, h3, h4⟩
    exact ⟨x, w, h1, iha h2, ihb h3, ihc h4⟩

theorem ends_snd (A : LSide V ι) : ∀ (r : V) {p : ι} {t : V}, (p, t) ∈ A.ends r →
    t = r ∨ t ∈ A.labels := by
  induction A with
  | closed => intro r p t h; simp [ends] at h
  | exit q => intro r p t h; simp [ends] at h; exact Or.inl h.2
  | quad y a b c iha ihb ihc =>
    intro r p t h
    simp only [ends, List.mem_append] at h
    simp only [labels, List.mem_cons, List.mem_append]
    rcases h with h | h | h
    · rcases iha _ h with h | h <;> tauto
    · rcases ihb _ h with h | h <;> tauto
    · rcases ihc _ h with h | h <;> tauto

theorem juncs_mem (A : LSide V ι) : ∀ (d : ℕ) (r : V) {t u : V} {st : Option Bool},
    (t, u, st) ∈ A.juncs d r → (t = r ∨ t ∈ A.labels) ∧ u ∈ A.labels := by
  induction A with
  | closed => intro d r t u st h; simp [juncs] at h
  | exit q => intro d r t u st h; simp [juncs] at h
  | quad y a b c iha ihb ihc =>
    intro d r t u st h
    simp only [juncs, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
    simp only [labels, List.mem_cons, List.mem_append]
    rcases h with h | h | h | h
    · tauto
    · have := iha _ _ h; tauto
    · have := ihb _ _ h; tauto
    · have := ihc _ _ h; tauto

theorem juncs_map (A : LSide V ι) : ∀ (d : ℕ) (r : V),
    (A.juncs d r).map (fun j => j.2.1) = A.labels := by
  induction A with
  | closed => intros; rfl
  | exit q => intros; rfl
  | quad y a b c iha ihb ihc => intro d r; simp [juncs, labels, iha, ihb, ihc]

/-- The ends of the track `r` in `A`. -/
theorem ends_count (A : LSide V ι) : ∀ (d : ℕ) (r : V), r ∉ A.labels →
    A.forget.AtMostOneClosed d →
    A.forget.isClosed + (A.ends r).countP (fun e => decide (e.2 = r)) +
      (A.juncs d r).countP (fun j => decide (j.1 = r ∧ j.2.2 = some false)) ≤ 1 + d := by
  induction A with
  | closed => intro d r _ _; simp [ends, juncs, forget, Side.isClosed]
  | exit q => intro d r _ _; simp [ends, juncs, forget, Side.isClosed]
  | quad y a b c iha ihb ihc =>
    intro d r hr hc
    simp only [labels, List.mem_cons, List.mem_append, not_or] at hr
    obtain ⟨h1, h2, h3, h4⟩ := hr
    simp only [forget, Side.AtMostOneClosed] at hc
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
    have hb := ihb 0 r h3 hc3
    have e1 : (a.ends y).countP (fun e => decide (e.2 = r)) = 0 := by
      rw [List.countP_eq_zero]
      rintro ⟨p, t⟩ h
      simp only [decide_eq_true_eq]
      rintro rfl
      rcases a.ends_snd _ h with h | h
      · exact h1 h
      · exact h2 h
    have e2 : (c.ends y).countP (fun e => decide (e.2 = r)) = 0 := by
      rw [List.countP_eq_zero]
      rintro ⟨p, t⟩ h
      simp only [decide_eq_true_eq]
      rintro rfl
      rcases c.ends_snd _ h with h | h
      · exact h1 h
      · exact h4 h
    have e3 : (a.juncs 0 y).countP (fun j => decide (j.1 = r ∧ j.2.2 = some false)) = 0 := by
      rw [List.countP_eq_zero]
      rintro ⟨t, u, st⟩ h
      simp only [decide_eq_true_eq]
      rintro ⟨rfl, _⟩
      rcases (a.juncs_mem _ _ h).1 with h | h
      · exact h1 h
      · exact h2 h
    have e4 : (c.juncs 0 y).countP (fun j => decide (j.1 = r ∧ j.2.2 = some false)) = 0 := by
      rw [List.countP_eq_zero]
      rintro ⟨t, u, st⟩ h
      simp only [decide_eq_true_eq]
      rintro ⟨rfl, _⟩
      rcases (c.juncs_mem _ _ h).1 with h | h
      · exact h1 h
      · exact h4 h
    simp only [ends, juncs, List.countP_append, List.countP_cons, e1, e2, e3, e4, forget,
      Side.isClosed_quad]
    by_cases h : stat d a.forget.isClosed b.forget.isClosed c.forget.isClosed = some false
    · have h5 : 1 ≤ d + b.forget.isClosed := by
        unfold stat at h
        split_ifs at h with h6 h7
        · omega
        · simp at h
      simp only [h, and_self, decide_true, ite_true]
      omega
    · simp only [h, and_false, decide_false, Bool.false_eq_true, ite_false]
      omega

end LSide

/-- A tree of quads, cut open at a side of the track `r`. -/
structure LTree (V ι : Type*) where
  r : V
  one : LSide V ι
  two : LSide V ι

namespace LTree
variable {V ι : Type*} (K : LTree V ι)

def forget : QuadTree ι := ⟨K.one.forget, K.two.forget⟩
/-- the names of all tracks -/
def tracks : List V := K.r :: (K.one.labels ++ K.two.labels)
def ends : List (ι × V) := K.one.ends K.r ++ K.two.ends K.r
def juncs : List (V × V × Option Bool) :=
  K.one.juncs K.two.forget.isClosed K.r ++ K.two.juncs K.one.forget.isClosed K.r
/-- `t` and `u` cross in a junction of kind `st`. -/
def Jx (t u : V) (st : Option Bool) : Prop :=
  (t, u, st) ∈ K.juncs ∨ (u, t, st.map not) ∈ K.juncs
def Rain (phi : V → Col) (g : ι → Finset Col) : Prop :=
  ∃ u v : Col, u ≠ v ∧ u + v = phi K.r ∧ K.one.Rain phi g K.r u v ∧ K.two.Rain phi g K.r v u

theorem ends_map_fst : K.ends.map Prod.fst = K.forget.exits := by
  simp [ends, forget, QuadTree.exits, LSide.ends_map_fst]

theorem Rain.rainbow {K : LTree V ι} {phi : V → Col} {g : ι → Finset Col} (h : K.Rain phi g) :
    K.forget.Rainbow g := by
  obtain ⟨u, v, h1, _, h2, h3⟩ := h
  exact ⟨u, v, h1, h2.rainbow, h3.rainbow⟩

theorem ends_snd {p : ι} {t : V} (h : (p, t) ∈ K.ends) : t ∈ K.tracks := by
  simp only [ends, List.mem_append] at h
  simp only [tracks, List.mem_cons, List.mem_append]
  rcases h with h | h
  · rcases K.one.ends_snd _ h with h | h <;> tauto
  · rcases K.two.ends_snd _ h with h | h <;> tauto

theorem juncs_mem {t u : V} {st : Option Bool} (h : (t, u, st) ∈ K.juncs) :
    t ∈ K.tracks ∧ u ∈ K.one.labels ++ K.two.labels := by
  simp only [juncs, List.mem_append] at h
  simp only [tracks, List.mem_cons, List.mem_append]
  rcases h with h | h
  · have := K.one.juncs_mem _ _ h; tauto
  · have := K.two.juncs_mem _ _ h; tauto

theorem juncs_map : K.juncs.map (fun j => j.2.1) = K.one.labels ++ K.two.labels := by
  simp [juncs, LSide.juncs_map]

theorem jx_symm {t u : V} {st : Option Bool} (h : K.Jx t u st) : K.Jx u t (st.map not) := by
  unfold Jx at *
  have : (st.map not).map not = st := by cases st <;> simp
  rw [this]
  exact h.symm

end LTree

/-- `K'` is the same tree as `K`, cut open at another place. Only what is needed is noted. -/
structure Same {V ι : Type*} (K K' : LTree V ι) : Prop where
  tracks : K'.tracks.Perm K.tracks
  ends : K'.ends.Perm K.ends
  jx : ∀ t u st, K'.Jx t u st ↔ K.Jx t u st
  closed : K'.forget.AtMostOneClosed
  exits : K.forget.exits.IsRotated K'.forget.exits
  rain : ∀ phi g, K.Rain phi g → K'.Rain phi g
  between : ∀ p q n, K'.forget.Between p q n → K.forget.Between p q n

namespace Same
variable {V ι : Type*} {K K' K'' : LTree V ι}

theorem refl (h : K.forget.AtMostOneClosed) : Same K K :=
  ⟨.refl _, .refl _, fun _ _ _ => Iff.rfl, h, .refl _, fun _ _ h => h, fun _ _ _ h => h⟩

theorem trans (h : Same K K') (h' : Same K' K'') : Same K K'' :=
  ⟨h'.tracks.trans h.tracks, h'.ends.trans h.ends, fun t u st => (h'.jx t u st).trans (h.jx t u st),
    h'.closed, h.exits.trans h'.exits, fun p g hr => h'.rain p g (h.rain p g hr),
    fun p q n hb => h.between p q n (h'.between p q n hb)⟩

end Same
end RightAngle
