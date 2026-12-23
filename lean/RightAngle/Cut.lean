module

public import RightAngle.Paint
public import RightAngle.Last

/-! # A tree cut open at one end of the track `r`

`LTree.mk r A e` with `e` closed or an exit: `r` is the way straight ahead in `A`. The tracks which
cross `r` are the names met on this way (`spine`), their place is the depth (`pos`). An exit of `A`
which is not the end of `r` is left behind at the depth `dep`, on the side `a` (`sd = true`) or
`c` (`sd = false`). -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
namespace LSide
variable {V ι : Type*}

def spine : LSide V ι → List V
  | quad y _ b _ => y :: b.spine
  | _ => []

def pos : LSide V ι → V → ℕ
  | quad y _ b _, t => if t = y then 0 else b.pos t + 1
  | _, _ => 0

def dep : LSide V ι → ι → ℕ
  | quad _ a b c, p => if p ∈ a.forget.exits ∨ p ∈ c.forget.exits then 0 else b.dep p + 1
  | _, _ => 0

def sd : LSide V ι → ι → Bool
  | quad _ a b c, p => if p ∈ a.forget.exits then true else if p ∈ c.forget.exits then false
      else b.sd p
  | _, _ => true

def len : LSide V ι → ℕ
  | quad _ _ b _ => b.len + 1
  | _ => 0

/-- All names in `A` are different, and different from `r`. -/
structure Clean (r : V) (A : LSide V ι) : Prop where
  r : r ∉ A.labels
  lab : A.labels.Nodup
  ex : A.forget.exits.Nodup

/-- What this means for a quad. -/
structure CleanQ (r y : V) (a b c : LSide V ι) : Prop where
  ry : r ≠ y
  ca : Clean y a
  cb : Clean r b
  cc : Clean y c
  ra : r ∉ a.labels
  rc : r ∉ c.labels
  yb : y ∉ b.labels
  ab : ∀ t ∈ a.labels, t ∉ b.labels
  ac : ∀ t ∈ a.labels, t ∉ c.labels
  bc : ∀ t ∈ b.labels, t ∉ c.labels
  xab : ∀ p ∈ a.forget.exits, p ∉ b.forget.exits
  xac : ∀ p ∈ a.forget.exits, p ∉ c.forget.exits
  xbc : ∀ p ∈ b.forget.exits, p ∉ c.forget.exits

theorem Clean.q {r y : V} {a b c : LSide V ι} (h : Clean r (.quad y a b c)) :
    CleanQ r y a b c := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [labels, List.mem_cons, List.mem_append, not_or] at h1
  simp only [labels, List.nodup_cons, List.mem_append, List.nodup_append, not_or] at h2
  simp only [forget, Side.exits, List.mem_append, List.nodup_append] at h3
  obtain ⟨⟨h4, h5, h6⟩, h7, ⟨h8, h9, h10⟩, h11⟩ := h2
  obtain ⟨h12, ⟨h13, h14, h15⟩, h16⟩ := h3
  exact ⟨h1.1, ⟨h4, h7, h12⟩, ⟨h1.2.2.1, h8, h13⟩, ⟨h6, h9, h14⟩, h1.2.1, h1.2.2.2, h5,
    fun t h h' => h11 t h t (Or.inl h') rfl, fun t h h' => h11 t h t (Or.inr h') rfl,
    fun t h h' => h10 t h t h' rfl, fun t h h' => h16 t h t (Or.inl h') rfl,
    fun t h h' => h16 t h t (Or.inr h') rfl, fun t h h' => h15 t h t h' rfl⟩

theorem mem_exits {A : LSide V ι} {r : V} {p : ι} {t : V} (h : (p, t) ∈ A.ends r) :
    p ∈ A.forget.exits := by
  rw [← A.ends_map_fst r]
  exact List.mem_map.2 ⟨_, h, rfl⟩

theorem spine_sub (A : LSide V ι) : ∀ t ∈ A.spine, t ∈ A.labels := by
  induction A with
  | closed => simp [spine]
  | exit p => simp [spine]
  | quad y a b c iha ihb ihc =>
    intro t ht
    simp only [spine, List.mem_cons] at ht
    simp only [labels, List.mem_cons, List.mem_append]
    rcases ht with h | h
    · exact Or.inl h
    · have := ihb t h; tauto

theorem spine_nodup {A : LSide V ι} : ∀ {r : V}, Clean r A → A.spine.Nodup := by
  induction A with
  | closed => intros; exact List.nodup_nil
  | exit p => intros; exact List.nodup_nil
  | quad y a b c iha ihb ihc =>
    intro r h
    simp only [spine, List.nodup_cons]
    exact ⟨fun h1 => h.q.yb (b.spine_sub _ h1), ihb h.q.cb⟩

/-- The tracks which cross `r` are those of `spine`. -/
theorem mem_spine {A : LSide V ι} : ∀ {d : ℕ} {r : V}, Clean r A → ∀ {t : V},
    t ∈ A.spine ↔ ∃ st, (r, t, st) ∈ A.juncs d r := by
  induction A with
  | closed => intros; simp [spine, juncs]
  | exit p => intros; simp [spine, juncs]
  | quad y a b c iha ihb ihc =>
    intro d r h t
    have q := h.q
    simp only [spine, List.mem_cons, juncs, List.mem_append, Prod.mk.injEq, true_and]
    rw [ihb (d := 0) q.cb]
    constructor
    · rintro (rfl | ⟨st, h1⟩)
      · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨st, Or.inr (Or.inr (Or.inl h1))⟩
    · rintro ⟨st, h1 | h1 | h1 | h1⟩
      · exact Or.inl h1.1
      · rcases (a.juncs_mem _ _ h1).1 with h2 | h2
        · exact absurd h2 q.ry
        · exact absurd h2 q.ra
      · exact Or.inr ⟨st, h1⟩
      · rcases (c.juncs_mem _ _ h1).1 with h2 | h2
        · exact absurd h2 q.ry
        · exact absurd h2 q.rc

theorem pos_ne {y : V} {a b c : LSide V ι} {t : V} (h : t ≠ y) :
    (LSide.quad y a b c).pos t = b.pos t + 1 := by simp [pos, h]

theorem pos_self {y : V} {a b c : LSide V ι} : (LSide.quad y a b c).pos y = 0 := by simp [pos]

theorem pos_inj {A : LSide V ι} : ∀ {y y' : V}, y ∈ A.spine → y' ∈ A.spine →
    A.pos y = A.pos y' → y = y' := by
  induction A with
  | closed => intro y y' h; simp [spine] at h
  | exit p => intro y y' h; simp [spine] at h
  | quad y0 a b c iha ihb ihc =>
    intro y y' h h' he
    simp only [spine, List.mem_cons] at h h'
    by_cases h1 : y = y0 <;> by_cases h2 : y' = y0
    · rw [h1, h2]
    · rw [h1, pos_self, pos_ne h2] at he; omega
    · rw [h2, pos_self, pos_ne h1] at he; omega
    · rw [pos_ne h1, pos_ne h2] at he
      exact ihb (h.resolve_left h1) (h'.resolve_left h2) (by omega)

section Quad
variable {r y : V} {a b c : LSide V ι} (q : CleanQ r y a b c)
include q

/-- Where an exit lies whose track is not `r`. -/
theorem quad_a {p : ι} (h : p ∈ a.forget.exits) :
    (LSide.quad y a b c).dep p = 0 ∧ (LSide.quad y a b c).sd p = true := by
  simp [dep, sd, h]

theorem quad_c {p : ι} (h : p ∈ c.forget.exits) :
    (LSide.quad y a b c).dep p = 0 ∧ (LSide.quad y a b c).sd p = false := by
  have : p ∉ a.forget.exits := fun h' => q.xac p h' h
  simp [dep, sd, h, this]

theorem quad_b {p : ι} (h : p ∈ b.forget.exits) :
    (LSide.quad y a b c).dep p = b.dep p + 1 ∧ (LSide.quad y a b c).sd p = b.sd p := by
  have h1 : p ∉ a.forget.exits := fun h' => q.xab p h' h
  have h2 := q.xbc p h
  simp [dep, sd, h1, h2]

/-- An exit of a track named in `b` lies in `b`. -/
theorem ends_b {p : ι} {t : V} (h : (p, t) ∈ (LSide.quad y a b c).ends r) (ht : t ∈ b.labels) :
    (p, t) ∈ b.ends r := by
  simp only [ends, List.mem_append] at h
  rcases h with h | h | h
  · rcases a.ends_snd _ h with h1 | h1
    · exact absurd (h1 ▸ ht) q.yb
    · exact absurd ht (q.ab t h1)
  · exact h
  · rcases c.ends_snd _ h with h1 | h1
    · exact absurd (h1 ▸ ht) q.yb
    · exact absurd h1 (q.bc t ht)

theorem ends_a {p : ι} {t : V} (h : (p, t) ∈ (LSide.quad y a b c).ends r) (ht : t ∈ a.labels) :
    (p, t) ∈ a.ends y := by
  simp only [ends, List.mem_append] at h
  rcases h with h | h | h
  · exact h
  · rcases b.ends_snd _ h with h1 | h1
    · exact absurd (h1 ▸ ht) q.ra
    · exact absurd h1 (q.ab t ht)
  · rcases c.ends_snd _ h with h1 | h1
    · exact absurd (h1 ▸ ht) q.ca.r
    · exact absurd h1 (q.ac t ht)

theorem ends_c {p : ι} {t : V} (h : (p, t) ∈ (LSide.quad y a b c).ends r) (ht : t ∈ c.labels) :
    (p, t) ∈ c.ends y := by
  simp only [ends, List.mem_append] at h
  rcases h with h | h | h
  · rcases a.ends_snd _ h with h1 | h1
    · exact absurd (h1 ▸ ht) q.cc.r
    · exact absurd ht (q.ac t h1)
  · rcases b.ends_snd _ h with h1 | h1
    · exact absurd (h1 ▸ ht) q.rc
    · exact absurd ht (q.bc t h1)
  · exact h

theorem ends_y {p : ι} (h : (p, y) ∈ (LSide.quad y a b c).ends r) :
    (p, y) ∈ a.ends y ∨ (p, y) ∈ c.ends y := by
  simp only [ends, List.mem_append] at h
  rcases h with h | h | h
  · exact Or.inl h
  · rcases b.ends_snd _ h with h1 | h1
    · exact absurd h1.symm q.ry
    · exact absurd h1 q.yb
  · exact Or.inr h

end Quad

theorem dep_eq {A : LSide V ι} : ∀ {r : V}, Clean r A → ∀ {p : ι} {t : V},
    (p, t) ∈ A.ends r → t ∈ A.spine → A.dep p = A.pos t := by
  induction A with
  | closed => intro r _ p t h; simp [ends] at h
  | exit q => intro r _ p t _ h; simp [spine] at h
  | quad y a b c iha ihb ihc =>
    intro r h p t hp ht
    have q := h.q
    simp only [spine, List.mem_cons] at ht
    by_cases hty : t = y
    · subst hty
      rw [pos_self]
      rcases ends_y q hp with h1 | h1
      · exact (quad_a q (mem_exits h1)).1
      · exact (quad_c q (mem_exits h1)).1
    · have ht := ht.resolve_left hty
      have h1 := ends_b q hp (b.spine_sub t ht)
      rw [(quad_b q (mem_exits h1)).1, pos_ne hty, ihb q.cb h1 ht]

theorem side_ne {A : LSide V ι} : ∀ {r : V}, Clean r A → ∀ {p p' : ι} {t : V},
    (p, t) ∈ A.ends r → (p', t) ∈ A.ends r → t ∈ A.spine → p ≠ p' → A.sd p ≠ A.sd p' := by
  induction A with
  | closed => intro r _ p p' t h; simp [ends] at h
  | exit q => intro r _ p p' t _ _ h; simp [spine] at h
  | quad y a b c iha ihb ihc =>
    intro r h p p' t hp hp' ht hne
    have q := h.q
    simp only [spine, List.mem_cons] at ht
    by_cases hty : t = y
    · subst hty
      rcases ends_y q hp with h1 | h1 <;> rcases ends_y q hp' with h2 | h2
      · exact absurd (straight_unique q.ca.r h1 h2) hne
      · rw [(quad_a q (mem_exits h1)).2, (quad_c q (mem_exits h2)).2]; decide
      · rw [(quad_c q (mem_exits h1)).2, (quad_a q (mem_exits h2)).2]; decide
      · exact absurd (straight_unique q.cc.r h1 h2) hne
    · have ht := ht.resolve_left hty
      have h1 := ends_b q hp (b.spine_sub t ht)
      have h2 := ends_b q hp' (b.spine_sub t ht)
      rw [(quad_b q (mem_exits h1)).2, (quad_b q (mem_exits h2)).2]
      exact ihb q.cb h1 h2 ht hne

/-- A junction of a track `y'` named in `b` lies in `b`. -/
theorem junc_b {r y : V} {a b c : LSide V ι} (q : CleanQ r y a b c) {d : ℕ} {y' t : V}
    {st : Option Bool} (hy : y' ∈ b.labels) :
    ((y', t, st) ∈ (LSide.quad y a b c).juncs d r → (y', t, st) ∈ b.juncs 0 r) ∧
    ((t, y', st) ∈ (LSide.quad y a b c).juncs d r → (t, y', st) ∈ b.juncs 0 r) := by
  simp only [juncs, List.mem_cons, List.mem_append, Prod.mk.injEq]
  constructor
  · rintro (h | h | h | h)
    · exact absurd (h.1 ▸ hy) q.cb.r
    · rcases (a.juncs_mem _ _ h).1 with h1 | h1
      · exact absurd (h1 ▸ hy) q.yb
      · exact absurd hy (q.ab _ h1)
    · exact h
    · rcases (c.juncs_mem _ _ h).1 with h1 | h1
      · exact absurd (h1 ▸ hy) q.yb
      · exact absurd h1 (q.bc _ hy)
  · rintro (h | h | h | h)
    · exact absurd (h.2.1 ▸ hy) q.yb
    · exact absurd hy (q.ab _ (a.juncs_mem _ _ h).2)
    · exact h
    · exact absurd (c.juncs_mem _ _ h).2 (q.bc _ hy)

/-- A junction of the first crossing track `y` which is not the one with `r`. -/
theorem junc_y {r y : V} {a b c : LSide V ι} (q : CleanQ r y a b c) {d : ℕ} {t : V}
    {st st' : Option Bool} (hr : t ≠ r)
    (h : (y, t, st) ∈ (LSide.quad y a b c).juncs d r ∨
      (t, y, st') ∈ (LSide.quad y a b c).juncs d r) :
    (y, t, st) ∈ (LSide.quad y a b c).juncs d r ∧
      ((y, t, st) ∈ a.juncs 0 y ∨ (y, t, st) ∈ c.juncs 0 y) := by
  have h0 := h
  simp only [juncs, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
  rcases h with (h | h | h | h) | (h | h | h | h)
  · exact absurd h.1.symm q.ry
  · exact ⟨by simp only [juncs, List.mem_cons, List.mem_append]; tauto, Or.inl h⟩
  · rcases (b.juncs_mem _ _ h).1 with h1 | h1
    · exact absurd h1.symm q.ry
    · exact absurd h1 q.yb
  · exact ⟨by simp only [juncs, List.mem_cons, List.mem_append]; tauto, Or.inr h⟩
  · exact absurd h.1 hr
  · exact absurd (a.juncs_mem _ _ h).2 q.ca.r
  · exact absurd (b.juncs_mem _ _ h).2 q.yb
  · exact absurd (c.juncs_mem _ _ h).2 q.cc.r

theorem dep_far {A : LSide V ι} : ∀ {d : ℕ} {r : V}, Clean r A → ∀ {p : ι} {y' t : V}
    {st st' : Option Bool}, y' ∈ A.spine →
    ((y', t, st) ∈ A.juncs d r ∨ (t, y', st') ∈ A.juncs d r) → t ≠ r → (p, t) ∈ A.ends r →
    A.dep p = A.pos y' := by
  induction A with
  | closed => intro d r _ p y' t st st' h; simp [spine] at h
  | exit q => intro d r _ p y' t st st' h; simp [spine] at h
  | quad y a b c iha ihb ihc =>
    intro d r h p y' t st st' hy hj hr hp
    have q := h.q
    simp only [spine, List.mem_cons] at hy
    by_cases hyy : y' = y
    · subst hyy
      rw [pos_self]
      rcases (junc_y q hr hj).2 with h1 | h1
      · exact (quad_a q (mem_exits (ends_a q hp (a.juncs_mem _ _ h1).2))).1
      · exact (quad_c q (mem_exits (ends_c q hp (c.juncs_mem _ _ h1).2))).1
    · have hy := hy.resolve_left hyy
      have hyb := b.spine_sub _ hy
      have hj' : (y', t, st) ∈ b.juncs 0 r ∨ (t, y', st') ∈ b.juncs 0 r :=
        hj.imp (junc_b q hyb).1 (junc_b q hyb).2
      have htb : t ∈ b.labels := by
        rcases hj' with h1 | h1
        · exact (b.juncs_mem _ _ h1).2
        · exact (b.juncs_mem _ _ h1).1.resolve_left hr
      have h1 := ends_b q hp htb
      rw [(quad_b q (mem_exits h1)).1, pos_ne hyy, ihb q.cb hy hj' hr h1]

/-- A track that enters `A` cannot have an exit and a closed end in `A`. -/
theorem not_both {A : LSide V ι} {r : V} (h : Clean r A) (hc : A.forget.AtMostOneClosed 0)
    {p : ι} {t : V} (h1 : (p, r) ∈ A.ends r) (h2 : (r, t, some false) ∈ A.juncs 0 r) : False := by
  have h3 := A.ends_count 0 r h.r hc
  have h4 : 0 < (A.ends r).countP (fun e => decide (e.2 = r)) :=
    List.countP_pos_iff.2 ⟨_, h1, by simp⟩
  have h5 : 0 < (A.juncs 0 r).countP (fun j => decide (j.1 = r ∧ j.2.2 = some false)) :=
    List.countP_pos_iff.2 ⟨_, h2, by simp⟩
  omega

theorem side_far {A : LSide V ι} : ∀ {d : ℕ} {r : V}, Clean r A → A.forget.AtMostOneClosed d →
    ∀ {p p' : ι} {y' t : V}, y' ∈ A.spine →
    ((y', t, some false) ∈ A.juncs d r ∨ (t, y', some true) ∈ A.juncs d r) → t ≠ r →
    (p, y') ∈ A.ends r → (p', t) ∈ A.ends r → A.sd p ≠ A.sd p' := by
  induction A with
  | closed => intro d r _ _ p p' y' t h; simp [spine] at h
  | exit q => intro d r _ _ p p' y' t h; simp [spine] at h
  | quad y a b c iha ihb ihc =>
    intro d r h hc p p' y' t hy hj hr hp hp'
    have q := h.q
    obtain ⟨_, hca, hcb, hcc⟩ := hc
    simp only [spine, List.mem_cons] at hy
    by_cases hyy : y' = y
    · subst hyy
      rcases (junc_y q hr hj).2 with h1 | h1
      · have h2 := ends_a q hp' (a.juncs_mem _ _ h1).2
        rw [(quad_a q (mem_exits h2)).2]
        rcases ends_y q hp with h3 | h3
        · exact (not_both q.ca hca h3 h1).elim
        · rw [(quad_c q (mem_exits h3)).2]; decide
      · have h2 := ends_c q hp' (c.juncs_mem _ _ h1).2
        rw [(quad_c q (mem_exits h2)).2]
        rcases ends_y q hp with h3 | h3
        · rw [(quad_a q (mem_exits h3)).2]; decide
        · exact (not_both q.cc hcc h3 h1).elim
    · have hy := hy.resolve_left hyy
      have hyb := b.spine_sub _ hy
      have hj' : (y', t, some false) ∈ b.juncs 0 r ∨ (t, y', some true) ∈ b.juncs 0 r :=
        hj.imp (junc_b q hyb).1 (junc_b q hyb).2
      have htb : t ∈ b.labels := by
        rcases hj' with h1 | h1
        · exact (b.juncs_mem _ _ h1).2
        · exact (b.juncs_mem _ _ h1).1.resolve_left hr
      have h1 := ends_b q hp hyb
      have h2 := ends_b q hp' htb
      rw [(quad_b q (mem_exits h1)).2, (quad_b q (mem_exits h2)).2]
      exact ihb q.cb hcb hy hj' hr h1 h2

theorem isClosed_of_spine {A : LSide V ι} {y : V} (h : y ∈ A.spine) : A.forget.isClosed = 0 := by
  cases A with
  | closed => simp [spine] at h
  | exit p => simp [spine] at h
  | quad _ _ _ _ => rfl

/-- If `r` ends closed at a crossing inside `A`, this is the last crossing. -/
theorem last_cross {A : LSide V ι} : ∀ {r : V}, Clean r A → ∀ {t : V},
    (r, t, some false) ∈ A.juncs 0 r → ∀ y ∈ A.spine, A.pos y ≤ A.pos t := by
  induction A with
  | closed => intro r _ t h; simp [juncs] at h
  | exit q => intro r _ t h; simp [juncs] at h
  | quad y0 a b c iha ihb ihc =>
    intro r h t ht y hy
    have q := h.q
    simp only [spine, List.mem_cons] at hy
    by_cases hy0 : y = y0
    · rw [hy0, pos_self]; exact Nat.zero_le _
    have hy := hy.resolve_left hy0
    by_cases ht0 : t = y0
    · -- then `b` is closed, so there is no further crossing
      exfalso
      subst ht0
      simp only [juncs, List.mem_cons, List.mem_append, Prod.mk.injEq, true_and] at ht
      rcases ht with h1 | h1 | h1 | h1
      · have hb : b.forget.isClosed = 0 := isClosed_of_spine (hy.resolve_left hy0)
        unfold stat at h1
        rw [hb] at h1
        split_ifs at h1 <;> simp_all
      · exact q.ca.r (a.juncs_mem _ _ h1).2
      · exact q.yb (b.juncs_mem _ _ h1).2
      · exact q.cc.r (c.juncs_mem _ _ h1).2
    · have htm : t ∈ (LSide.quad y0 a b c).spine := (mem_spine h).2 ⟨_, ht⟩
      simp only [spine, List.mem_cons] at htm
      have htb := b.spine_sub _ (htm.resolve_left ht0)
      have h1 := (junc_b q htb).2 ht
      rw [pos_ne hy0, pos_ne ht0]
      exact Nat.succ_le_succ (ihb q.cb h1 y hy)

/-- If `r` ends closed at a crossing, this is the first or the last crossing. -/
theorem extreme {A : LSide V ι} {d : ℕ} {r : V} (h : Clean r A) {t : V}
    (ht : (r, t, some false) ∈ A.juncs d r) :
    (∀ y ∈ A.spine, A.pos t ≤ A.pos y) ∨ (∀ y ∈ A.spine, A.pos y ≤ A.pos t) := by
  cases A with
  | closed => simp [juncs] at ht
  | exit q => simp [juncs] at ht
  | quad y0 a b c =>
    have q := h.q
    by_cases ht0 : t = y0
    · left; intro y _; rw [ht0, pos_self]; exact Nat.zero_le _
    · right
      have htm : t ∈ (LSide.quad y0 a b c).spine := (mem_spine h).2 ⟨_, ht⟩
      simp only [spine, List.mem_cons] at htm
      have htb := b.spine_sub _ (htm.resolve_left ht0)
      have h1 := (junc_b q htb).2 ht
      intro y hy
      simp only [spine, List.mem_cons] at hy
      by_cases hy0 : y = y0
      · rw [hy0, pos_self]; exact Nat.zero_le _
      · rw [pos_ne hy0, pos_ne ht0]
        exact Nat.succ_le_succ (last_cross q.cb h1 y (hy.resolve_left hy0))

/-! ## The order of the exits -/

theorem dep_le {A : LSide V ι} : ∀ {p : ι}, A.dep p ≤ A.len := by
  induction A with
  | closed => intros; exact le_rfl
  | exit q => intros; exact le_rfl
  | quad y a b c iha ihb ihc =>
    intro p
    simp only [dep, len]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ihb

/-- the key of `Spine`, with the number `T` for the depth of the end of `r` -/
def keyT (A : LSide V ι) (T : ℕ) (p : ι) : ℕ := if A.sd p then A.dep p else 2 * T - A.dep p

theorem key_order {A : LSide V ι} : ∀ {r : V}, Clean r A → ∀ {T : ℕ}, A.len ≤ T → ∀ {p q : ι}
    {t u : V}, (p, t) ∈ A.ends r → (q, u) ∈ A.ends r → t ≠ r → u ≠ r →
    A.keyT T p < A.keyT T q → A.forget.exits.idxOf p < A.forget.exits.idxOf q := by
  induction A with
  | closed => intro r _ T _ p q t u h; simp [ends] at h
  | exit x =>
    intro r _ T _ p q t u h _ ht
    simp only [ends, List.mem_singleton, Prod.mk.injEq] at h
    exact absurd h.2 ht
  | quad y a b c iha ihb ihc =>
    intro r h T hT p q t u hp hq ht hu hk
    have Q := h.q
    have ka : ∀ x ∈ a.forget.exits, (LSide.quad y a b c).keyT T x = 0 := by
      intro x hx; simp [keyT, (quad_a Q hx).1, (quad_a Q hx).2]
    have kc : ∀ x ∈ c.forget.exits, (LSide.quad y a b c).keyT T x = 2 * T := by
      intro x hx; simp [keyT, (quad_c Q hx).1, (quad_c Q hx).2]
    have hlen : b.len + 1 ≤ T := hT
    have kb : ∀ x ∈ b.forget.exits, (LSide.quad y a b c).keyT T x = b.keyT (T - 1) x + 1 := by
      intro x hx
      have h1 : b.dep x ≤ b.len := dep_le
      simp only [keyT, (quad_b Q hx).1, (quad_b Q hx).2]
      split_ifs
      · rfl
      · omega
    have kle : ∀ x, (LSide.quad y a b c).keyT T x ≤ 2 * T := by
      intro x
      have h1 : (LSide.quad y a b c).dep x ≤ (LSide.quad y a b c).len := dep_le
      have h2 : (LSide.quad y a b c).len ≤ T := hT
      simp only [keyT]
      split_ifs <;> omega
    have hp0 := mem_exits hp
    have hq0 := mem_exits hq
    simp only [forget, Side.exits, List.mem_append] at hp0 hq0
    simp only [forget, Side.exits]
    -- places in the list
    have ia : ∀ x ∈ a.forget.exits, (a.forget.exits ++ (b.forget.exits ++ c.forget.exits)).idxOf x
        < a.forget.exits.length := by
      intro x hx
      rw [List.idxOf_append_of_mem hx]
      exact List.idxOf_lt_length_of_mem hx
    have ib : ∀ x ∈ b.forget.exits, (a.forget.exits ++ (b.forget.exits ++ c.forget.exits)).idxOf x
        = a.forget.exits.length + b.forget.exits.idxOf x := by
      intro x hx
      rw [List.idxOf_append_of_notMem (fun h' => Q.xab x h' hx), List.idxOf_append_of_mem hx]
    have ic : ∀ x ∈ c.forget.exits, a.forget.exits.length + b.forget.exits.length ≤
        (a.forget.exits ++ (b.forget.exits ++ c.forget.exits)).idxOf x := by
      intro x hx
      rw [List.idxOf_append_of_notMem (fun h' => Q.xac x h' hx),
        List.idxOf_append_of_notMem (fun h' => Q.xbc x h' hx)]
      omega
    rcases hp0 with hp0 | hp0 | hp0
    · have h1 := ia p hp0
      rcases hq0 with hq0 | hq0 | hq0
      · rw [ka p hp0, ka q hq0] at hk; omega
      · rw [ib q hq0]; omega
      · have := ic q hq0; omega
    · have h1 := ib p hp0
      rcases hq0 with hq0 | hq0 | hq0
      · rw [ka q hq0] at hk; omega
      · rw [kb p hp0, kb q hq0] at hk
        have hb : ∀ {x : ι} {v : V}, (x, v) ∈ (LSide.quad y a b c).ends r → x ∈ b.forget.exits →
            (x, v) ∈ b.ends r := by
          intro x v hx hxb
          simp only [ends, List.mem_append] at hx
          rcases hx with hx | hx | hx
          · exact absurd hxb (Q.xab x (mem_exits hx))
          · exact hx
          · exact absurd (mem_exits hx) (Q.xbc x hxb)
        have := ihb Q.cb (T := T - 1) (by omega) (hb hp hp0) (hb hq hq0) ht hu (by omega)
        rw [h1, ib q hq0]
        omega
      · have h2 := ic q hq0
        have h3 := List.idxOf_lt_length_of_mem hp0
        omega
    · rw [kc p hp0] at hk
      have := kle q
      omega

end LSide

/-- A list whose elements stand in `l` in this order is a sublist. -/
theorem sublist_of_idxOf {α : Type*} : ∀ (l L : List α), (∀ x ∈ L, x ∈ l) →
    L.Pairwise (fun x y => l.idxOf x < l.idxOf y) → L.Sublist l := by
  intro l
  induction l with
  | nil =>
    intro L h _
    cases L with
    | nil => exact .slnil
    | cons x L => simpa using h x (by simp)
  | cons x l ih =>
    intro L h hp
    cases L with
    | nil => exact List.nil_sublist _
    | cons y L =>
      rw [List.pairwise_cons] at hp
      have hs : ∀ z, z ≠ x → (x :: l).idxOf z = l.idxOf z + 1 := fun z hz =>
        List.idxOf_cons_ne _ (Ne.symm hz)
      have hL : ∀ z ∈ L, z ≠ x := by
        rintro z hz rfl
        have := hp.1 z hz
        rw [List.idxOf_cons_self] at this
        omega
      have hLp : L.Pairwise (fun x y => l.idxOf x < l.idxOf y) := by
        refine hp.2.imp_of_mem ?_
        intro u v hu hv huv
        rw [hs u (hL u hu), hs v (hL v hv)] at huv
        omega
      have hLl : ∀ z ∈ L, z ∈ l := fun z hz =>
        (List.mem_cons.1 (h z (List.mem_cons_of_mem _ hz))).resolve_left (hL z hz)
      by_cases hyx : y = x
      · subst hyx
        exact (ih L hLl hLp).cons_cons y
      · refine List.Sublist.cons x (ih (y :: L) ?_ ?_)
        · intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact (List.mem_cons.1 (h z (by simp))).resolve_left hyx
          · exact hLl z hz
        · rw [List.pairwise_cons]
          refine ⟨fun z hz => ?_, hLp⟩
          have := hp.1 z hz
          rw [hs y hyx, hs z (hL z hz)] at this
          omega

/-- "Do not cross" does not depend on the place where the boundary is cut open. -/
theorem nc_rotate {ι β : Type*} {blk : ι → β} {l l' : List ι} (h : l.IsRotated l')
    (hl : ∀ p q p' q', [p, q, p', q'].Sublist l → blk p = blk p' → blk q = blk q' →
      blk p = blk q) :
    ∀ p q p' q', [p, q, p', q'].Sublist l' → blk p = blk p' → blk q = blk q' → blk p = blk q := by
  obtain ⟨n, hn⟩ := h
  have key : ∀ l1 l2 : List ι, l = l1 ++ l2 → l' = l2 ++ l1 →
      ∀ p q p' q', [p, q, p', q'].Sublist l' → blk p = blk p' → blk q = blk q' →
        blk p = blk q := by
    rintro l1 l2 rfl rfl p q p' q' hs h1 h2
    rw [List.sublist_append_iff] at hs
    obtain ⟨u, v, h3, h4, h5⟩ := hs
    have h6 := h5.append h4
    match u, h3 with
    | [], h3 =>
      simp only [List.nil_append] at h3; subst h3
      exact hl p q p' q' (by simpa using h6) h1 h2
    | [x], h3 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact (hl q p' q' p (by simpa using h6) h2 h1.symm).symm ▸ h1
    | [x, y], h3 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact h1.trans ((hl p' q' p q (by simpa using h6) h1.symm h2.symm).trans h2.symm)
    | [x, y, z], h3 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h3
      exact (hl q' p q p' (by simpa using h6) h2.symm h1).symm.trans h2.symm
    | [x, y, z, w], h3 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h3
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h3
      exact hl p q p' q' (by simpa using h6) h1 h2
    | _ :: _ :: _ :: _ :: _ :: _, h3 => simp at h3
  refine key (l.take (n % l.length)) (l.drop (n % l.length)) (List.take_append_drop _ _).symm ?_
  rw [← hn, List.rotate_eq_drop_append_take_mod]

end RightAngle
