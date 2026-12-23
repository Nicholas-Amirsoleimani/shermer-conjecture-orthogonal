module

public import RightAngle.Reroot

/-! # From colours of tracks to colours of corners (section 2), and the case without four-way -/

@[expose] public section

open Finset Classical

noncomputable section

namespace RightAngle

/-! ## Pairs of colours -/

theorem compl_pair : ∀ u v x w : Col, [u, v, x, w].Nodup → ({u, v} : Finset Col)ᶜ = {w, x} := by
  decide +kernel

theorem corners_nodup : ∀ u v y : Col, u + v ≠ 0 → y ≠ 0 → y ≠ u + v →
    [u, v, v + y, u + y].Nodup := by decide +kernel

theorem sameAxis_iff_aux : ∀ u v x w : Col, u ≠ v → x ≠ w →
    ((({x, w} : Finset Col) = {u, v} ∨ ({x, w} : Finset Col) = {u, v}ᶜ) ↔ u + v = x + w) := by
  decide +kernel

theorem sameAxis_iff {u v x w : Col} (h : u ≠ v) (h' : x ≠ w) :
    SameAxis {u, v} {x, w} ↔ u + v = x + w := sameAxis_iff_aux u v x w h h'

/-- `n` times the complement. -/
def turn (n : ℕ) (s : Finset Col) : Finset Col := if Even n then s else sᶜ

theorem turn_zero (s : Finset Col) : turn 0 s = s := by simp [turn]

theorem turn_succ (n : ℕ) (s : Finset Col) : turn (n + 1) s = turn n sᶜ := by
  unfold turn
  rcases Nat.even_or_odd n with h | h
  · have : ¬ Even (n + 1) := by rw [Nat.even_add_one]; simpa using h
    rw [ite_eq_right this, ite_eq_left h]
  · have h2 : Even (n + 1) := h.add_one
    rw [ite_eq_left h2, ite_eq_right (Nat.not_even_iff_odd.2 h), compl_compl]

theorem turn_turn (n m : ℕ) (s : Finset Col) : turn n (turn m s) = turn (n + m) s := by
  induction n generalizing s m with
  | zero => rw [turn_zero, zero_add]
  | succ n ih =>
    have : (turn m s)ᶜ = turn (m + 1) s := by
      rw [turn_succ]
      unfold turn
      split_ifs <;> simp
    rw [turn_succ, this, ih, show n + (m + 1) = n + 1 + m by omega]

theorem turn_double (n : ℕ) (s : Finset Col) : turn (n + n) s = s := by
  unfold turn
  rw [ite_eq_left (Even.add_self n)]

namespace LSide
variable {V ι : Type*}

theorem Rain.congr {phi : V → Col} {g g' : ι → Finset Col} {A : LSide V ι} :
    ∀ {r : V} {u v : Col}, A.Rain phi g r u v → (∀ p ∈ A.forget.exits, g' p = g p) →
      A.Rain phi g' r u v := by
  induction A with
  | closed => intros; trivial
  | exit p =>
    intro r u v h h'
    have : g p = {u, v} := h
    show g' p = {u, v}
    rw [h' p (by simp [forget, Side.exits]), this]
  | quad y a b c iha ihb ihc =>
    rintro r u v ⟨x, w, h1, h2, h3, h4, h5⟩ h'
    simp only [forget, Side.exits, List.mem_append] at h'
    exact ⟨x, w, h1, h2, iha h3 fun p hp => h' p (by tauto), ihb h4 fun p hp => h' p (by tauto),
      ihc h5 fun p hp => h' p (by tauto)⟩

theorem exists_rain (phi : V → Col) (A : LSide V ι) : ∀ (d : ℕ) (r : V) (u v : Col),
    u + v = phi r → phi r ≠ 0 → (∀ t ∈ A.labels, phi t ≠ 0) →
    (∀ j ∈ A.juncs d r, phi j.1 ≠ phi j.2.1) → A.forget.exits.Nodup →
    ∃ g, A.Rain phi g r u v := by
  induction A with
  | closed => intros; exact ⟨fun _ => ∅, trivial⟩
  | exit p => intro d r u v _ _ _ _ _; exact ⟨fun _ => {u, v}, rfl⟩
  | quad y a b c iha ihb ihc =>
    intro d r u v huv hr hl hj hn
    simp only [labels, List.mem_cons, List.mem_append] at hl
    simp only [juncs, List.mem_cons, List.mem_append] at hj
    simp only [forget, Side.exits, List.nodup_append] at hn
    have hy : phi y ≠ 0 := hl y (Or.inl rfl)
    have hry : phi r ≠ phi y := hj _ (Or.inl rfl)
    have h1 := corners_nodup u v (phi y) (by rw [huv]; exact hr) hy (by rw [huv]; exact hry.symm)
    have h2 := col_four _ _ _ _ h1
    have h3 : v + (v + phi y) = phi y := by rw [← add_assoc, col_add_self, zero_add]
    have h4 : u + (u + phi y) = phi y := by rw [← add_assoc, col_add_self, zero_add]
    obtain ⟨ga, ha⟩ := iha 0 y (v + phi y) v (by rw [add_comm]; exact h3) hy
      (fun t ht => hl t (by tauto)) (fun j h => hj j (by tauto)) hn.1
    obtain ⟨gb, hb⟩ := ihb 0 r (u + phi y) (v + phi y) (by rw [add_comm, h2, huv]) hr
      (fun t ht => hl t (by tauto)) (fun j h => hj j (by tauto)) hn.2.1.1
    obtain ⟨gc, hc⟩ := ihc 0 y u (u + phi y) h4 hy
      (fun t ht => hl t (by tauto)) (fun j h => hj j (by tauto)) hn.2.1.2.1
    refine ⟨fun p => if p ∈ a.forget.exits then ga p else if p ∈ b.forget.exits then gb p
      else gc p, _, _, h1, h3, ha.congr ?_, hb.congr ?_, hc.congr ?_⟩
    · intro p hp
      simp only [hp, ite_true]
    · intro p hp
      have : p ∉ a.forget.exits := fun h =>
        hn.2.2 p h p (List.mem_append_left _ hp) rfl
      simp only [hp, this, ite_true, ite_false]
    · intro p hp
      have h5 : p ∉ a.forget.exits := fun h =>
        hn.2.2 p h p (List.mem_append_right _ hp) rfl
      have h6 : p ∉ b.forget.exits := fun h => hn.2.1.2.2 p h p hp rfl
      simp only [h5, h6, ite_false]

/-- The pair at an exit has the axis of its track. -/
theorem Rain.axis {phi : V → Col} {g : ι → Finset Col} {A : LSide V ι} :
    ∀ {r : V} {u v : Col}, A.Rain phi g r u v → u ≠ v → u + v = phi r → ∀ {p : ι} {t : V},
      (p, t) ∈ A.ends r → ∃ x w, x ≠ w ∧ g p = {x, w} ∧ x + w = phi t := by
  induction A with
  | closed => intro r u v _ _ _ p t h; simp [ends] at h
  | exit q =>
    intro r u v h h1 h2 p t h3
    simp only [ends, List.mem_singleton, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨u, v, h1, h, h2⟩
  | quad y a b c iha ihb ihc =>
    rintro r u v ⟨x, w, h1, h2, h3, h4, h5⟩ huv hr p t hp
    have h6 := col_four _ _ _ _ h1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    simp only [ends, List.mem_append] at hp
    rcases hp with hp | hp | hp
    · exact iha h3 (by tauto) (by rw [add_comm]; exact h2) hp
    · exact ihb h4 (by tauto) (by rw [add_comm, h6, hr]) hp
    · refine ihc h5 (by tauto) ?_ hp
      rw [← h2]
      have : ∀ u v x w : Col, x + w = u + v → u + w = v + x := by decide
      exact this _ _ _ _ h6

/-- The exit at the end of the way straight ahead. -/
theorem straight_exit {phi : V → Col} {g : ι → Finset Col} {A : LSide V ι} :
    ∀ {r : V} {u v : Col}, r ∉ A.labels → A.Rain phi g r u v → ∀ {p : ι}, (p, r) ∈ A.ends r →
      ∃ n, A.forget.Way p n ∧ g p = turn n {u, v} := by
  induction A with
  | closed => intro r u v _ _ p h; simp [ends] at h
  | exit q =>
    intro r u v _ h p hp
    simp only [ends, List.mem_singleton, Prod.mk.injEq, and_true] at hp
    subst hp
    exact ⟨0, .here _, by rw [turn_zero]; exact h⟩
  | quad y a b c iha ihb ihc =>
    rintro r u v hr ⟨x, w, h1, h2, h3, h4, h5⟩ p hp
    simp only [labels, List.mem_cons, List.mem_append, not_or] at hr
    simp only [ends, List.mem_append] at hp
    have hp : (p, r) ∈ b.ends r := by
      rcases hp with hp | hp | hp
      · rcases a.ends_snd _ hp with h | h <;> tauto
      · exact hp
      · rcases c.ends_snd _ hp with h | h <;> tauto
    obtain ⟨n, h6, h7⟩ := ihb hr.2.2.1 h4 hp
    exact ⟨n + 1, .straight h6, by rw [h7, turn_succ, compl_pair _ _ _ _ h1]⟩

theorem straight_unique {A : LSide V ι} : ∀ {r : V}, r ∉ A.labels → ∀ {p q : ι},
    (p, r) ∈ A.ends r → (q, r) ∈ A.ends r → p = q := by
  induction A with
  | closed => intro r _ p q h; simp [ends] at h
  | exit q =>
    intro r _ p p' hp hp'
    simp only [ends, List.mem_singleton, Prod.mk.injEq, and_true] at hp hp'
    rw [hp, hp']
  | quad y a b c iha ihb ihc =>
    intro r hr p q hp hq
    simp only [labels, List.mem_cons, List.mem_append, not_or] at hr
    simp only [ends, List.mem_append] at hp hq
    have h : ∀ p, (p, r) ∈ a.ends y ∨ (p, r) ∈ b.ends r ∨ (p, r) ∈ c.ends y →
        (p, r) ∈ b.ends r := by
      intro p hp
      rcases hp with hp | hp | hp
      · rcases a.ends_snd _ hp with h | h <;> tauto
      · exact hp
      · rcases c.ends_snd _ hp with h | h <;> tauto
    exact ihb hr.2.2.1 (h p hp) (h q hq)

end LSide

namespace LTree
variable {V ι β : Type*}

/-- Every proper colouring of the tracks comes from the corners. -/
theorem exists_rain (K : LTree V ι) (h : K.Ok) (phi : V → Col) (h0 : ∀ t ∈ K.tracks, phi t ≠ 0)
    (h1 : ∀ t u st, K.Jx t u st → phi t ≠ phi u) : ∃ g, K.Rain phi g := by
  have h2 : ∀ j ∈ K.juncs, phi j.1 ≠ phi j.2.1 := fun j hj => h1 _ _ _ (Or.inl hj)
  simp only [juncs, List.mem_append] at h2
  simp only [tracks, List.mem_cons, List.mem_append] at h0
  have h3 := h.exits
  simp only [forget, QuadTree.exits, List.nodup_append] at h3
  have hr := h0 K.r (Or.inl rfl)
  obtain ⟨g1, h4⟩ := K.one.exists_rain phi _ K.r 0 (phi K.r) (zero_add _) hr
    (fun t ht => h0 t (by tauto)) (fun j hj => h2 j (Or.inl hj)) h3.1
  obtain ⟨g2, h5⟩ := K.two.exists_rain phi _ K.r (phi K.r) 0 (add_zero _) hr
    (fun t ht => h0 t (by tauto)) (fun j hj => h2 j (Or.inr hj)) h3.2.1
  refine ⟨fun p => if p ∈ K.one.forget.exits then g1 p else g2 p, 0, phi K.r, hr.symm,
    zero_add _, h4.congr ?_, h5.congr ?_⟩
  · intro p hp
    simp only [hp, ite_true]
  · intro p hp
    have : p ∉ K.one.forget.exits := fun h => h3.2.2 p h p hp rfl
    simp only [this, ite_false]

theorem Rain.axis {K : LTree V ι} {phi : V → Col} {g : ι → Finset Col} (h : K.Rain phi g)
    {p : ι} {t : V} (hp : (p, t) ∈ K.ends) : ∃ x w, x ≠ w ∧ g p = {x, w} ∧ x + w = phi t := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := h
  simp only [ends, List.mem_append] at hp
  rcases hp with hp | hp
  · exact h3.axis h1 h2 hp
  · exact h4.axis h1.symm (by rw [add_comm]; exact h2) hp

theorem RtPlus.same {K K' : LTree V ι} (s : Same K K') {g : ι → Finset Col} {p q : ι}
    (h : K'.forget.RtPlus g p q) : K.forget.RtPlus g p q := by
  obtain ⟨n, h1, h2⟩ := h
  exact ⟨n, s.between _ _ _ h1, h2⟩

/-- **(2.1)** The two ends of one track have `Rt = +1`. -/
theorem rtPlus_track {K : LTree V ι} (h : K.Ok) {phi : V → Col} {g : ι → Finset Col}
    (hg : K.Rain phi g) {p q : ι} {t : V} (hp : (p, t) ∈ K.ends) (hq : (q, t) ∈ K.ends)
    (hpq : p ≠ q) : K.forget.RtPlus g p q := by
  obtain ⟨K', s, rfl⟩ := K.exists_root h.closed (K.ends_snd hp)
  refine RtPlus.same s ?_
  replace hp := s.ends.mem_iff.2 hp
  replace hq := s.ends.mem_iff.2 hq
  replace h := h.same s
  replace hg := s.rain _ _ hg
  clear s K
  have h3 := (List.nodup_cons.1 h.tracks).1
  rw [List.mem_append, not_or] at h3
  obtain ⟨u, v, h1, h2, h4, h5⟩ := hg
  simp only [ends, List.mem_append] at hp hq
  have key : ∀ (n m : ℕ) (s a b : Finset Col), a = turn n s → b = turn m s →
      (if Even (n + m) then b = a else b = aᶜ) := by
    rintro n m s a b rfl rfl
    have h6 : turn m s = turn (n + m) (turn n s) := by
      rw [turn_turn, show n + m + n = m + (n + n) by omega, ← turn_turn, turn_double]
    rw [h6]
    unfold turn
    split_ifs <;> simp
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact absurd (LSide.straight_unique h3.1 hp hq) hpq
  · obtain ⟨n, h6, h7⟩ := LSide.straight_exit h3.1 h4 hp
    obtain ⟨m, h8, h9⟩ := LSide.straight_exit h3.2 h5 hq
    rw [Finset.pair_comm] at h9
    exact ⟨n + m, .across h6 h8, key _ _ _ _ _ h7 h9⟩
  · obtain ⟨n, h6, h7⟩ := LSide.straight_exit h3.2 h5 hp
    obtain ⟨m, h8, h9⟩ := LSide.straight_exit h3.1 h4 hq
    rw [Finset.pair_comm] at h7
    exact ⟨n + m, .back h6 h8, key _ _ _ _ _ h7 h9⟩
  · exact absurd (LSide.straight_unique h3.2 hp hq) hpq

/-- A block which is good for the colours of the tracks is good. -/
theorem good_of_goodB {K : LTree V ι} (h : K.Ok) (h1 : K.forget.fourWays ≤ 1) {phi : V → Col}
    {g : ι → Finset Col} (hg : K.Rain phi g) (blk : ι → β) (b : β)
    (hb : ((K.sys h h1).occ blk).GoodB (K.forget.RtPlus g) phi b) :
    K.forget.Good g (K.forget.block blk b) := by
  have hax : ∀ p ∈ K.forget.exits, ∀ q ∈ K.forget.exits,
      SameAxis (g p) (g q) ↔ phi (K.trk p) = phi (K.trk q) := by
    intro p hp q hq
    obtain ⟨u, v, h1, h2, h3⟩ := hg.axis (trk_mem h hp)
    obtain ⟨x, w, h4, h5, h6⟩ := hg.axis (trk_mem h hq)
    rw [h2, h5, sameAxis_iff h1 h4, h3, h6]
  have hE : ∀ p, p ∈ ((K.sys h h1).occ blk).E ↔ p ∈ K.forget.exits := fun p =>
    List.mem_toFinset
  have hB : ∀ p, p ∈ K.forget.block blk b ↔ p ∈ K.forget.exits ∧ blk p = b := by
    intro p; unfold QuadTree.block; rw [mem_filter, List.mem_toFinset]
  rcases hb with hb | ⟨p, hp, q, hq, hpq, hpb, hqb, h2, h3, h4⟩
  · left
    by_contra hc
    push Not at hc
    apply hb
    have hS : ((K.sys h h1).occ blk).S phi b = ∑ p ∈ K.forget.block blk b, phi (K.trk p) := by
      unfold Occ.S
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      rw [hB, mem_filter, hE]
      exact Iff.rfl
    rw [hS, ← Finset.sum_fiberwise (g := fun p => phi (K.trk p))]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => c) fun p hp => (mem_filter.1 hp).2, Finset.sum_const,
      col_nsmul]
    by_cases hne : ((K.forget.block blk b).filter fun p => phi (K.trk p) = c).Nonempty
    · obtain ⟨p, hp⟩ := hne
      obtain ⟨hp1, rfl⟩ := mem_filter.1 hp
      have := hc p hp1
      rw [ite_eq_right]
      rw [Nat.not_odd_iff_even]
      have h9 : ((K.forget.block blk b).filter fun q => phi (K.trk q) = phi (K.trk p)) =
          (K.forget.block blk b).filter fun q => SameAxis (g p) (g q) := by
        ext q
        simp only [mem_filter]
        refine and_congr_right fun hq => ?_
        rw [hax p ((hB p).1 hp1).1 q ((hB q).1 hq).1]
        exact eq_comm
      rw [h9]
      exact this
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp
  · right
    rw [hE] at hp hq
    refine ⟨p, (hB p).2 ⟨hp, hpb⟩, q, (hB q).2 ⟨hq, hqb⟩, hpq, (hax p hp q hq).2 h2, ?_, h4⟩
    intro r hr hpr
    obtain ⟨hr1, hr2⟩ := (hB r).1 hr
    exact h3 r ((hE r).2 hr1) hr2 ((hax p hp r hr1).1 hpr).symm

/-- Names for the tracks. -/
theorem _root_.RightAngle.LSide.exists_labels (A : Side ι) : ∀ n : ℕ, ∃ (L : LSide ℕ ι) (m : ℕ),
    L.forget = A ∧ L.labels.Nodup ∧ n ≤ m ∧ ∀ t ∈ L.labels, n ≤ t ∧ t < m := by
  induction A with
  | closed => intro n; exact ⟨.closed, n, rfl, List.nodup_nil, le_rfl, by simp [LSide.labels]⟩
  | exit p => intro n; exact ⟨.exit p, n, rfl, List.nodup_nil, le_rfl, by simp [LSide.labels]⟩
  | quad a b c iha ihb ihc =>
    intro n
    obtain ⟨La, ma, rfl, a2, a3, a4⟩ := iha (n + 1)
    obtain ⟨Lb, mb, rfl, b2, b3, b4⟩ := ihb ma
    obtain ⟨Lc, mc, rfl, c2, c3, c4⟩ := ihc mb
    refine ⟨.quad n La Lb Lc, mc, rfl, ?_, by omega, ?_⟩
    · simp only [LSide.labels, List.nodup_cons, List.mem_append, List.nodup_append, not_or]
      refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, a2, ⟨b2, c2, ?_⟩, ?_⟩
      · have := a4 _ h; omega
      · have := b4 _ h; omega
      · have := c4 _ h; omega
      · intro x hx y hy
        have := b4 _ hx; have := c4 _ hy; omega
      · intro x hx y hy
        have := a4 _ hx
        rcases hy with hy | hy
        · have := b4 _ hy; omega
        · have := c4 _ hy; omega
    · intro t ht
      simp only [LSide.labels, List.mem_cons, List.mem_append] at ht
      rcases ht with h | h | h | h
      · omega
      · have := a4 _ h; omega
      · have := b4 _ h; omega
      · have := c4 _ h; omega

theorem exists_names (K : QuadTree ι) (h : K.exits.Nodup) (h1 : K.AtMostOneClosed) :
    ∃ L : LTree ℕ ι, L.forget = K ∧ L.Ok := by
  obtain ⟨A, m, a1, a2, a3, a4⟩ := LSide.exists_labels K.one 1
  obtain ⟨B, m', b1, b2, b3, b4⟩ := LSide.exists_labels K.two m
  have hK : (LTree.mk 0 A B).forget = K := by
    unfold forget
    rw [a1, b1]
  refine ⟨⟨0, A, B⟩, hK, ⟨?_, by rw [hK]; exact h, by rw [hK]; exact h1⟩⟩
  simp only [tracks, List.nodup_cons, List.mem_append, List.nodup_append, not_or]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, a2, b2, ?_⟩
  · have := a4 _ h; omega
  · have := b4 _ h; omega
  · intro x hx y hy
    have := a4 _ hx; have := b4 _ hy; omega

end LTree

/-- The case without four-way, for a tree with names. -/
theorem LTree.no_four_way {V ι β : Type*} (L : LTree V ι) (blk : ι → β) (hL : L.Ok)
    (h4 : L.forget.fourWays = 0) :
    ∃ g, L.forget.Rainbow g ∧
      ∀ b, (L.forget.block blk b).Nonempty → L.forget.Good g (L.forget.block blk b) := by
  have h1 : L.forget.fourWays ≤ 1 := by omega
  obtain ⟨phi, h2, h3, h5⟩ := (L.sys hL h1).noFour (blk := blk) (by
    intro t u h
    have h6 : L.juncs.countP (fun j => decide (j.2.2 = none)) = 0 := by
      simp only [LTree.juncs, List.countP_append, LSide.count_none]
      exact h4
    rw [List.countP_eq_zero] at h6
    rcases h with h | h
    · exact h6 _ h (by simp)
    · exact h6 _ h (by simp))
  obtain ⟨g, hg⟩ := L.exists_rain hL phi (fun t ht => h2 t (List.mem_toFinset.2 ht))
    (fun t u st h => h3 t (List.mem_toFinset.2 (LTree.jx_mem h)) u
      (List.mem_toFinset.2 (LTree.jx_mem (L.jx_symm h))) ⟨st, h⟩)
  refine ⟨g, hg.rainbow, fun b ⟨e, he⟩ => LTree.good_of_goodB hL h1 hg blk b (h5 _ ?_ b ?_)⟩
  · intro p hp q hq hpq ht
    refine LTree.rtPlus_track hL hg (LTree.trk_mem hL (List.mem_toFinset.1 hp)) ?_ hpq
    have ht : L.trk p = L.trk q := ht
    rw [ht]
    exact LTree.trk_mem hL (List.mem_toFinset.1 hq)
  · unfold QuadTree.block at he
    rw [mem_filter] at he
    exact ⟨e, he⟩

/-- **Theorem 1 for x = 0**: a tree of quads without four-way; the blocks may cross. -/
theorem no_four_way : NoFourWayStatement := by
  intro ι β K blk hn hc h4 _
  obtain ⟨L, rfl, hL⟩ := LTree.exists_names K hn hc
  exact L.no_four_way blk hL h4

end RightAngle
