module

public import RightAngle.Cut

/-! # Lemma 6 (how the sign is counted along one track)

`r` is the way straight ahead in `A`, seen from a base with the corners `u, v`. A track of colour
`al` that crosses `r` and ends at an exit `p` on the side `a` has at `p` the pair `{v, v + al}`,
turned as many times as the way to `p` goes straight, and once more for every track of colour `al`
that crosses `r` before it. On the side `c` the same with `u`. -/

@[expose] public section

namespace RightAngle

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem pair_shift_aux : ∀ u al x : Col, al ≠ 0 → x ≠ 0 → x ≠ al →
    ({u + x, u + x + al} : Finset Col) = ({u, u + al} : Finset Col)ᶜ := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem corner_facts : ∀ u v x w : Col, [u, v, x, w].Nodup → v + x ≠ 0 ∧ x = v + (v + x) ∧
    w = u + (v + x) := by decide +kernel

end RightAngle

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

theorem pair_shift {u al x : Col} (h : al ≠ 0) (hx : x ≠ 0) (hne : x ≠ al) :
    ({u + x, u + x + al} : Finset Col) = ({u, u + al} : Finset Col)ᶜ :=
  pair_shift_aux u al x h hx hne

theorem pair_same {u al : Col} : ({u + al, u + al + al} : Finset Col) = {u, u + al} := by
  rw [add_assoc, col_add_self, add_zero, Finset.pair_comm]

theorem turn_add_two (n : ℕ) (s : Finset Col) : turn (n + 2) s = turn n s := by
  rw [show n + 2 = (n + 1) + 1 from rfl, turn_succ, turn_succ, compl_compl]

namespace LSide
variable {V ι : Type*}

/-- the number of tracks of colour `al` which cross `r` between the places `i` and `j` -/
def cnt (A : LSide V ι) (phi : V → Col) (al : Col) (P : ℕ → Prop) : ℕ :=
  A.spine.countP fun t => decide (P (A.pos t) ∧ phi t = al)

theorem cnt_quad {r y : V} {a b c : LSide V ι} (q : CleanQ r y a b c) (phi : V → Col) (al : Col)
    (P : ℕ → Prop) : (LSide.quad y a b c).cnt phi al P =
      b.cnt phi al (fun n => P (n + 1)) + if P 0 ∧ phi y = al then 1 else 0 := by
  unfold cnt
  simp only [spine, List.countP_cons, pos_self, decide_eq_true_eq]
  congr 1
  refine List.countP_congr fun t ht => ?_
  have : t ≠ y := fun h => q.yb (h ▸ b.spine_sub t ht)
  rw [pos_ne this]

theorem cnt_false (A : LSide V ι) (phi : V → Col) (al : Col) (P : ℕ → Prop) (h : ∀ n, ¬ P n) :
    A.cnt phi al P = 0 := by
  unfold cnt
  rw [List.countP_eq_zero]
  intro t _
  simp [h]

/-- One end of the pair at the base: `v` for the side `a`, `u` for the side `c`. -/
def base (b : Bool) (u v : Col) : Col := if b then v else u

variable {phi : V → Col} {g : ι → Finset Col}

/-- The pair at an exit beside `r`, seen from the base. -/
theorem pair_at {A : LSide V ι} : ∀ {r : V} {u v : Col}, Clean r A → A.Rain phi g r u v →
    ∀ {p : ι} {t : V}, (p, t) ∈ A.ends r → t ∈ A.spine → phi t ≠ 0 →
      ∃ m, A.forget.Way p m ∧
        g p = turn (m + A.cnt phi (phi t) (· < A.pos t))
          {base (A.sd p) u v, base (A.sd p) u v + phi t} := by
  induction A with
  | closed => intro r u v _ _ p t h; simp [ends] at h
  | exit q => intro r u v _ _ p t _ h; simp [spine] at h
  | quad y a b c iha ihb ihc =>
    intro r u v h hg p t hp ht h0
    have q := h.q
    obtain ⟨x, w, hn, hy, ga, gb, gc⟩ := hg
    obtain ⟨hy0, hx, hw⟩ := corner_facts u v x w hn
    rw [hy] at hy0 hx hw
    simp only [spine, List.mem_cons] at ht
    by_cases hty : t = y
    · subst hty
      have hc : (LSide.quad t a b c).cnt phi (phi t) (· < (LSide.quad t a b c).pos t) = 0 :=
        cnt_false _ _ _ _ (by intro n; rw [pos_self]; omega)
      rw [hc]
      rcases ends_y q hp with h1 | h1
      · obtain ⟨n, h2, h3⟩ := straight_exit q.ca.r ga h1
        refine ⟨n, .turn_a h2, ?_⟩
        rw [(quad_a q (mem_exits h1)).2, h3, add_zero]
        simp only [base, ite_true]
        rw [← hx, Finset.pair_comm]
      · obtain ⟨n, h2, h3⟩ := straight_exit q.cc.r gc h1
        refine ⟨n, .turn_c h2, ?_⟩
        rw [(quad_c q (mem_exits h1)).2, h3, add_zero]
        simp only [base, Bool.false_eq_true, ite_false]
        rw [← hw]
    · have ht := ht.resolve_left hty
      have h1 := ends_b q hp (b.spine_sub t ht)
      obtain ⟨m, h2, h3⟩ := ihb q.cb gb h1 ht h0
      refine ⟨m + 1, .straight h2, ?_⟩
      rw [(quad_b q (mem_exits h1)).2, cnt_quad q, h3]
      have hP : (fun n => n + 1 < (LSide.quad y a b c).pos t) = (· < b.pos t) := by
        funext n; rw [pos_ne hty]; exact propext (by omega)
      rw [hP]
      have hB : base (b.sd p) w x = base (b.sd p) u v + phi y := by
        unfold base; split_ifs
        · exact hx
        · exact hw
      have h4 : 0 < (LSide.quad y a b c).pos t := by rw [pos_ne hty]; omega
      rw [hB]
      by_cases hc : phi y = phi t
      · rw [ite_eq_left ⟨h4, hc⟩, hc, pair_same,
          show m + 1 + (b.cnt phi (phi t) (· < b.pos t) + 1) =
            (m + b.cnt phi (phi t) (· < b.pos t)) + 2 by omega, turn_add_two]
      · rw [ite_eq_right (fun h => hc h.2), pair_shift h0 hy0 hc,
          show m + 1 + (b.cnt phi (phi t) (· < b.pos t) + 0) =
            (m + b.cnt phi (phi t) (· < b.pos t)) + 1 by omega, turn_succ]

/-- Lemma 6 inside `A`. -/
theorem six {A : LSide V ι} : ∀ {r : V} {u v : Col}, Clean r A → A.Rain phi g r u v →
    ∀ {p p' : ι} {t t' : V}, (p, t) ∈ A.ends r → (p', t') ∈ A.ends r → t ∈ A.spine →
      t' ∈ A.spine → A.sd p = A.sd p' → A.pos t < A.pos t' → phi t = phi t' → phi t ≠ 0 →
      ∃ n, A.forget.Between p p' n ∧
        g p' = turn (n + A.cnt phi (phi t) (fun k => A.pos t < k ∧ k < A.pos t')) (g p) := by
  induction A with
  | closed => intro r u v _ _ p p' t t' h; simp [ends] at h
  | exit q => intro r u v _ _ p p' t t' _ _ h; simp [spine] at h
  | quad y a b c iha ihb ihc =>
    intro r u v h hg p p' t t' hp hp' ht ht' hsd hlt hphi h0
    have q := h.q
    obtain ⟨x, w, hn, hy, ga, gb, gc⟩ := hg
    obtain ⟨hy0, hx, hw⟩ := corner_facts u v x w hn
    rw [hy] at hy0 hx hw
    simp only [spine, List.mem_cons] at ht ht'
    have hty' : t' ≠ y := by rintro rfl; rw [pos_self] at hlt; omega
    have hs' := ht'.resolve_left hty'
    have h1' := ends_b q hp' (b.spine_sub t' hs')
    by_cases hty : t = y
    · subst hty
      have h0' : phi t' ≠ 0 := hphi ▸ h0
      obtain ⟨m, h2, h3⟩ := pair_at q.cb gb h1' hs' h0'
      have hC : (LSide.quad t a b c).cnt phi (phi t)
          (fun k => (LSide.quad t a b c).pos t < k ∧ k < (LSide.quad t a b c).pos t') =
          b.cnt phi (phi t') (· < b.pos t') := by
        rw [cnt_quad q, pos_self, pos_ne hty', ite_eq_right (fun h => absurd h.1.1 (lt_irrefl 0)),
          add_zero, hphi]
        congr 1
        funext n; exact propext (by omega)
      rw [hC]
      rw [(quad_b q (mem_exits h1')).2] at hsd
      have key : ∀ (n : ℕ) (S : Finset Col), g p = turn n S →
          ({base (b.sd p') w x, base (b.sd p') w x + phi t'} : Finset Col) = S →
          g p' = turn (n + m + b.cnt phi (phi t') (· < b.pos t')) (g p) := by
        intro n S h4 h5
        rw [h3, h5, h4, turn_turn, show n + m + b.cnt phi (phi t') (· < b.pos t') + n =
          (n + n) + (m + b.cnt phi (phi t') (· < b.pos t')) by omega, ← turn_turn (n + n),
          turn_double]
      rcases ends_y q hp with h1 | h1
      · obtain ⟨n, h4, h5⟩ := straight_exit q.ca.r ga h1
        rw [(quad_a q (mem_exits h1)).2] at hsd
        refine ⟨n + m, .ab h4 h2, key n _ h5 ?_⟩
        rw [← hsd, ← hphi]
        simp only [base, ite_true]
        rw [show x + phi t = v by rw [hx, add_assoc, col_add_self, add_zero]]
      · obtain ⟨n, h4, h5⟩ := straight_exit q.cc.r gc h1
        rw [(quad_c q (mem_exits h1)).2] at hsd
        refine ⟨n + m, .cb h4 h2, key n _ h5 ?_⟩
        rw [← hsd, ← hphi]
        simp only [base, Bool.false_eq_true, ite_false]
        rw [show w + phi t = u by rw [hw, add_assoc, col_add_self, add_zero], Finset.pair_comm]
    · have ht := ht.resolve_left hty
      have h1 := ends_b q hp (b.spine_sub t ht)
      rw [(quad_b q (mem_exits h1)).2, (quad_b q (mem_exits h1')).2] at hsd
      rw [pos_ne hty, pos_ne hty'] at hlt
      obtain ⟨n, h2, h3⟩ := ihb q.cb gb h1 h1' ht hs' hsd (by omega) hphi h0
      refine ⟨n, .in_b h2, ?_⟩
      rw [cnt_quad q, h3, ite_eq_right (fun h => absurd h.1.1 (Nat.not_lt_zero _)), add_zero]
      congr 3
      funext k; rw [pos_ne hty, pos_ne hty']; exact propext (by omega)

end LSide

end RightAngle
