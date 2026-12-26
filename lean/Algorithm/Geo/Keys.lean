module

public import Algorithm.Geo.Tables

/-!
# From the polygons to the guards: direction and order

Not needed to read the final theorem.

* `Net.lft_odd`: the region lies on the left of a wall exactly if an odd number of horizontal edges lies
  below the point just beside the end of the wall.  So the function finds the direction of every wall on
  its own (`lft_ok`).
* `Pos.order_eventually`: the order of the edges in the moved room for all small `ε`.  The numbers `KX`,
  `KY` have this order.
* `room_ok`: the tables of the room are right.
-/

@[expose] public section

open Finset Filter Topology

namespace Rooms.Pos
variable {W : Type*} [Fintype W] [DecidableEq W] {c : Pos W} {σ : Equiv.Perm W} {P : Set Pt}

/-- The horizontal edge `G` lies below the point just beside the black end of `F`, on its left. -/
def Under (c : Pos W) (σ : Equiv.Perm W) (F G : W) : Prop :=
  if c.X F < c.X (σ F) then
    c.YB G ≤ c.YB F ∧ min (c.X G) (c.X (σ G)) ≤ c.X F ∧ c.X F < max (c.X G) (c.X (σ G))
  else c.YB G < c.YB F ∧ min (c.X G) (c.X (σ G)) < c.X F ∧ c.X F ≤ max (c.X G) (c.X (σ G))

theorem near_pos {a b δ : ℝ} (h0 : 0 < δ) (h : a = b ∨ 2 * δ < |a - b|) : a < b + δ ↔ a ≤ b := by
  rcases h with rfl | h
  · simp [h0]
  · rcases lt_abs.1 h with h | h
    · constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith

theorem near_neg {a b δ : ℝ} (h0 : 0 < δ) (h : a = b ∨ 2 * δ < |a - b|) : a < b + -δ ↔ a < b := by
  rcases h with rfl | h
  · simp [h0.le]
  · rcases lt_abs.1 h with h | h
    · constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith

open Classical in
/-- **The direction is a parity.** -/
theorem Net.lft_odd (N : Net c σ P) {δ : ℝ} (hδ : c.Small δ) (F : W) :
    c.Lft σ P δ F ↔ Odd (univ.filter fun G => c.Under σ F G).card := by
  have h0 := hδ.pos
  have hc := N.count hδ (x := c.X F + c.dd σ δ F) (fun E => hδ.not_x (dd_or δ F)) _
    (c.YB F + c.dd σ δ F) (fun E => hδ.not_y (dd_or δ F)) rfl
  have key : ∀ G, (if c.YB G < c.YB F + c.dd σ δ F then
      ((if c.Lft σ P δ G then c.sF σ G (c.X F + c.dd σ δ F) else
        -c.sF σ G (c.X F + c.dd σ δ F) : ℤ) : ZMod 2) else 0) =
      if c.Under σ F G then 1 else 0 := by
    intro G
    have e2 : (-1 : ZMod 2) = 1 := by decide
    have e1 : ((if c.Lft σ P δ G then c.sF σ G (c.X F + c.dd σ δ F) else
        -c.sF σ G (c.X F + c.dd σ δ F) : ℤ) : ZMod 2) = (c.sF σ G (c.X F + c.dd σ δ F) : ZMod 2) := by
      split_ifs
      · rfl
      · rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]
    rw [e1]
    unfold Under sF dd
    by_cases hF : c.X F < c.X (σ F)
    · simp only [hF, ite_true, near_pos h0 (hδ.y G F), near_pos h0 (hδ.x _ F)]
      by_cases h1 : c.YB G ≤ c.YB F
      · by_cases h2 : c.X G ≤ c.X F <;> by_cases h3 : c.X (σ G) ≤ c.X F <;>
          simp [h1, h2, h3, e2]
      · simp [h1]
    · simp only [hF, ite_false, near_neg h0 (hδ.y G F), near_neg h0 (hδ.x _ F)]
      by_cases h1 : c.YB G < c.YB F
      · by_cases h2 : c.X G < c.X F <;> by_cases h3 : c.X (σ G) < c.X F <;>
          simp [h1, h2, h3, e2]
      · simp [h1]
  have h1 := congrArg (Int.cast : ℤ → ZMod 2) hc
  rw [Int.cast_sum, sum_filter, sum_congr rfl fun G _ => key G, sum_boole] at h1
  rw [← ZMod.natCast_eq_one_iff_odd, h1]
  change (c.X F + c.dd σ δ F, c.YB F + c.dd σ δ F) ∈ P ↔ _
  split_ifs with h2 <;> simp [h2]

omit [DecidableEq W] in
/-- The order of the edges of the moved room, for all small `ε`. -/
theorem order_eventually (c : Pos W) (σ : Equiv.Perm W) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (∀ E F : W, (c.mv σ ε).X E < (c.mv σ ε).X F ↔
      c.X E < c.X F ∨ (c.X E = c.X F ∧ min (c.YW E) (c.YB E) < min (c.YW F) (c.YB F))) ∧
    ∀ E F : W, (c.mv σ ε).YB E < (c.mv σ ε).YB F ↔
      c.YB E < c.YB F ∨ (c.YB E = c.YB F ∧ min (c.X E) (c.X (σ E)) < min (c.X F) (c.X (σ F))) := by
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
  exact h1.and h2

end Rooms.Pos

namespace Algorithm.Geo

open Rooms

/-- Two numbers in one. -/
theorem key_lt {m a a' b b' : ℕ} (hb : b < m) (hb' : b' < m) :
    a * m + b < a' * m + b' ↔ a < a' ∨ (a = a' ∧ b < b') := by
  rcases lt_trichotomy a a' with h | h | h
  · have h1 : (a + 1) * m ≤ a' * m := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at h1
    simp only [h, true_or, iff_true]; omega
  · subst h; simp
  · have h1 : (a' + 1) * m ≤ a * m := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at h1
    simp only [h.not_gt, h.ne', false_and, or_false, iff_false]; omega

section
variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt}

/-! ## Ranks of the walls and of the edges -/

theorem rkX_num (E F : Wall C) : gt (rankT (input C).2.1) (num E) < gt (rankT (input C).2.1) (num F) ↔
    (places C).X E < (places C).X F := rkX_lt _ _ _ _

theorem rkW_num (E F : Wall C) : gt (rankT (input C).2.2) (num E) < gt (rankT (input C).2.2) (num F) ↔
    (places C).YW E < (places C).YW F := rkY_lt _ _ _ _

/-- The function `under` compares the ranks in the same way as `Pos.Under` compares the places. -/
theorem under_ok (F G : Wall C) :
    under (nxtL (input C).1) (rankT (input C).2.1) (rankT (input C).2.2) (num F) (num G) = true ↔
      (places C).Under (nextW C) F G := by
  have hx := rkX_num (C := C)
  have hx' : ∀ E F : Wall C, gt (rankT (input C).2.1) (num E) ≤ gt (rankT (input C).2.1) (num F) ↔
      (places C).X E ≤ (places C).X F := fun E F => by rw [← not_lt, ← not_lt, hx]
  have hy : ∀ E F : Wall C, gt (rankT (input C).2.2) (gt (nxtL (input C).1) (num E)) <
      gt (rankT (input C).2.2) (gt (nxtL (input C).1) (num F)) ↔
      (places C).YB E < (places C).YB F := fun E F => by
    rw [num, num, nxt_ok, nxt_ok]; exact rkY_lt _ _ _ _
  have hy' : ∀ E F : Wall C, gt (rankT (input C).2.2) (gt (nxtL (input C).1) (num E)) ≤
      gt (rankT (input C).2.2) (gt (nxtL (input C).1) (num F)) ↔
      (places C).YB E ≤ (places C).YB F := fun E F => by rw [← not_lt, ← not_lt, hy]
  unfold under Pos.Under
  simp only [← num_next, hx]
  split_ifs
  · simp only [decide_eq_true_eq, min_le_iff, lt_max_iff, hx, hx', hy']
  · simp only [decide_eq_true_eq, min_lt_iff, le_max_iff, hx, hx', hy]

/-- **The direction.** -/
theorem lft_ok (hR : IsRegion C P) {δ : ℝ} (hδ : (places C).Small δ) (e : Wall C) :
    dirL (input C).1 (rankT (input C).2.1) (rankT (input C).2.2) (num e) = true ↔
      (places C).Lft (nextW C) P δ e := by
  classical
  rw [hR.net.lft_odd hδ, dirL, lft, decide_eq_true_eq, Nat.odd_iff,
    length_filter_num num_inj (nodup_walls _ _) walls_ok]
  simp only [under_ok]

/-! ## The room -/

/-- The key of a wall. -/
theorem kx_eq (E : Wall C) : gt (roomOf C).KX (num E) =
    gt (rankT (input C).2.1) (num E) * (∑ i, (C i).N + 1) +
      min (gt (rankT (input C).2.2) (num E))
        (gt (rankT (input C).2.2) (gt (nxtL (input C).1) (num E))) := by
  have h1 := room_KX (z := (input C).1) (rx := rankT (input C).2.1) (ry := rankT (input C).2.2)
    (k := num E) (by rw [length_rx]; exact num_lt E)
  rwa [length_rx] at h1

section Dir
variable {d : Wall C → Prop} (hd : ∀ E, d (nextW C E) ↔ d E)
  (hdir : ∀ e : Wall C,
    dirL (input C).1 (rankT (input C).2.1) (rankT (input C).2.2) (num e) = true ↔ d e)
include hdir

/-- The table of `σ`. -/
theorem sg_ok : Rp (roomOf C).n num (Pos.revP (nextW C) d hd) (roomOf C).SG := by
  refine ⟨by rw [roomOf, length_room_SG]; rfl, fun E => ?_⟩
  rw [roomOf, room_SG (by rw [length_rx]; exact num_lt E)]
  by_cases h1 : d E
  · rw [Pos.revP_pos hd h1, num_next, ite_eq_left ((hdir E).2 h1)]
  · rw [Pos.revP_neg hd h1, num_prev, ite_eq_right fun h2 => h1 ((hdir E).1 h2)]

/-- The table of the inverse of `σ`. -/
theorem si_ok : Rp (roomOf C).n num (Pos.revP (nextW C) d hd).symm (roomOf C).SI := by
  refine ⟨by rw [roomOf, length_room_SI]; rfl, fun E => ?_⟩
  rw [roomOf, room_SI (by rw [length_rx]; exact num_lt E)]
  by_cases h1 : d E
  · have h2 : (Pos.revP (nextW C) d hd).symm E = (nextW C).symm E := by
      simp [Pos.revP, h1]
    rw [h2, num_prev, ite_eq_left ((hdir E).2 h1)]
  · have h2 : (Pos.revP (nextW C) d hd).symm E = nextW C E := by
      simp [Pos.revP, h1]
    rw [h2, num_next, ite_eq_right fun h2 => h1 ((hdir E).1 h2)]

/-- The corner at the black end. -/
theorem bl_ok (E : Wall C) : ∃ i j, gt (roomOf C).BL (num E) = cnr C i j ∧
    (C i).corner j = ((places C).rev d).b E := by
  rw [roomOf, room_BL (by rw [length_rx]; exact num_lt E)]
  by_cases h1 : d E
  · refine ⟨E.1.1, E.1.2 + 1, ?_, ?_⟩
    · rw [ite_eq_left ((hdir E).2 h1), num, nxt_ok]
    · rw [← places_b]; simp [Pos.b, Pos.rev, h1]
  · refine ⟨E.1.1, E.1.2, ?_, ?_⟩
    · rw [ite_eq_right fun h2 => h1 ((hdir E).1 h2), num]
    · rw [← places_w]; simp [Pos.b, Pos.w, Pos.rev, h1]

/-- The corner at the white end. -/
theorem wh_ok (E : Wall C) : ∃ i j, gt (roomOf C).WH (num E) = cnr C i j ∧
    (C i).corner j = ((places C).rev d).w E := by
  rw [roomOf, room_WH (by rw [length_rx]; exact num_lt E)]
  by_cases h1 : d E
  · refine ⟨E.1.1, E.1.2, ?_, ?_⟩
    · rw [ite_eq_left ((hdir E).2 h1), num]
    · rw [← places_w]; simp [Pos.w, Pos.rev, h1]
  · refine ⟨E.1.1, E.1.2 + 1, ?_, ?_⟩
    · rw [ite_eq_right fun h2 => h1 ((hdir E).1 h2), num, nxt_ok]
    · rw [← places_b]; simp [Pos.b, Pos.w, Pos.rev, h1]

/-- The ranks of the black ends have the order of the heights of the horizontal edges. -/
theorem rkB_lt (E F : Wall C) :
    gt (rankT (input C).2.2) (gt (roomOf C).BL (num E)) <
      gt (rankT (input C).2.2) (gt (roomOf C).BL (num F)) ↔
      ((places C).rev d).YB E < ((places C).rev d).YB F := by
  obtain ⟨i, j, h1, h2⟩ := bl_ok hdir E
  obtain ⟨i', j', h3, h4⟩ := bl_ok hdir F
  rw [h1, h3, rkY_lt, h2, h4]; rfl

theorem rkB_lt_n (E : Wall C) :
    gt (rankT (input C).2.2) (gt (roomOf C).BL (num E)) < ∑ i, (C i).N := by
  obtain ⟨i, j, h1, -⟩ := bl_ok hdir E
  rw [h1]; exact rkY_lt_n _ _

/-- The key of a horizontal edge. -/
theorem ky_eq (E : Wall C) : gt (roomOf C).KY (num E) =
    gt (rankT (input C).2.2) (gt (roomOf C).BL (num E)) * (∑ i, (C i).N + 1) +
      min (gt (rankT (input C).2.1) (num E))
        (gt (rankT (input C).2.1) (num (Pos.revP (nextW C) d hd E))) := by
  have h1 := room_KY (z := (input C).1) (rx := rankT (input C).2.1) (ry := rankT (input C).2.2)
    (k := num E) (by rw [length_rx]; exact num_lt E)
  rw [length_rx] at h1
  rw [← (sg_ok hd hdir).2 E]; exact h1

/-- The tables are right for every direction `d` of the polygons that the function `lft` finds. -/
theorem room_ok_of : ∀ᶠ ε in 𝓝[>] (0 : ℝ), RoomOk (roomOf C) num
    (((places C).rev d).mv (Pos.revP (nextW C) d hd) ε) (Pos.revP (nextW C) d hd) := by
  filter_upwards [Pos.order_eventually ((places C).rev d) (Pos.revP (nextW C) d hd)] with ε hε
  have hx (E F : Wall C) : gt (rankT (input C).2.1) (num E) = gt (rankT (input C).2.1) (num F) ↔
      ((places C).rev d).X E = ((places C).rev d).X F := rkX_eq _ _ _ _
  have hm (E : Wall C) : min (((places C).rev d).YW E) (((places C).rev d).YB E) =
      min ((places C).YW E) ((places C).YB E) := by
    by_cases h1 : d E
    · simp [Pos.rev, h1]
    · simp [Pos.rev, h1, min_comm]
  have hb (E F : Wall C) : gt (rankT (input C).2.2) (gt (roomOf C).BL (num E)) =
      gt (rankT (input C).2.2) (gt (roomOf C).BL (num F)) ↔
      ((places C).rev d).YB E = ((places C).rev d).YB F := by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, rkB_lt hdir, rkB_lt hdir, not_lt, not_lt]
  constructor
  · exact num_inj
  · intro E; rw [roomOf_n]; exact num_lt E
  · exact nodup_walls _ _
  · exact walls_ok
  · exact sg_ok hd hdir
  · exact si_ok hd hdir
  · intro E F
    have h1 (E : Wall C) : min (gt (rankT (input C).2.2) (num E))
        (gt (rankT (input C).2.2) (gt (nxtL (input C).1) (num E))) < ∑ i, (C i).N + 1 :=
      (min_le_left _ _).trans_lt ((rkY_lt_n _ _).trans (Nat.lt_succ_self _))
    rw [hε.1, kx_eq, kx_eq, key_lt (h1 E) (h1 F), hx, hm, hm, rkX_num]
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    simp only [lt_min_iff, min_lt_iff, num, nxt_ok, rkY_lt]
    rfl
  · intro E F
    have h1 (E : Wall C) : min (gt (rankT (input C).2.1) (num E))
        (gt (rankT (input C).2.1) (num (Pos.revP (nextW C) d hd E))) < ∑ i, (C i).N + 1 :=
      (min_le_left _ _).trans_lt ((rkX_lt_n _ _).trans (Nat.lt_succ_self _))
    rw [hε.2, ky_eq hd hdir, ky_eq hd hdir, key_lt (h1 E) (h1 F), hb, rkB_lt hdir]
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    simp only [lt_min_iff, min_lt_iff, rkX_num]
    rfl
  · intro E
    have h1 := rkB_lt_n hdir E
    have h2 : min (gt (rankT (input C).2.1) (num E))
        (gt (rankT (input C).2.1) (num (Pos.revP (nextW C) d hd E))) < ∑ i, (C i).N :=
      (min_le_left _ _).trans_lt (rkX_lt_n _ _)
    rw [ky_eq hd hdir, roomOf_n]
    have h3 := Nat.mul_le_mul_right (∑ i, (C i).N + 1)
      (show gt (rankT (input C).2.2) (gt (roomOf C).BL (num E)) + 1 ≤ ∑ i, (C i).N + 1 by omega)
    rw [add_mul, one_mul] at h3
    omega

end Dir

/-- **The tables of the room are right** for all small `ε`. -/
theorem room_ok (hR : IsRegion C P) {δ : ℝ} (hδ : (places C).Small δ)
    (hd : ∀ E, (places C).Lft (nextW C) P δ (nextW C E) ↔ (places C).Lft (nextW C) P δ E) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      RoomOk (roomOf C) num
        (((places C).rev ((places C).Lft (nextW C) P δ)).mv
          (Pos.revP (nextW C) ((places C).Lft (nextW C) P δ) hd) ε)
        (Pos.revP (nextW C) ((places C).Lft (nextW C) P δ) hd) :=
  room_ok_of hd (lft_ok hR hδ)

end

end Algorithm.Geo
