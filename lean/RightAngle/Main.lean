module

public import RightAngle.Six

/-! # Theorem 1: a tree of quads with at most one four-way

For every track `s` the tree is cut open at one end of `s` (`exists_root`, `exists_end`); this gives
the `Spine` of `s` (Cut) and its sign rule (Six). `Sys.main` then gives the colours of the
tracks. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
namespace LTree
variable {V ι β : Type*}

/-- What is needed about the cut at an end of `s`. -/
structure CutAt (K : LTree V ι) (s : V) (A : LSide V ι) (e : LSide V ι) : Prop where
  same : Same K ⟨s, A, e⟩
  ende : ∀ x ∈ e.ends s, x.2 = s
  junce : ∀ d, e.juncs d s = []
  ok : (LTree.mk s A e).Ok
  clean : A.Clean s
  one : A.forget.AtMostOneClosed e.forget.isClosed

theorem exists_cut {K : LTree V ι} (h : K.Ok) {s : V} (hs : s ∈ K.tracks) :
    ∃ A e, K.CutAt s A e := by
  obtain ⟨⟨r, A0, B0⟩, s1, rfl⟩ := K.exists_root h.closed hs
  obtain ⟨A, e, s2, he⟩ := exists_end B0 r A0 s1.closed
  have s3 := s1.trans s2
  have h3 := h.same s3
  refine ⟨A, e, s3, ?_, ?_, h3, ⟨?_, ?_, ?_⟩, h3.closed.1⟩
  · rcases he with rfl | ⟨p, rfl⟩ <;> simp [LSide.ends]
  · rcases he with rfl | ⟨p, rfl⟩ <;> simp [LSide.juncs]
  · have := h3.tracks
    simp only [tracks, List.nodup_cons, List.mem_append, not_or] at this
    exact this.1.1
  · have := h3.tracks
    simp only [tracks, List.nodup_cons, List.nodup_append] at this
    exact this.2.1
  · have := h3.exits
    simp only [forget, QuadTree.exits, List.nodup_append] at this
    exact this.1

namespace CutAt
variable {K : LTree V ι} {s : V} {A e : LSide V ι} (c : K.CutAt s A e)
include c

theorem jx {t u : V} {st : Option Bool} : K.Jx t u st ↔
    ((t, u, st) ∈ A.juncs e.forget.isClosed s ∨
      (u, t, st.map not) ∈ A.juncs e.forget.isClosed s) := by
  rw [← c.same.jx]
  simp only [Jx, juncs, c.junce, List.append_nil]

theorem root {u : V} {st : Option Bool} : K.Jx s u st ↔
    (s, u, st) ∈ A.juncs e.forget.isClosed s := by
  have h := jx_root (K := ⟨s, A, e⟩) c.ok (u := u) (st := st)
  rw [← c.same.jx]
  refine h.trans ?_
  simp only [juncs, c.junce, List.append_nil]

theorem adj {u : V} : (∃ st, K.Jx s u st) ↔ u ∈ A.spine := by
  rw [LSide.mem_spine c.clean (d := e.forget.isClosed)]
  simp only [c.root]

theorem ne {u : V} (h : u ∈ A.spine) : u ≠ s := by
  rintro rfl
  exact c.clean.r (A.spine_sub _ h)

/-- An exit whose track is not `s` lies in `A`. -/
theorem mem (h : K.Ok) {p : ι} (hp : p ∈ K.forget.exits) (hs : K.trk p ≠ s) :
    (p, K.trk p) ∈ A.ends s := by
  have h1 := c.same.ends.mem_iff.2 (trk_mem h hp)
  simp only [ends, List.mem_append] at h1
  rcases h1 with h1 | h1
  · exact h1
  · exact absurd (c.ende _ h1) hs

/-- The spine of `s` in the sense of section 6. -/
def spine (h : K.Ok) (h1 : K.forget.fourWays ≤ 1) (blk : ι → β)
    (hnc : K.forget.NonCrossing blk) : Spine (K.sys h h1) blk s where
  pos := A.pos
  dep := A.dep
  side := A.sd
  top := A.len + 1
  dep_lt := fun p _ => Nat.lt_succ_of_le LSide.dep_le
  pos_inj := fun y y' hy hy' => LSide.pos_inj (c.adj.1 hy) (c.adj.1 hy')
  dep_eq := fun p hp hy =>
    LSide.dep_eq c.clean (c.mem h (List.mem_toFinset.1 hp) (c.ne (c.adj.1 hy))) (c.adj.1 hy)
  side_ne := by
    intro p hp p' hp' hne ht hy
    have h2 := c.adj.1 hy
    have ht' : K.trk p = K.trk p' := ht
    have h3 := c.mem h (List.mem_toFinset.1 hp) (c.ne h2)
    have h4 := c.mem h (List.mem_toFinset.1 hp') (ht' ▸ c.ne h2)
    rw [← ht'] at h4
    exact LSide.side_ne c.clean h3 h4 h2 hne
  dep_far := by
    rintro y p hp hy ⟨st, hj⟩ hs
    exact LSide.dep_far c.clean (c.adj.1 hy) (c.jx.1 hj) hs (c.mem h (List.mem_toFinset.1 hp) hs)
  side_far := by
    intro y t hc hy hs p hp p' hp' h2 h3
    have h2 : K.trk p = y := h2
    have h3 : K.trk p' = t := h3
    have hy := c.adj.1 hy
    have h4 := c.mem h (List.mem_toFinset.1 hp) (h2 ▸ c.ne hy)
    have h5 := c.mem h (List.mem_toFinset.1 hp') (h3 ▸ hs)
    rw [h2] at h4
    rw [h3] at h5
    exact LSide.side_far c.clean c.one hy (c.jx.1 hc) hs h4 h5
  extreme := by
    intro t ht
    exact (LSide.extreme c.clean (c.root.1 ht)).imp (fun h2 y hy => h2 y (c.adj.1 hy))
      (fun h2 y hy => h2 y (c.adj.1 hy))
  nc := by
    intro p hp q hq r hr w hw sp sq sr sw k1 k2 k3 b1 b2
    have mp := c.mem h (List.mem_toFinset.1 hp) sp
    have mq := c.mem h (List.mem_toFinset.1 hq) sq
    have mr := c.mem h (List.mem_toFinset.1 hr) sr
    have mw := c.mem h (List.mem_toFinset.1 hw) sw
    have hT : A.len ≤ A.len + 1 := Nat.le_succ _
    have i1 := LSide.key_order c.clean hT mp mq sp sq k1
    have i2 := LSide.key_order c.clean hT mq mr sq sr k2
    have i3 := LSide.key_order c.clean hT mr mw sr sw k3
    have hsub : [p, q, r, w].Sublist A.forget.exits := by
      refine sublist_of_idxOf _ _ ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact LSide.mem_exits mp
        · exact LSide.mem_exits mq
        · exact LSide.mem_exits mr
        · exact LSide.mem_exits mw
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
          implies_true]
        omega
    exact nc_rotate c.same.exits hnc p q r w
      (hsub.trans (List.sublist_append_left _ _)) b1 b2

/-- **Lemma 6** for the tree. -/
theorem signRule (h : K.Ok) (h1 : K.forget.fourWays ≤ 1) (blk : ι → β)
    (hnc : K.forget.NonCrossing blk) {phi : V → Col} {g : ι → Finset Col} (hg : K.Rain phi g)
    (h0 : ∀ t ∈ K.tracks, phi t ≠ 0) :
    (c.spine h h1 blk hnc).SignRule phi (K.forget.RtPlus g) := by
  intro p hp p' hp' hy hy' hsd hlt hphi hev
  have ht := c.adj.1 hy
  have ht' := c.adj.1 hy'
  have m1 := c.mem h (List.mem_toFinset.1 hp) (c.ne ht)
  have m2 := c.mem h (List.mem_toFinset.1 hp') (c.ne ht')
  obtain ⟨u, v, _, _, hA, _⟩ := c.same.rain phi g hg
  obtain ⟨n, h2, h3⟩ := LSide.six c.clean hA m1 m2 ht ht' hsd hlt hphi
    (h0 _ (K.ends_snd (trk_mem h (List.mem_toFinset.1 hp))))
  have hcard : A.cnt phi (phi (K.trk p)) (fun k => A.pos (K.trk p) < k ∧ k < A.pos (K.trk p')) =
      ((K.sys h h1).T.filter fun r => (K.sys h h1).Adj s r ∧
        A.pos (K.trk p) < A.pos r ∧ A.pos r < A.pos (K.trk p') ∧
          phi r = phi (K.trk p)).card := by
    unfold LSide.cnt
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((LSide.spine_nodup c.clean).filter _)]
    congr 1
    ext r
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter]
    constructor
    · rintro ⟨h4, ⟨h5, h6⟩, h7⟩
      exact ⟨List.mem_toFinset.2 (jx_mem (K.jx_symm (c.adj.2 h4).choose_spec)),
        c.adj.2 h4, h5, h6, h7⟩
    · rintro ⟨_, h4, h5, h6, h7⟩
      exact ⟨c.adj.1 h4, ⟨h5, h6⟩, h7⟩
  have hev' : Even (A.cnt phi (phi (K.trk p))
      (fun k => A.pos (K.trk p) < k ∧ k < A.pos (K.trk p'))) := by rw [hcard]; exact hev
  refine RtPlus.same c.same ⟨n, .in_one h2, ?_⟩
  obtain ⟨m, hm⟩ := hev'
  rw [hm, ← turn_turn n, turn_double] at h3
  rw [h3]
  unfold turn
  split_ifs <;> rfl

end CutAt

/-- The spine of any `s` (for a name `s` which is no track there is nothing to say). -/
theorem exists_spine {K : LTree V ι} (h : K.Ok) (h1 : K.forget.fourWays ≤ 1) (blk : ι → β)
    (hnc : K.forget.NonCrossing blk) (s : V) :
    ∃ sp : Spine (K.sys h h1) blk s, ∀ (phi : V → Col) (g : ι → Finset Col), K.Rain phi g →
      (∀ t ∈ K.tracks, phi t ≠ 0) → sp.SignRule phi (K.forget.RtPlus g) := by
  by_cases hs : s ∈ K.tracks
  · obtain ⟨A, e, c⟩ := exists_cut h hs
    exact ⟨c.spine h h1 blk hnc, fun phi g hg h0 => c.signRule h h1 blk hnc hg h0⟩
  · have ha : ∀ y, ¬ (K.sys h h1).Adj s y := fun y ⟨st, hj⟩ => hs (jx_mem hj)
    refine ⟨{ pos := fun _ => 0, dep := fun _ => 0, side := fun _ => true, top := 1
              dep_lt := fun _ _ => Nat.one_pos
              pos_inj := fun y y' hy => absurd hy (ha y)
              dep_eq := fun _ _ _ => rfl
              side_ne := fun p _ p' _ _ _ hy => absurd hy (ha _)
              dep_far := fun _ _ _ _ _ _ => rfl
              side_far := fun y t _ hy => absurd hy (ha y)
              extreme := fun t _ => Or.inl fun y hy => absurd hy (ha y)
              nc := ?_ }, ?_⟩
    · intro p _ q _ r _ w _ _ _ _ _ k1
      simp at k1
    · intro phi g _ _ p _ p' _ hy
      exact absurd hy (ha _)

theorem one_four_way (L : LTree V ι) (blk : ι → β) (hL : L.Ok) (h1 : L.forget.fourWays ≤ 1)
    (hev : ∀ b, Even (L.forget.block blk b).card) (hnc : L.forget.NonCrossing blk) :
    ∃ g, L.forget.Rainbow g ∧
      ∀ b, (L.forget.block blk b).Nonempty → L.forget.Good g (L.forget.block blk b) := by
  choose sp hsp using exists_spine hL h1 blk hnc
  obtain ⟨phi, h2, h3, h5⟩ := (L.sys hL h1).main blk (fun b => by
    have : ((L.sys hL h1).occ blk).bs b = (L.forget.block blk b).card := by
      unfold Occ.bs QuadTree.block
      congr 1
    rw [this]
    exact hev b) sp
  have h0 : ∀ t ∈ L.tracks, phi t ≠ 0 := fun t ht => h2 t (List.mem_toFinset.2 ht)
  obtain ⟨g, hg⟩ := L.exists_rain hL phi h0
    (fun t u st h => h3 t (List.mem_toFinset.2 (LTree.jx_mem h)) u
      (List.mem_toFinset.2 (LTree.jx_mem (L.jx_symm h))) ⟨st, h⟩)
  refine ⟨g, hg.rainbow, fun b ⟨e, he⟩ =>
    LTree.good_of_goodB hL h1 hg blk b (h5 _ ?_ (fun s => hsp s phi g hg h0) b ?_)⟩
  · intro p hp q hq hpq ht
    refine LTree.rtPlus_track hL hg (LTree.trk_mem hL (List.mem_toFinset.1 hp)) ?_ hpq
    have ht : L.trk p = L.trk q := ht
    rw [ht]
    exact LTree.trk_mem hL (List.mem_toFinset.1 hq)
  · unfold QuadTree.block at he
    rw [mem_filter] at he
    exact ⟨e, he⟩

end LTree

/-- **Theorem 1**: a tree of quads with at most one four-way; the exits are partitioned into
blocks of even size which do not cross. Some rainbow colouring is good for all blocks. -/
theorem one_four_way : OneFourWayStatement := by
  intro ι β K blk hn hc h1 hev hnc
  obtain ⟨L, rfl, hL⟩ := LTree.exists_names K hn hc
  exact L.one_four_way blk hL h1 hev hnc

end RightAngle
