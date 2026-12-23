module

public import RightAngle.Labelled

/-! # Cutting the same tree at another place, and the system of tracks of a tree -/

@[expose] public section

open Finset Classical

noncomputable section

namespace RightAngle

theorem stat_rot (d a b c : ℕ) (h : d + a + b + c ≤ 1) :
    stat a b c d = (stat d a b c).map not := by
  unfold stat
  split_ifs <;> first | rfl | (exfalso; omega)

set_option synthInstance.maxHeartbeats 400000 in
theorem col_four : ∀ u v x w : Col, [u, v, x, w].Nodup → x + w = u + v := by decide

namespace LTree
variable {V ι : Type*}

theorem same_swap (r : V) (A B : LSide V ι) (h : (LTree.mk r A B).forget.AtMostOneClosed) :
    Same ⟨r, A, B⟩ ⟨r, B, A⟩ where
  tracks := List.perm_append_comm.cons _
  ends := List.perm_append_comm
  jx t u st := by
    simp only [Jx, juncs, List.mem_append]
    tauto
  closed := ⟨h.2, h.1⟩
  exits := List.isRotated_append
  rain := by
    rintro phi g ⟨u, v, h1, h2, h3, h4⟩
    exact ⟨v, u, h1.symm, by rw [add_comm]; exact h2, h4, h3⟩
  between := by
    intro p q n hb
    cases hb with
    | in_one h => exact .in_two h
    | in_two h => exact .in_one h
    | across h1 h2 => exact .back h1 h2
    | back h1 h2 => exact .across h1 h2

theorem same_rot (r y : V) (a b c B : LSide V ι)
    (h : (LTree.mk r (.quad y a b c) B).forget.AtMostOneClosed) :
    Same ⟨r, .quad y a b c, B⟩ ⟨y, a, .quad r b c B⟩ where
  tracks := by
    rw [List.perm_iff_count]
    intro t
    simp only [tracks, LSide.labels, List.count_cons, List.count_append]
    omega
  ends := by
    simp only [ends, LSide.ends, List.append_assoc]
    exact .refl _
  jx t u st := by
    obtain ⟨⟨h1, _⟩, _⟩ := h
    have h2 := stat_rot _ _ _ _ h1
    simp only [Jx, juncs, LSide.juncs, List.mem_append, List.mem_cons, LSide.forget,
      Side.isClosed_quad, Prod.mk.injEq]
    simp only [forget] at h2
    rw [h2]
    have h3 : ∀ s s' : Option Bool, s = s'.map not ↔ s.map not = s' := by decide
    have h4 : ∀ s s' : Option Bool, s.map not = s'.map not ↔ s = s' := by decide
    rw [h3, h4]
    tauto
  closed := by
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    simp only [forget, LSide.forget, Side.isClosed_quad] at h1 h5
    refine ⟨h2, ?_, h3, h4, h5⟩
    simp only [forget]
    omega
  exits := by
    simp only [forget, QuadTree.exits, LSide.forget, Side.exits, List.append_assoc]
    exact .refl _
  rain := by
    rintro phi g ⟨u, v, h1, h2, ⟨x, w, h3, h4, h5, h6, h7⟩, h8⟩
    have h9 := col_four _ _ _ _ h3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h3
    refine ⟨x, v, by tauto, by rw [add_comm]; exact h4, h5, w, u, ?_, h9.trans h2, h6, h7, h8⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    tauto
  between := by
    intro p q n hb
    cases hb with
    | in_one h => exact .in_one (.in_a h)
    | in_two h =>
      cases h with
      | in_a h => exact .in_one (.in_b h)
      | in_b h => exact .in_one (.in_c h)
      | in_c h => exact .in_two h
      | ab h1 h2 => exact .in_one (.bc h1 h2)
      | ba h1 h2 => exact .in_one (.cb h1 h2)
      | bc h1 h2 => exact .across (.turn_c h1) h2
      | cb h1 h2 => exact .back h1 (.turn_c h2)
      | @ac _ _ _ _ _ n m h1 h2 =>
        rw [show n + m + 1 = n + 1 + m by omega]
        exact .across (.straight h1) h2
      | @ca _ _ _ _ _ n m h1 h2 =>
        rw [show n + m + 1 = n + (m + 1) by omega]
        exact .back h1 (.straight h2)
    | across h1 h2 =>
      cases h2 with
      | turn_a h2 => exact .in_one (.ab h1 h2)
      | @straight _ _ _ _ m h2 => exact .in_one (.ac h1 h2)
      | turn_c h2 => exact .across (.turn_a h1) h2
    | @back n0 m0 h1 h2 =>
      cases h1 with
      | turn_a h1 => exact .in_one (.ba h1 h2)
      | @straight _ _ _ _ m h1 =>
        rw [show m + 1 + m0 = m + m0 + 1 by omega]
        exact .in_one (.ca h1 h2)
      | turn_c h1 => exact .back h1 (.turn_a h2)

/-- The cut can be moved to every track. -/
theorem exists_root_aux (A : LSide V ι) : ∀ (r : V) (B : LSide V ι) (t : V), t ∈ A.labels →
    (LTree.mk r A B).forget.AtMostOneClosed → ∃ K', Same ⟨r, A, B⟩ K' ∧ K'.r = t := by
  induction A with
  | closed => intro r B t ht; simp [LSide.labels] at ht
  | exit p => intro r B t ht; simp [LSide.labels] at ht
  | quad y a b c iha ihb ihc =>
    intro r B t ht h
    have s1 := same_rot r y a b c B h
    have s2 := s1.trans (same_swap _ _ _ s1.closed)
    have s3 := s2.trans (same_rot _ _ _ _ _ _ s2.closed)
    have s4 := s3.trans (same_swap _ _ _ s3.closed)
    have s5 := s4.trans (same_rot _ _ _ _ _ _ s4.closed)
    simp only [LSide.labels, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht | ht | ht
    · exact ⟨_, s1, rfl⟩
    · obtain ⟨K', h1, h2⟩ := iha _ _ t ht s1.closed
      exact ⟨K', s1.trans h1, h2⟩
    · obtain ⟨K', h1, h2⟩ := ihb _ _ t ht s3.closed
      exact ⟨K', s3.trans h1, h2⟩
    · obtain ⟨K', h1, h2⟩ := ihc _ _ t ht s5.closed
      exact ⟨K', s5.trans h1, h2⟩

theorem exists_root (K : LTree V ι) (h : K.forget.AtMostOneClosed) {t : V} (ht : t ∈ K.tracks) :
    ∃ K', Same K K' ∧ K'.r = t := by
  obtain ⟨r, A, B⟩ := K
  simp only [tracks, List.mem_cons, List.mem_append] at ht
  rcases ht with rfl | ht | ht
  · exact ⟨_, .refl h, rfl⟩
  · exact exists_root_aux A r B t ht h
  · have s1 := same_swap r A B h
    obtain ⟨K', h1, h2⟩ := exists_root_aux B r A t ht s1.closed
    exact ⟨K', s1.trans h1, h2⟩

/-- The cut can be moved along its track to one end of the track. -/
theorem exists_end (B : LSide V ι) : ∀ (r : V) (A : LSide V ι),
    (LTree.mk r A B).forget.AtMostOneClosed → ∃ A' e, Same ⟨r, A, B⟩ ⟨r, A', e⟩ ∧
      (e = .closed ∨ ∃ p, e = .exit p) := by
  induction B with
  | closed => intro r A h; exact ⟨A, _, .refl h, Or.inl rfl⟩
  | exit p => intro r A h; exact ⟨A, _, .refl h, Or.inr ⟨p, rfl⟩⟩
  | quad y a b c iha ihb ihc =>
    intro r A h
    have s1 := same_swap r _ _ h
    have s2 := s1.trans (same_rot _ _ _ _ _ _ s1.closed)
    have s3 := s2.trans (same_swap _ _ _ s2.closed)
    have s4 := s3.trans (same_rot _ _ _ _ _ _ s3.closed)
    have s5 := s4.trans (same_swap _ _ _ s4.closed)
    obtain ⟨A', e, h1, h2⟩ := ihb _ _ s5.closed
    exact ⟨A', e, s5.trans h1, h2⟩

/-- What is asked of the names. -/
structure Ok (K : LTree V ι) : Prop where
  tracks : K.tracks.Nodup
  exits : K.forget.exits.Nodup
  closed : K.forget.AtMostOneClosed

theorem Ok.same {K K' : LTree V ι} (h : K.Ok) (s : Same K K') : K'.Ok :=
  ⟨s.tracks.nodup_iff.2 h.tracks, (s.exits.nodup_iff).1 h.exits, s.closed⟩

/-- At the track of the cut a junction has only one form. -/
theorem jx_root {K : LTree V ι} (h : K.Ok) {u : V} {st : Option Bool} :
    K.Jx K.r u st ↔ (K.r, u, st) ∈ K.juncs := by
  constructor
  · rintro (h1 | h1)
    · exact h1
    · exact absurd (K.juncs_mem h1).2 (List.nodup_cons.1 h.tracks).1
  · exact Or.inl

theorem juncs_inj {K : LTree V ι} (h : K.Ok) {j j' : V × V × Option Bool} (hj : j ∈ K.juncs)
    (hj' : j' ∈ K.juncs) (he : j.2.1 = j'.2.1) : j = j' := by
  refine List.inj_on_of_nodup_map (f := fun j => j.2.1) ?_ hj hj' he
  rw [K.juncs_map]
  exact (List.nodup_cons.1 h.tracks).2

theorem jx_unique {K : LTree V ι} (h : K.Ok) {t u : V} {st st' : Option Bool}
    (h1 : K.Jx t u st) (h2 : K.Jx t u st') : st = st' := by
  have ht : t ∈ K.tracks := by
    rcases h1 with h1 | h1
    · exact (K.juncs_mem h1).1
    · exact List.mem_cons_of_mem _ (K.juncs_mem h1).2
  obtain ⟨K', s, rfl⟩ := K.exists_root h.closed ht
  rw [← s.jx, jx_root (h.same s)] at h1 h2
  have := juncs_inj (h.same s) h1 h2 rfl
  simpa using this

theorem jx_irrefl {K : LTree V ι} (h : K.Ok) {t : V} {st : Option Bool} : ¬ K.Jx t t st := by
  intro h1
  have ht : t ∈ K.tracks := by
    rcases h1 with h1 | h1
    · exact (K.juncs_mem h1).1
    · exact (K.juncs_mem h1).1
  obtain ⟨K', s, rfl⟩ := K.exists_root h.closed ht
  rw [← s.jx, jx_root (h.same s)] at h1
  exact (List.nodup_cons.1 (h.same s).tracks).1 (K'.juncs_mem h1).2

theorem jx_mem {K : LTree V ι} {t u : V} {st : Option Bool} (h1 : K.Jx t u st) :
    t ∈ K.tracks := by
  rcases h1 with h1 | h1
  · exact (K.juncs_mem h1).1
  · exact List.mem_cons_of_mem _ (K.juncs_mem h1).2

theorem sparse {K : LTree V ι} (h : K.Ok) (Z : Finset V) (hZ : Z ⊆ K.tracks.toFinset)
    (hne : Z.Nonempty) :
    ∑ t ∈ Z, (Z.filter fun u => ∃ st, K.Jx t u st).card + 2 ≤ 2 * Z.card := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨K', s, rfl⟩ := K.exists_root h.closed (List.mem_toFinset.1 (hZ ht))
  have h' := h.same s
  let P := (Z ×ˢ Z).filter fun p => ∃ st, (p.1, p.2, st) ∈ K'.juncs
  let P' := (Z ×ˢ Z).filter fun p => ∃ st, (p.2, p.1, st) ∈ K'.juncs
  have h1 : P.card ≤ (Z.erase K'.r).card := by
    refine card_le_card_of_injOn (fun p => p.2) ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [P, mem_coe, mem_filter, mem_product] at hp ⊢
      obtain ⟨⟨_, h2⟩, st, h3⟩ := hp
      refine mem_erase.2 ⟨?_, h2⟩
      rintro rfl
      exact (List.nodup_cons.1 h'.tracks).1 (K'.juncs_mem h3).2
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' he
      simp only [P, mem_coe, mem_filter, mem_product] at hp hp' he
      obtain ⟨_, st, h3⟩ := hp
      obtain ⟨_, st', h3'⟩ := hp'
      have := juncs_inj h' h3 h3' he
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨this.1, this.2.1⟩
  have h2 : P'.card = P.card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [P, P', mem_filter, mem_product] at hp ⊢
      tauto
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      tauto
    · rintro ⟨x, y⟩ hp
      refine ⟨(y, x), ?_, rfl⟩
      simp only [P, P', mem_filter, mem_product] at hp ⊢
      tauto
  have h3 : ∑ t ∈ Z, (Z.filter fun u => ∃ st, K.Jx t u st).card ≤ (P ∪ P').card := by
    have : ∑ t ∈ Z, (Z.filter fun u => ∃ st, K.Jx t u st).card =
        ((Z ×ˢ Z).filter fun p => ∃ st, K.Jx p.1 p.2 st).card := by
      rw [card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun t _ => by rw [card_filter]
    rw [this]
    refine card_le_card ?_
    rintro ⟨x, y⟩ hp
    simp only [P, P', mem_filter, mem_product, mem_union] at hp ⊢
    obtain ⟨h4, st, h5⟩ := hp
    rw [← s.jx] at h5
    rcases h5 with h5 | h5
    · exact Or.inl ⟨h4, st, h5⟩
    · exact Or.inr ⟨h4, _, h5⟩
  have h4 := card_union_le P P'
  have h5 := card_erase_add_one ht
  omega

theorem ends_inj {K : LTree V ι} (h : K.Ok) {p : ι} {t u : V} (h1 : (p, t) ∈ K.ends)
    (h2 : (p, u) ∈ K.ends) : t = u := by
  have := List.inj_on_of_nodup_map (f := Prod.fst) (l := K.ends)
    (by rw [K.ends_map_fst]; exact h.exits) h1 h2 rfl
  simpa using this

/-- the track of an exit -/
def trk (K : LTree V ι) (p : ι) : V := if h : ∃ t, (p, t) ∈ K.ends then h.choose else K.r

theorem trk_eq {K : LTree V ι} (h : K.Ok) {p : ι} {t : V} (h1 : (p, t) ∈ K.ends) :
    K.trk p = t := by
  unfold trk
  have h2 : ∃ t, (p, t) ∈ K.ends := ⟨t, h1⟩
  rw [dite_eq_left h2]
  exact ends_inj h h2.choose_spec h1

theorem trk_mem {K : LTree V ι} (h : K.Ok) {p : ι} (hp : p ∈ K.forget.exits) :
    (p, K.trk p) ∈ K.ends := by
  rw [← K.ends_map_fst, List.mem_map] at hp
  obtain ⟨⟨p', t⟩, h1, rfl⟩ := hp
  rw [trk_eq h h1]
  exact h1

theorem two_ends {K : LTree V ι} (h : K.Ok) (t : V) (ht : t ∈ K.tracks) :
    (K.forget.exits.toFinset.filter fun e => K.trk e = t).card +
      (K.tracks.toFinset.filter fun u => K.Jx t u (some false)).card ≤ 2 := by
  obtain ⟨K', s, rfl⟩ := K.exists_root h.closed ht
  have h' := h.same s
  have h1 : (K.forget.exits.toFinset.filter fun e => K.trk e = K'.r).card ≤
      K'.ends.countP fun e => decide (e.2 = K'.r) := by
    rw [List.countP_eq_length_filter]
    refine le_trans ?_ (List.toFinset_card_le _)
    refine card_le_card_of_injOn (fun e => (e, K'.r)) ?_ ?_
    · intro e he
      simp only [mem_coe, mem_filter, List.mem_toFinset, List.mem_filter, decide_true,
        and_true] at he ⊢
      have := trk_mem h he.1
      rw [he.2] at this
      exact s.ends.mem_iff.2 this
    · intro e _ e' _ he
      simpa using he
  have h2 : (K.tracks.toFinset.filter fun u => K.Jx K'.r u (some false)).card ≤
      K'.juncs.countP fun j => decide (j.1 = K'.r ∧ j.2.2 = some false) := by
    rw [List.countP_eq_length_filter]
    refine le_trans ?_ (List.toFinset_card_le _)
    refine card_le_card_of_injOn (fun u => (K'.r, u, some false)) ?_ ?_
    · intro u hu
      simp only [mem_coe, mem_filter, List.mem_toFinset, List.mem_filter, decide_true,
        and_true, and_self] at hu ⊢
      rw [← s.jx, jx_root h'] at hu
      exact hu.2
    · intro e _ e' _ he
      simpa using he
  have h3 := (List.nodup_cons.1 h'.tracks).1
  rw [List.mem_append, not_or] at h3
  have h4 := K'.one.ends_count _ _ h3.1 h'.closed.1
  have h5 := K'.two.ends_count _ _ h3.2 h'.closed.2
  simp only [ends, juncs, List.countP_append] at h1 h2
  simp only [forget] at h4 h5
  omega

theorem _root_.RightAngle.LSide.count_none (A : LSide V ι) : ∀ (d : ℕ) (r : V),
    (A.juncs d r).countP (fun j => decide (j.2.2 = none)) = A.forget.fourWays d := by
  induction A with
  | closed => intros; rfl
  | exit p => intros; rfl
  | quad y a b c iha ihb ihc =>
    intro d r
    simp only [LSide.juncs, List.countP_cons, List.countP_append, iha, ihb, ihc, LSide.forget,
      Side.fourWays]
    have : stat d a.forget.isClosed b.forget.isClosed c.forget.isClosed = none ↔
        d + a.forget.isClosed + b.forget.isClosed + c.forget.isClosed = 0 := by
      unfold stat
      split_ifs <;> simp <;> omega
    simp only [this, decide_eq_true_eq]
    split_ifs <;> omega

theorem _root_.RightAngle.eq_of_length_le_one {α : Type*} {l : List α} (h : l.length ≤ 1) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  match l, h with
  | [], _ => simp at ha
  | [x], _ => rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]

theorem fw_unique {K : LTree V ι} (h : K.forget.fourWays ≤ 1) {t u t' u' : V}
    (h1 : K.Jx t u none) (h2 : K.Jx t' u' none) : t' = t ∧ u' = u ∨ t' = u ∧ u' = t := by
  have h3 : (K.juncs.filter fun j => decide (j.2.2 = none)).length ≤ 1 := by
    rw [← List.countP_eq_length_filter]
    simp only [juncs, List.countP_append, LSide.count_none]
    exact h
  have h4 : ∀ j ∈ K.juncs, ∀ j' ∈ K.juncs, j.2.2 = none → j'.2.2 = none → j = j' := by
    intro j hj j' hj' h5 h6
    have m1 : j ∈ K.juncs.filter fun j => decide (j.2.2 = none) := by simp [hj, h5]
    have m2 : j' ∈ K.juncs.filter fun j => decide (j.2.2 = none) := by simp [hj', h6]
    exact eq_of_length_le_one h3 m1 m2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    · have := h4 _ h1 _ h2 rfl rfl
      simp only [Prod.mk.injEq] at this
      tauto

/-- **The system of tracks of a tree of quads** (section 2). -/
def sys (K : LTree V ι) (h : K.Ok) (h1 : K.forget.fourWays ≤ 1) : Sys V ι where
  T := K.tracks.toFinset
  Adj t u := ∃ st, K.Jx t u st
  E := K.forget.exits.toFinset
  tr := K.trk
  cl t u := K.Jx t u (some false)
  fw t u := K.Jx t u none
  symm := fun t u ⟨st, h⟩ => ⟨_, K.jx_symm h⟩
  irrefl := fun t ⟨st, h2⟩ => jx_irrefl h h2
  tr_mem := fun e he =>
    List.mem_toFinset.2 (K.ends_snd (trk_mem h (List.mem_toFinset.1 he)))
  adj_mem := fun t u ⟨st, h⟩ => List.mem_toFinset.2 (jx_mem h)
  sparse := fun Z hZ hne => by convert sparse h Z hZ hne
  ends := fun t ht => two_ends h t (List.mem_toFinset.1 ht)
  cl_adj := fun t u h => ⟨_, h⟩
  fw_adj := fun t u h => ⟨_, h⟩
  adj_cl := by
    rintro t u ⟨st, h⟩
    rcases st with _ | _ | _
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (K.jx_symm h))
  cl_asymm := fun t u h2 h3 => by simpa using jx_unique h h2 (K.jx_symm h3)
  fw_cl := fun t u h2 h3 => by simpa using jx_unique h h2 h3
  fw_symm := fun t u h => K.jx_symm h
  fw_unique := fun t u t' u' => fw_unique h1

end LTree
end RightAngle
