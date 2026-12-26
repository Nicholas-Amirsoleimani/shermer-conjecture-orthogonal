module

public import Algorithm.Colr.Names
public import RightAngle.LemmaFive

/-!
# Lemma 5 as a function: `msolve`

`msolve` colors a system in which every block asks for a sum that is not 0.  It takes tracks out: one with
at most two conditions if there is one (`pick`), else a leaf that can be merged into its neighbor such that
the merged block has a support (`leafAt`).  Then it comes back and gives every track a color that is good.

* `Nm.msolve_ok`: for a system as in Lemma 5 (`Occ.Cub` without roots) it works, or the system is one of the
  two exceptions.
* `Nm.mloop_of_two`: it works if every part of the system has a track with at most two conditions.  This is
  the case after the first merge that puts both ends of a track into one block.
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr
open RightAngle

/-! ## Systems of tracks and blocks: small additions to `Rooted` and `LemmaFive` -/

section Systems
variable {V ι β : Type*} {Adj : V → V → Prop} {O : Occ V ι β} {Us : Finset V}

/-- In a system without doubles and without roots every track has three conditions. -/
theorem cub_three (h : Occ.Cub Adj O Us ∅) {t : V} (ht : t ∈ Us) :
    (Us.filter (Adj t)).card + (O.rel (fun _ => .sum) Us t).card = 3 := by
  rw [← h.tot t ht (notMem_empty _)]
  congr 1
  have h1 : O.rel (fun _ => .sum) Us t = (O.ends t).image O.blk := by
    refine filter_true_of_mem fun b hb => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 hb
    obtain ⟨h2, h3⟩ := O.mem_ends.1 he
    exact ⟨O.mem_supp.2 (by rw [← h3, h.cnt_eq_one h2]; decide), Occ.supp_subset h.tr_mem _⟩
  rw [h1, card_image_of_injOn]
  intro e he e' he' hb
  obtain ⟨h2, h3⟩ := O.mem_ends.1 (mem_coe.1 he)
  obtain ⟨h4, h5⟩ := O.mem_ends.1 (mem_coe.1 he')
  exact h.nodbl e h2 e' h4 (h3.trans h5.symm) hb

/-- With a double every part of a system without roots has a track with at most two conditions. -/
theorem pre_two (h : Occ.Pre Adj O Us ∅) {e e' : ι} (he : e ∈ O.E) (he' : e' ∈ O.E) (hne : e ≠ e')
    (ht : O.tr e = O.tr e') (hb : O.blk e = O.blk e') {Y : Finset V} (hY : Y ⊆ Us) (hY0 : Y.Nonempty) :
    ∃ t ∈ Y, (Y.filter (Adj t)).card + (O.rel (fun _ => .sum) Y t).card ≤ 2 := by
  by_cases hU : Y = Us
  · subst hU
    have h1 := Occ.rel_double he he' hne ht hb Y
    have h2 := h.tot _ (h.tr_mem e he) (notMem_empty _)
    exact ⟨_, h.tr_mem e he, by omega⟩
  · obtain ⟨t, h1, u, h2, h3, h4⟩ := h.conn Y hY hY0 hU (disjoint_empty_right _)
    have h5 := h.tot t (hY h1) (notMem_empty _)
    have h6 := O.rel_card_le (fun _ => .sum) Y t
    have h7 : (Y.filter (Adj t)).card < (Us.filter (Adj t)).card :=
      card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ hY)).2
        ⟨u, mem_filter.2 ⟨h2, h4⟩, fun h => h3 (mem_filter.1 h).1⟩)
    exact ⟨t, h1, by omega⟩

/-- A solution is good for "all blocks sum". -/
theorem goodOn_of_sol {R : Finset V} {a b : Col} {phi : V → Col} (h : O.Sol Adj Us R a b phi) :
    O.GoodOn Adj (fun _ => .sum) Us phi := by
  refine ⟨h.ne0, h.prop, fun b hne _ => ?_⟩
  obtain ⟨t, ht⟩ := hne
  obtain ⟨e, he, _, rfl⟩ := O.exists_of_mem_supp ht
  rw [← Occ.S_eq]
  exact h.bl e he

/-- If all supports are non-empty, good colors for "all blocks sum" are a solution without roots. -/
theorem sol_of_goodOn {phi : V → Col} (h : O.GoodOn Adj (fun _ => .sum) Us phi)
    (hT : ∀ e ∈ O.E, O.tr e ∈ Us) (hs : ∀ e ∈ O.E, (O.supp (O.blk e)).Nonempty) (a b : Col) :
    O.Sol Adj Us ∅ a b phi :=
  ⟨h.ne0, h.prop, fun e he => h.sum_ne rfl (hs e he) (Occ.supp_subset hT _), by simp, by simp⟩

variable {t p : V} {e1 e2 : ι}

/-- The support of the merged block does not depend on the order of the two entries. -/
theorem supp_swap (L : O.Leaf Adj Us t p e1 e2) (h : ((O.merge e1 e2 p).supp (O.blk e1)).Nonempty) :
    ((O.merge e2 e1 p).supp (O.blk e2)).Nonempty := by
  obtain ⟨q, hq⟩ := h
  have hqt : q ≠ t := by
    obtain ⟨e, he, h1, _⟩ := Occ.exists_of_mem_supp _ hq
    rw [L.mem_E] at he
    rintro rfl
    by_cases h2 : e = e1
    · subst h2
      rw [L.tr_e1] at h1
      exact L.hpt h1
    · rw [L.tr_ne h2] at h1
      exact L.tr_ne_t he.2 h2 he.1 h1
  refine ⟨q, ?_⟩
  rw [Occ.mem_supp, L.cnt_merged hqt] at hq
  rw [Occ.mem_supp, L.swap.cnt_merged hqt, Nat.add_comm (O.cnt _ q)]
  exact hq

/-- The exceptional path is the first exception (the last lines of `five_aux`). -/
theorem exc3_of_excPath (h : Occ.Cub Adj O Us ∅) (L : O.Leaf Adj Us t p e1 e2)
    (h4 : Occ.Cub.ExcPath Adj O Us t p e1 e2) : Occ.Exc3 Adj O Us := by
  obtain ⟨c, f1, f2, g, k1, k2, k3, k4, _, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := h4
  rcases k13 with k13 | k13
  · exact h.exc3_of_path L.swap k1 k2 k3 k4 k6 k5 k7 k9 k8 k10 k12 k11 k13
      (fun e he => by have := k14 e he; tauto)
  · exact h.exc3_of_path L k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14

end Systems

/-! ## The rounds of `msolve` -/

section Rounds
variable {A : List (ℕ × ℕ)} {D : Oc} {U : List ℕ}

/-- `msolve` with any number of rounds. -/
def mloop (A : List (ℕ × ℕ)) (M m : ℕ) (s : List ℕ × Oc) : List Col :=
  ud (mdn A) (mup A) (fun _ => List.replicate M 0) m s

theorem length_mloop (M m : ℕ) (s : List ℕ × Oc) : (mloop A M m s).length = M :=
  ud_ind (J := fun r => r.length = M) (fun _ => List.length_replicate)
    (fun a r h => (length_mup a r).trans h) _ _

theorem mloop_succ {M m : ℕ} {s : List ℕ × Oc} {r : ℕ × Oc} (h : mstep A s = some r) :
    mloop A M (m + 1) s = mup A s (mloop A M m (s.1.erase r.1, r.2)) := by
  rw [mloop, ud_succ, mdn_some h]
  rfl

theorem mstep_pick {x : ℕ} (h : pick A D [] [] [] U = some x) : mstep A (U, D) = some (x, D) := by
  simp only [mstep, h]

theorem mstep_leaf (h : pick A D [] [] [] U = none) :
    mstep A (U, D) = (U.filterMap fun t => leafAt A U D t).head? := by
  simp only [mstep, h]

theorem leafAt_eq {t y e1 e2 : ℕ} (h1 : nbr A U t = [y]) (h2 : D.ends t = [e1, e2]) :
    leafAt A U D t = if D.b e1 ≠ D.b e2 ∧ 0 < ((mrg D e1 e2 y).supp (D.b e1)).length
      then some (t, mrg D e1 e2 y) else none := by
  simp [leafAt, h1, h2]

theorem leafAt_some {t : ℕ} {r : ℕ × Oc} (h : leafAt A U D t = some r) :
    ∃ y e1 e2, nbr A U t = [y] ∧ D.ends t = [e1, e2] ∧ D.b e1 ≠ D.b e2 ∧
      0 < ((mrg D e1 e2 y).supp (D.b e1)).length ∧ r = (t, mrg D e1 e2 y) := by
  have h1 : (nbr A U t).length = 1 ∧ (D.ends t).length = 2 := by
    by_contra hc
    have : leafAt A U D t = none := by
      unfold leafAt
      exact ite_eq_right fun h => hc ⟨h.1, h.2.1⟩
    rw [this] at h
    exact absurd h (by simp)
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 h1.1
  obtain ⟨e1, e2, he⟩ := List.length_eq_two.1 h1.2
  rw [leafAt_eq hy he] at h
  split_ifs at h with h2
  exact ⟨y, e1, e2, hy, he, h2.1, h2.2, (Option.some.inj h).symm⟩

end Rounds

/-! ## `msolve` on a named copy of a system -/

section Named
variable {V ι β : Type*} {O : Occ V ι β} {Adj : V → V → Prop} {T0 : Finset V} {D : Oc}
  {P : List (ℕ × ℕ)} {v : V → ℕ} {n : ι → ℕ} {bn : β → ℕ} {U : List ℕ} {Us : Finset V}

/-- The names of the tracks of `Us` are different. -/
theorem Nm.inj_on (N : Nm O Adj T0 D P v n bn) (hU : Us ⊆ T0) :
    ∀ t ∈ Us, ∀ u ∈ Us, v t = v u → t = u :=
  fun t ht u hu => N.v_inj t (hU ht) u (hU hu)

/-- The way up: if some color is good for the track that was taken out, all colors are good afterwards. -/
theorem Nm.mup_ok (N : Nm O Adj T0 D P v n bn) (hU : Us ⊆ T0) (h : Rl v U Us) {t : V} (ht : t ∈ Us)
    {D' : Oc} (hr : mstep P (U, D) = some (v t, D')) {phi : List Col} (hl : v t < phi.length)
    (hc : ∃ c, O.GoodOn Adj (fun _ => .sum) Us (Function.update (fun u => clr phi (v u)) t c)) :
    O.GoodOn Adj (fun _ => .sum) Us fun u => clr (mup P (U, D) phi) (v u) := by
  obtain ⟨c, hc⟩ := hc
  have h1 : good P D [] U (phi.set (v t) c) = true := by
    rw [N.good_iff hU h, KK_nil]
    refine hc.congr fun u hu => ?_
    rw [clr_set]
    by_cases hut : u = t
    · subst hut
      rw [Function.update_self, ite_eq_left ⟨rfl, hl⟩]
    · rw [Function.update_of_ne hut, ite_eq_right fun h2 => hut (N.v_inj t (hU ht) u (hU hu) h2.1).symm]
  have h2 := hc.ne0 t ht
  rw [Function.update_self] at h2
  obtain ⟨c', -, h3, h4⟩ := mup_some hr ⟨c, h2, h1⟩
  rw [h4]
  exact (N.good_iff hU h).1 h3

/-- The track that `pick` finds, and what it means if it finds none. -/
theorem Nm.pick_iff (N : Nm O Adj T0 D P v n bn) (hU : Us ⊆ T0) (h : Rl v U Us) :
    (∃ t ∈ Us, pick P D [] [] [] U = some (v t) ∧
      (Us.filter (Adj t)).card + (O.rel (fun _ => .sum) Us t).card ≤ 2) ∨
    (pick P D [] [] [] U = none ∧
      ∀ t ∈ Us, ¬ (Us.filter (Adj t)).card + (O.rel (fun _ => .sum) Us t).card ≤ 2) := by
  cases hp : pick P D [] [] [] U with
  | none =>
    refine Or.inr ⟨rfl, fun t ht h1 => ?_⟩
    refine pick_none.1 hp (v t) ((h.2 _).2 ⟨t, ht, rfl⟩) List.not_mem_nil ?_
    rw [N.ct_eq hU h (hU ht), KK_nil]
    simpa using h1
  | some x =>
    obtain ⟨hx, -, h3⟩ := pick_some hp
    obtain ⟨t, ht, rfl⟩ := (h.2 x).1 hx
    rw [N.ct_eq hU h (hU ht), KK_nil] at h3
    exact Or.inl ⟨t, ht, rfl, by simpa using h3⟩

/-- If every part of the system has a track with at most two conditions, `m` rounds are enough for `m`
tracks. -/
theorem Nm.mloop_of_two (N : Nm O Adj T0 D P v n bn) (hs : ∀ t u, Adj t u → Adj u t) (hi : ∀ t, ¬ Adj t t)
    {M : ℕ} (hl : ∀ t ∈ T0, v t < M) (m : ℕ) : ∀ (U : List ℕ) (Us : Finset V), Us ⊆ T0 → Rl v U Us →
      Us.card ≤ m → (∀ Y ⊆ Us, Y.Nonempty →
        ∃ t ∈ Y, (Y.filter (Adj t)).card + (O.rel (fun _ => .sum) Y t).card ≤ 2) →
      O.GoodOn Adj (fun _ => .sum) Us fun t => clr (mloop P M m (U, D)) (v t) := by
  induction m with
  | zero =>
    intro U Us _ _ h1 _
    rw [card_eq_zero.1 (Nat.le_zero.1 h1)]
    exact O.goodOn_empty _ _ _
  | succ m ih =>
    intro U Us hU h h1 ha
    rcases Us.eq_empty_or_nonempty with rfl | hne
    · exact O.goodOn_empty _ _ _
    obtain ⟨t0, ht0, h2⟩ := ha Us Subset.rfl hne
    rcases N.pick_iff hU h with ⟨t, ht, hp, h3⟩ | ⟨-, hp⟩
    swap
    · exact absurd h2 (hp t0 ht0)
    have h4 := mstep_pick hp
    rw [mloop_succ h4]
    have h5 := card_erase_add_one ht
    have h6 := ih (U.erase (v t)) (Us.erase t) ((erase_subset _ _).trans hU) (h.erase (N.inj_on hU) ht)
      (by omega) fun Y hY => ha Y (hY.trans (erase_subset _ _))
    obtain ⟨c, -, h7⟩ := O.step hs hi ht ∅ h6 (by simpa using h3)
    exact N.mup_ok hU h ht h4 (by rw [length_mloop]; exact hl t (hU ht)) ⟨c, h7⟩

/-- What `leafAt` finds is a leaf, and the merged block has a support. -/
theorem Nm.leaf_of_leafAt (N : Nm O Adj T0 D P v n bn) (hi : ∀ t, ¬ Adj t t) (hU : Us ⊆ T0)
    (h : Rl v U Us) {x : ℕ} (hx : x ∈ U) {r : ℕ × Oc} (hr : leafAt P U D x = some r) :
    ∃ t p e1 e2, O.Leaf Adj Us t p e1 e2 ∧ ((O.merge e1 e2 p).supp (O.blk e1)).Nonempty ∧
      r = (v t, mrg D (n e1) (n e2) (v p)) := by
  obtain ⟨t, ht, rfl⟩ := (h.2 x).1 hx
  obtain ⟨y, a, b, h1, h2, h3, h4, rfl⟩ := leafAt_some hr
  have hy : y ∈ nbr P U (v t) := by rw [h1]; simp
  rw [mem_nbr] at hy
  obtain ⟨p, hp, rfl⟩ := (h.2 y).1 hy.1
  have hadj := (N.adj t (hU ht) p (hU hp)).1 hy.2
  have hen : ∀ z ∈ D.ends (v t), ∃ e ∈ O.E, n e = z ∧ O.tr e = t := by
    intro z hz
    obtain ⟨h5, h6⟩ := by simpa only [Oc.ends, List.mem_filter, decide_eq_true_iff] using hz
    obtain ⟨e, he, rfl⟩ := (N.E z).1 h5
    rw [N.tr e he] at h6
    exact ⟨e, he, rfl, N.v_inj _ (N.mem e he) t (hU ht) h6⟩
  obtain ⟨e1, he1, rfl, ht1⟩ := hen a (by rw [h2]; simp)
  obtain ⟨e2, he2, rfl, ht2⟩ := hen b (by rw [h2]; simp)
  rw [N.blk e1 he1, N.blk e2 he2] at h3
  rw [N.blk e1 he1] at h4
  have h12 : e1 ≠ e2 := by rintro rfl; exact h3 rfl
  refine ⟨t, p, e1, e2, ⟨ht, hp, ?_, hadj, ?_, he1, he2, h12, ht1, ht2, ?_, fun h5 => h3 (by rw [h5])⟩,
    ?_, rfl⟩
  · rintro rfl
    exact hi _ hadj
  · intro u hu htu
    have h5 : v u ∈ nbr P U (v t) :=
      mem_nbr.2 ⟨(h.2 _).2 ⟨u, hu, rfl⟩, (N.adj t (hU ht) u (hU hu)).2 htu⟩
    rw [h1, List.mem_singleton] at h5
    exact N.v_inj u (hU hu) p (hU hp) h5
  · intro e he het
    have h5 : n e ∈ D.ends (v t) := by
      simp only [Oc.ends, List.mem_filter, decide_eq_true_iff]
      exact ⟨(N.E _).2 ⟨e, he, rfl⟩, by rw [N.tr e he, het]⟩
    rw [h2] at h5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
    exact h5.imp (N.n_inj e he e1 he1) (N.n_inj e he e2 he2)
  · obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos h4
    obtain ⟨u, hu, -⟩ := (((N.merge he1 he2 h12 (hU hp)).supp_rl (O.blk e1)).2 z).1 hz
    exact ⟨u, hu⟩

/-- A leaf whose merged block has a support is found by `leafAt`. -/
theorem Nm.leafAt_ne_none (N : Nm O Adj T0 D P v n bn) (hU : Us ⊆ T0) (h : Rl v U Us) {t p : V}
    {e1 e2 : ι} (L : O.Leaf Adj Us t p e1 e2) (hM : ((O.merge e1 e2 p).supp (O.blk e1)).Nonempty) :
    leafAt P U D (v t) ≠ none := by
  have h1 : nbr P U (v t) = [v p] := by
    have hnd : (nbr P U (v t)).Nodup := h.1.filter _
    rw [← List.perm_singleton, List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)]
    intro x
    rw [mem_nbr, List.mem_singleton]
    constructor
    · rintro ⟨h2, h3⟩
      obtain ⟨u, hu, rfl⟩ := (h.2 x).1 h2
      rw [L.only u hu ((N.adj t (hU L.ht) u (hU hu)).1 h3)]
    · rintro rfl
      exact ⟨(h.2 _).2 ⟨p, L.hp, rfl⟩, (N.adj t (hU L.ht) p (hU L.hp)).2 L.adj⟩
  -- one of the two orders of the entries
  have key : ∀ {a b : ι}, O.Leaf Adj Us t p a b → ((O.merge a b p).supp (O.blk a)).Nonempty →
      D.ends (v t) = [n a, n b] → leafAt P U D (v t) ≠ none := by
    intro a b L' hM' h2
    rw [leafAt_eq h1 h2, ite_eq_left]
    · simp
    · rw [N.blk a L'.h1, N.blk b L'.h2]
      refine ⟨fun h3 => L'.blk (N.bn_inj h3), ?_⟩
      obtain ⟨u, hu⟩ := hM'
      exact List.length_pos_of_mem
        ((((N.merge L'.h1 L'.h2 L'.h12 (hU L'.hp)).supp_rl (O.blk a)).2 (v u)).2 ⟨u, hu, rfl⟩)
  have hnd : (D.ends (v t)).Nodup := N.nd.filter _
  have h12 : n e1 ≠ n e2 := fun h2 => L.h12 (N.n_inj e1 L.h1 e2 L.h2 h2)
  have h3 : (D.ends (v t)).Perm [n e1, n e2] := by
    rw [List.perm_ext_iff_of_nodup hnd (by simp [h12])]
    intro x
    simp only [Oc.ends, List.mem_filter, decide_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h4, h5⟩
      obtain ⟨e, he, rfl⟩ := (N.E x).1 h4
      rw [N.tr e he] at h5
      exact (L.ends e he (N.v_inj _ (N.mem e he) t (hU L.ht) h5)).imp (congrArg n) (congrArg n)
    · rintro (rfl | rfl)
      · exact ⟨(N.E _).2 ⟨e1, L.h1, rfl⟩, by rw [N.tr e1 L.h1, L.t1]⟩
      · exact ⟨(N.E _).2 ⟨e2, L.h2, rfl⟩, by rw [N.tr e2 L.h2, L.t2]⟩
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 h3.length_eq
  rw [hab] at h3 hnd
  have hne : a ≠ b := by simpa using hnd
  have ha : a = n e1 ∨ a = n e2 := by simpa using h3.subset (by simp : a ∈ [a, b])
  have hb : b = n e1 ∨ b = n e2 := by simpa using h3.subset (by simp : b ∈ [a, b])
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hne
  · exact key L hM hab
  · exact key L.swap (supp_swap L hM) hab
  · exact absurd rfl hne

/-- Lemma 5 for `m` rounds of `msolve` and at most `m` tracks. -/
theorem Nm.mloop_ok {M : ℕ} (hl : ∀ t ∈ T0, v t < M) (m : ℕ) :
    ∀ (O : Occ V ι β) (D : Oc) (U : List ℕ) (Us : Finset V), Nm O Adj T0 D P v n bn → Us ⊆ T0 →
      Rl v U Us → Us.card ≤ m → Occ.Cub Adj O Us ∅ →
      O.GoodOn Adj (fun _ => .sum) Us (fun t => clr (mloop P M m (U, D)) (v t)) ∨
        Occ.Exc3 Adj O Us ∨ Occ.Exc4 Adj O Us := by
  induction m with
  | zero =>
    intro O D U Us _ _ _ h1 _
    rw [card_eq_zero.1 (Nat.le_zero.1 h1)]
    exact Or.inl (O.goodOn_empty _ _ _)
  | succ m ih =>
    intro O D U Us N hU h h1 hc
    rcases Us.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (O.goodOn_empty _ _ _)
    rcases N.pick_iff hU h with ⟨t, ht, -, h3⟩ | ⟨hp, -⟩
    · have := cub_three hc ht
      omega
    have h2 := mstep_leaf hp
    cases hr : mstep P (U, D) with
    | none =>
      -- no leaf can be merged: the exceptional path
      rw [hr, eq_comm, List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h2
      have h3 : ∀ {t p : V} {e1 e2 : ι}, O.Leaf Adj Us t p e1 e2 →
          ¬ ((O.merge e1 e2 p).supp (O.blk e1)).Nonempty := fun {t p e1 e2} L hM =>
        N.leafAt_ne_none hU h L hM (h2 (v t) ((h.2 _).2 ⟨t, L.ht, rfl⟩))
      obtain ⟨t, p, e1, e2, h4, L⟩ := hc.exists_leaf (by rw [subset_empty]; exact hne.ne_empty)
      rcases hc.supp_empty L h4 (h3 L) with ⟨-, h5⟩ | ⟨c, z, f1, f2, -, L', h5⟩
      · exact Or.inr (Or.inl (exc3_of_excPath hc L h5))
      · exact absurd h5 (h3 L')
    | some r =>
      rw [hr] at h2
      have h3 := List.mem_of_mem_head? (Option.mem_def.2 h2.symm)
      obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.1 h3
      obtain ⟨t, p, e1, e2, L, hM, rfl⟩ := N.leaf_of_leafAt hc.irrefl hU h hx hxr
      have N' := N.merge L.h1 L.h2 L.h12 (hU L.hp)
      have hP := hc.toPre.merge L (notMem_empty t)
      have hU' : Us.erase t ⊆ T0 := (erase_subset _ _).trans hU
      have h' := h.erase (N.inj_on hU) L.ht
      have h4 := card_erase_add_one L.ht
      rw [mloop_succ hr]
      -- good colors below give good colors here
      have key : (O.merge e1 e2 p).GoodOn Adj (fun _ => .sum) (Us.erase t)
            (fun u => clr (mloop P M m (U.erase (v t), mrg D (n e1) (n e2) (v p))) (v u)) →
          O.GoodOn Adj (fun _ => .sum) Us fun u => clr (mup P (U, D)
            (mloop P M m (U.erase (v t), mrg D (n e1) (n e2) (v p)))) (v u) := by
        intro hg
        refine N.mup_ok hU h L.ht hr (by rw [length_mloop]; exact hl t (hU L.ht)) ?_
        have h5 := sol_of_goodOn hg hP.tr_mem (fun e he => by
          by_cases hb : (O.merge e1 e2 p).blk e = O.blk e1
          · rw [hb]; exact hM
          · exact hc.supp_other L he hb) 0 0
        obtain ⟨c, h6⟩ := L.sol hc.symm (notMem_empty t) h5
        exact ⟨c, goodOn_of_sol h6⟩
      by_cases hn : ∀ e ∈ (O.merge e1 e2 p).E, ∀ e' ∈ (O.merge e1 e2 p).E,
          (O.merge e1 e2 p).tr e = (O.merge e1 e2 p).tr e' →
          (O.merge e1 e2 p).blk e = (O.merge e1 e2 p).blk e' → e = e'
      · rcases ih _ _ _ _ N' hU' h' (by omega) (hc.merge_cub L (notMem_empty t) hn) with h5 | h5 | h5
        · exact Or.inl (key h5)
        · exact Or.inr (Or.inr (hc.exc4_of_exc3 L h5))
        · have h6 := h5.two e1 L.e1_mem
          rw [L.blk_iff.2 (Or.inl rfl)] at h6
          have := hc.two_blk L
          omega
      · push Not at hn
        obtain ⟨e, he, e', he', h5, h6, h7⟩ := hn
        exact Or.inl (key (N'.mloop_of_two hc.symm hc.irrefl hl m _ _ hU' h' (by omega)
          fun Y hY hY0 => pre_two hP he he' h7 h5 h6 hY hY0))

/-- **Lemma 5 as a function**: `msolve` colors a system without doubles and without roots, or the system is
one of the two exceptions. -/
theorem Nm.msolve_ok {M : ℕ} (N : Nm O Adj T0 D P v n bn) (hU : Us ⊆ T0) (h : Rl v U Us)
    (hl : ∀ t ∈ T0, v t < M) (hc : Occ.Cub Adj O Us ∅) :
    O.GoodOn Adj (fun _ => .sum) Us (fun t => clr (msolve P U D M) (v t)) ∨
      Occ.Exc3 Adj O Us ∨ Occ.Exc4 Adj O Us :=
  Nm.mloop_ok hl U.length O D U Us N hU h (h.card (N.inj_on hU)).ge hc

end Named

end Algorithm.Colr
