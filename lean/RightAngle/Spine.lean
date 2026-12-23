module

public import RightAngle.Stuck

/-! # What is needed to know about one track `s`, and the claim of section 6.1

`Spine S blk s`: the tracks which cross `s` have places `pos` along `s`; an exit which is not an
end of `s` lies at the place `dep` on one side of `s` (`side`: true = north). `key` is the order
of these exits on the boundary: north by increasing, then south by decreasing place. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

structure Spine {V ι β : Type*} (S : Sys V ι) (blk : ι → β) (s : V) where
  pos : V → ℕ
  dep : ι → ℕ
  side : ι → Bool
  top : ℕ
  dep_lt : ∀ e ∈ S.E, dep e < top
  pos_inj : ∀ y y', S.Adj s y → S.Adj s y' → pos y = pos y' → y = y'
  dep_eq : ∀ e ∈ S.E, S.Adj s (S.tr e) → dep e = pos (S.tr e)
  /-- the two ends of a track which crosses `s` lie on different sides -/
  side_ne : ∀ e ∈ S.E, ∀ e' ∈ S.E, e ≠ e' → S.tr e = S.tr e' → S.Adj s (S.tr e) →
    side e ≠ side e'
  /-- a track that crosses the track `y` which crosses `s` has its ends at the place of `y` -/
  dep_far : ∀ y, ∀ e ∈ S.E, S.Adj s y → S.Adj y (S.tr e) → S.tr e ≠ s → dep e = pos y
  /-- if `y` ends closed at its crossing with `t`, then `t` is on the side where `y` ends -/
  side_far : ∀ y t, S.cl y t → S.Adj s y → t ≠ s → ∀ e ∈ S.E, ∀ e' ∈ S.E, S.tr e = y →
    S.tr e' = t → side e ≠ side e'
  /-- if `s` ends closed at its crossing with `t`, this is the first or the last crossing -/
  extreme : ∀ t, S.cl s t → (∀ y, S.Adj s y → pos t ≤ pos y) ∨ (∀ y, S.Adj s y → pos y ≤ pos t)
  /-- the blocks do not cross -/
  nc : ∀ p ∈ S.E, ∀ q ∈ S.E, ∀ r ∈ S.E, ∀ w ∈ S.E, S.tr p ≠ s → S.tr q ≠ s → S.tr r ≠ s →
    S.tr w ≠ s →
    (if side p then dep p else 2 * top - dep p) < (if side q then dep q else 2 * top - dep q) →
    (if side q then dep q else 2 * top - dep q) < (if side r then dep r else 2 * top - dep r) →
    (if side r then dep r else 2 * top - dep r) < (if side w then dep w else 2 * top - dep w) →
    blk p = blk r → blk q = blk w → blk p = blk q

namespace Spine
variable {V ι β : Type*} {S : Sys V ι} {blk : ι → β} {s : V} (sp : Spine S blk s)

def key (e : ι) : ℕ := if sp.side e then sp.dep e else 2 * sp.top - sp.dep e

/-- Two different blocks do not separate each other. -/
theorem noalt {p p' q q' : ι} (hp : p ∈ S.E ∧ S.tr p ≠ s) (hp' : p' ∈ S.E ∧ S.tr p' ≠ s)
    (hq : q ∈ S.E ∧ S.tr q ≠ s) (hq' : q' ∈ S.E ∧ S.tr q' ≠ s) (h1 : blk p = blk p')
    (h2 : blk q = blk q') (h3 : blk p ≠ blk q) :
    ¬ (sp.key p < sp.key q ∧ sp.key q < sp.key p' ∧
      (sp.key q' < sp.key p ∨ sp.key p' < sp.key q')) := by
  rintro ⟨h4, h5, h6 | h6⟩
  · exact h3 ((sp.nc q' hq'.1 p hp.1 q hq.1 p' hp'.1 hq'.2 hp.2 hq.2 hp'.2 h6 h4 h5 h2.symm h1).symm
      |>.trans h2.symm)
  · exact h3 (sp.nc p hp.1 q hq.1 p' hp'.1 q' hq'.1 hp.2 hq.2 hp'.2 hq'.2 h4 h5 h6 h1 h2)

theorem noalt4 {p p' q q' : ι} (hp : p ∈ S.E ∧ S.tr p ≠ s) (hp' : p' ∈ S.E ∧ S.tr p' ≠ s)
    (hq : q ∈ S.E ∧ S.tr q ≠ s) (hq' : q' ∈ S.E ∧ S.tr q' ≠ s) (h1 : blk p = blk p')
    (h2 : blk q = blk q') (h3 : blk p ≠ blk q) :
    ¬ (sp.key p < sp.key q ∧ sp.key q < sp.key p' ∧
      (sp.key q' < sp.key p ∨ sp.key p' < sp.key q')) ∧
    ¬ (sp.key p' < sp.key q ∧ sp.key q < sp.key p ∧
      (sp.key q' < sp.key p' ∨ sp.key p < sp.key q')) ∧
    ¬ (sp.key p < sp.key q' ∧ sp.key q' < sp.key p' ∧
      (sp.key q < sp.key p ∨ sp.key p' < sp.key q)) ∧
    ¬ (sp.key p' < sp.key q' ∧ sp.key q' < sp.key p ∧
      (sp.key q < sp.key p' ∨ sp.key p < sp.key q)) :=
  ⟨sp.noalt hp hp' hq hq' h1 h2 h3, sp.noalt hp' hp hq hq' h1.symm h2 (h1 ▸ h3),
    sp.noalt hp hp' hq' hq h1 h2.symm (h2 ▸ h3),
    sp.noalt hp' hp hq' hq h1.symm h2.symm (h1 ▸ h2 ▸ h3)⟩

theorem key_true {e : ι} (h : sp.side e = true) : sp.key e = sp.dep e := by simp [key, h]
theorem key_false {e : ι} (h : sp.side e = false) : sp.key e = 2 * sp.top - sp.dep e := by
  simp [key, h]

/-- The sign rule for `s` (Lemma 6), as a property of a relation `Rt`. -/
def SignRule (phi : V → Col) (Rt : ι → ι → Prop) : Prop :=
  ∀ e ∈ S.E, ∀ e' ∈ S.E, S.Adj s (S.tr e) → S.Adj s (S.tr e') → sp.side e = sp.side e' →
    sp.pos (S.tr e) < sp.pos (S.tr e') → phi (S.tr e) = phi (S.tr e') →
    Even (S.T.filter fun r => S.Adj s r ∧ sp.pos (S.tr e) < sp.pos r ∧
      sp.pos r < sp.pos (S.tr e') ∧ phi r = phi (S.tr e)).card → Rt e e'

end Spine

namespace Sys
variable {V ι β : Type*} {S : Sys V ι} {blk : ι → β}

/-- No cycles. -/
theorem no_cycle {Z : Finset V} (hZ : Z ⊆ S.T) (hne : Z.Nonempty)
    (h : ∀ t ∈ Z, 2 ≤ S.dg Z t) : False := by
  have h1 := S.sum_dg_le hZ hne
  have h2 : ∑ t ∈ Z, 2 ≤ ∑ t ∈ Z, S.dg Z t := Finset.sum_le_sum h
  rw [Finset.sum_const, smul_eq_mul] at h2
  omega

theorem two_le_dg {Z : Finset V} {t u v : V} (hu : u ∈ Z) (hv : v ∈ Z) (huv : u ≠ v)
    (h1 : S.Adj t u) (h2 : S.Adj t v) : 2 ≤ S.dg Z t := by
  rw [← card_pair huv]
  refine card_le_card ?_
  intro x hx
  rcases mem_insert.1 hx with rfl | hx
  · exact mem_filter.2 ⟨hu, h1⟩
  · rw [mem_singleton.1 hx]; exact mem_filter.2 ⟨hv, h2⟩

theorem adj_ne {t u : V} (h : S.Adj t u) : t ≠ u := by rintro rfl; exact S.irrefl _ h

theorem no_triangle {x y z : V} (h1 : S.Adj x y) (h2 : S.Adj y z) (h3 : S.Adj x z) : False := by
  refine S.no_cycle (Z := {x, y, z}) ?_ (insert_nonempty _ _) ?_
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact S.adj_mem _ _ h1
    · exact S.adj_mem _ _ h2
    · exact S.adj_mem _ _ (S.symm _ _ h3)
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact two_le_dg (by simp) (by simp) (adj_ne h2) h1 h3
    · exact two_le_dg (by simp) (by simp) (adj_ne h3) (S.symm _ _ h1) h2
    · exact two_le_dg (by simp) (by simp) (adj_ne h1) (S.symm _ _ h3) (S.symm _ _ h2)

theorem no_square {x y z w : V} (h1 : S.Adj x y) (h2 : S.Adj y z) (h3 : S.Adj z w)
    (h4 : S.Adj w x) (hxz : x ≠ z) (hyw : y ≠ w) : False := by
  refine S.no_cycle (Z := {x, y, z, w}) ?_ (insert_nonempty _ _) ?_
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact S.adj_mem _ _ h1
    · exact S.adj_mem _ _ h2
    · exact S.adj_mem _ _ h3
    · exact S.adj_mem _ _ h4
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact two_le_dg (by simp) (by simp) hyw h1 (S.symm _ _ h4)
    · exact two_le_dg (by simp) (by simp) hxz (S.symm _ _ h1) h2
    · exact two_le_dg (by simp) (by simp) hyw (S.symm _ _ h2) h3
    · exact two_le_dg (by simp) (by simp) hxz h4 (S.symm _ _ h3)

namespace Stuck
variable {U : Finset V} (h : S.Stuck blk U)
include h

/-- The names of section 6.1. -/
theorem names : ∃ s s' t1 t2, S.fw s s' ∧ S.Adj s t1 ∧ ¬ S.Adj s' t1 ∧ U = {s, s', t1, t2} ∧
    s' ≠ t1 ∧ s ≠ t2 ∧ s' ≠ t2 ∧ t1 ≠ t2 ∧ (S.Adj s t2 ∨ S.Adj s' t2 ∨ S.Adj t1 t2) := by
  obtain ⟨a, ha, b, hb, hab⟩ := h.tight.exists_fw
  have hAab := S.fw_adj _ _ hab
  have hc := h.exc.card
  -- a third track
  obtain ⟨s, s', t1, h1, h2, h3, h4, h5, h6⟩ : ∃ s s' t1, S.fw s s' ∧ S.Adj s t1 ∧ s ∈ U ∧
      s' ∈ U ∧ t1 ∈ U ∧ s' ≠ t1 := by
    obtain ⟨x, hx, u, hu, huZ, hxu⟩ := h.tight.conn (Z := {a, b}) (by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact ha
        · rw [mem_singleton.1 hx]; exact hb) (insert_nonempty _ _) (by
        intro h1
        rw [← h1, card_pair (adj_ne hAab)] at hc
        omega)
    simp only [mem_insert, mem_singleton, not_or] at hx huZ
    rcases hx with rfl | rfl
    · exact ⟨x, b, u, hab, hxu, ha, hb, hu, Ne.symm huZ.2⟩
    · exact ⟨x, a, u, S.fw_symm _ _ hab, hxu, hb, ha, hu, Ne.symm huZ.1⟩
  have h7 := S.fw_adj _ _ h1
  have h8 : ({s, s', t1} : Finset V).card = 3 := by
    rw [card_eq_three]; exact ⟨s, s', t1, adj_ne h7, adj_ne h2, h6, rfl⟩
  have h9 : ({s, s', t1} : Finset V) ⊆ U := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  obtain ⟨x, hx, t2, ht2, ht2Z, hxt⟩ := h.tight.conn h9 (insert_nonempty _ _) (by
    intro h1
    rw [← h1, h8] at hc
    omega)
  simp only [mem_insert, mem_singleton, not_or] at hx ht2Z
  refine ⟨s, s', t1, t2, h1, h2, fun h10 => S.no_triangle h7 h10 h2, ?_, h6, Ne.symm ht2Z.1,
    Ne.symm ht2Z.2.1, Ne.symm ht2Z.2.2, ?_⟩
  · refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [hc]
      have : ({s, s', t1, t2} : Finset V) = insert t2 {s, s', t1} := by
        ext x; simp only [mem_insert, mem_singleton]; tauto
      rw [this, card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto), h8]
  · rcases hx with rfl | rfl | rfl <;> tauto

theorem clo_eq {t : V} (ht : t ∈ U) : S.clo U t + 1 = S.dg U t := by
  have h1 := h.tight.o_add_clo ht
  have h2 := h.w3 t ht
  unfold w at h2
  omega

/-- Two tracks of `U` which do not cross have a common block, and nothing else of `U` is in it. -/
theorem pair {t u : V} (ht : t ∈ U) (hu : u ∈ U) (htu : t ≠ u) (hA : ¬ S.Adj t u) :
    ∃ e ∈ S.E, ∃ e' ∈ S.E, S.tr e = t ∧ S.tr e' = u ∧ blk e = blk e' ∧
      ∀ x ∈ S.E, S.tr x ∈ U → blk x = blk e → x = e ∨ x = e' := by
  obtain ⟨e, he, e', he', h1, h2, h3⟩ := h.exc.pair t ht u hu htu hA
  obtain ⟨e'', _, _, _, _, h4⟩ := h.cub.exc4_partner h.exc he
  have h5 : e' = e'' := by
    rcases h4 e' he' h3.symm with h5 | h5
    · subst h5; exact absurd (h1.symm.trans h2) htu
    · exact h5
  subst h5
  exact ⟨e, (Occ.mem_sub.1 he).1, e', (Occ.mem_sub.1 he').1, h1, h2, h3,
    fun x hx hxU hb => h4 x (Occ.mem_sub.2 ⟨hx, hxU⟩) hb⟩

/-- **The claim of 6.1**: the two ends of the block `P1` lie on the same side of `s`; and `t2`
does not cross `s` between `t1` and `s'`. -/
theorem same_side {s s' t1 t2 : V} (sp : Spine S blk s) (hfw : S.fw s s') (h1 : S.Adj s t1)
    (h2 : ¬ S.Adj s' t1) (hU : U = {s, s', t1, t2}) (n1 : s' ≠ t1) (n2 : s ≠ t2) (n3 : s' ≠ t2)
    (n4 : t1 ≠ t2) (h3 : S.Adj s t2 ∨ S.Adj s' t2 ∨ S.Adj t1 t2) {p p' : ι} (hp : p ∈ S.E)
    (hp' : p' ∈ S.E) (hpt : S.tr p = t1) (hpt' : S.tr p' = s') (hb : blk p = blk p')
    (honly : ∀ x ∈ S.E, S.tr x ∈ U → blk x = blk p → x = p ∨ x = p') :
    sp.side p = sp.side p' ∧ (S.Adj s t2 →
      ¬ (sp.pos t1 < sp.pos t2 ∧ sp.pos t2 < sp.pos s') ∧
      ¬ (sp.pos s' < sp.pos t2 ∧ sp.pos t2 < sp.pos t1)) := by
  have hss := S.fw_adj _ _ hfw
  have ms : s ∈ U := by rw [hU]; simp
  have ms' : s' ∈ U := by rw [hU]; simp
  have mt1 : t1 ∈ U := by rw [hU]; simp
  have mt2 : t2 ∈ U := by rw [hU]; simp
  have hmem : ∀ x ∈ U, x = s ∨ x = s' ∨ x = t1 ∨ x = t2 := by
    intro x hx; rw [hU] at hx; simpa using hx
  have hsym := S.symm
  have d1 : sp.dep p = sp.pos t1 := by rw [sp.dep_eq p hp (hpt ▸ h1), hpt]
  have d2 : sp.dep p' = sp.pos s' := by rw [sp.dep_eq p' hp' (hpt' ▸ hss), hpt']
  have l1 := sp.dep_lt p hp
  have l2 := sp.dep_lt p' hp'
  have hne1 : sp.pos t1 ≠ sp.pos s' := fun h => n1 (sp.pos_inj _ _ h1 hss h).symm
  have vp : p ∈ S.E ∧ S.tr p ≠ s := ⟨hp, by rw [hpt]; exact (adj_ne h1).symm⟩
  have vp' : p' ∈ S.E ∧ S.tr p' ≠ s := ⟨hp', by rw [hpt']; exact (adj_ne hss).symm⟩
  -- closed ends
  have hcl : ∀ {x : V}, x ∈ U → 2 ≤ S.dg U x → ∃ u ∈ U, S.cl x u := by
    intro x hx hd
    have h4 := h.clo_eq hx
    obtain ⟨u, hu⟩ := card_pos.1 (by show 0 < S.clo U x; omega)
    exact ⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
  have hclne : ∀ {x u : V}, S.cl x u → u ≠ x := fun h4 => (adj_ne (S.cl_adj _ _ h4)).symm
  have hs' : ¬ S.cl s s' := S.fw_cl _ _ hfw
  have hs'' : ¬ S.cl s' s := S.fw_cl _ _ (S.fw_symm _ _ hfw)
  rcases h3 with h3 | h3 | h3
  · -- shape I
    have hAt : ¬ S.Adj t1 t2 := fun h4 => S.no_triangle h1 h4 h3
    have h4 : S.cl s t1 ∧ S.cl s t2 := by
      have h5 : U.filter (S.cl s) ⊆ {t1, t2} := by
        intro x hx
        obtain ⟨h5, h6⟩ := mem_filter.1 hx
        rcases hmem x h5 with rfl | rfl | rfl | rfl
        · exact absurd rfl (hclne h6)
        · exact absurd h6 hs'
        · simp
        · simp
      have h6 : 3 ≤ S.dg U s := by
        have h7 : ({s', t1, t2} : Finset V).card = 3 := by
          rw [card_eq_three]; exact ⟨s', t1, t2, n1, n3, n4, rfl⟩
        rw [← h7]
        refine card_le_card ?_
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_filter.2 ⟨ms', hss⟩
        · exact mem_filter.2 ⟨mt1, h1⟩
        · exact mem_filter.2 ⟨mt2, h3⟩
      have h7 := h.clo_eq ms
      have h8 : U.filter (S.cl s) = {t1, t2} := by
        refine eq_of_subset_of_card_le h5 ?_
        rw [card_pair n4]
        show 2 ≤ S.clo U s
        omega
      constructor
      · exact (mem_filter.1 (by rw [h8]; simp : t1 ∈ U.filter (S.cl s))).2
      · exact (mem_filter.1 (by rw [h8]; simp : t2 ∈ U.filter (S.cl s))).2
    have hne2 : sp.pos t2 ≠ sp.pos s' := fun h => n3 (sp.pos_inj _ _ h3 hss h).symm
    have hne3 : sp.pos t1 ≠ sp.pos t2 := fun h => n4 (sp.pos_inj _ _ h1 h3 h)
    have hbt : (sp.pos t1 < sp.pos s' ∧ sp.pos s' < sp.pos t2) ∨
        (sp.pos t2 < sp.pos s' ∧ sp.pos s' < sp.pos t1) := by
      rcases sp.extreme t1 h4.1 with h5 | h5 <;> rcases sp.extreme t2 h4.2 with h6 | h6 <;>
      · have h7 := h5 s' hss
        have h8 := h5 t2 h3
        have h9 := h6 s' hss
        have h10 := h6 t1 h1
        omega
    refine ⟨?_, fun _ => by omega⟩
    by_contra hside
    obtain ⟨q, hq, w, hw, hqt, hwt, hqw, _⟩ := h.pair mt1 mt2 n4 hAt
    have hpq : p ≠ q := by
      rintro rfl
      rcases honly w hw (hwt ▸ mt2) hqw.symm with h5 | h5
      · subst h5; exact n4 (hqt.symm.trans hwt)
      · subst h5; exact n3 (hpt'.symm.trans hwt)
    have hbne : blk p ≠ blk q := by
      intro h5
      rcases honly q hq (hqt ▸ mt1) h5.symm with h6 | h6
      · exact hpq h6.symm
      · subst h6; exact n1 (hpt'.symm.trans hqt)
    have s1 := sp.side_ne p hp q hq hpq (hpt.trans hqt.symm) (hpt ▸ h1)
    have d3 : sp.dep q = sp.pos t1 := by rw [sp.dep_eq q hq (hqt ▸ h1), hqt]
    have d4 : sp.dep w = sp.pos t2 := by rw [sp.dep_eq w hw (hwt ▸ h3), hwt]
    have l3 := sp.dep_lt w hw
    have H := sp.noalt4 vp vp' ⟨hq, by rw [hqt]; exact (adj_ne h1).symm⟩
      ⟨hw, by rw [hwt]; exact n2.symm⟩ hb hqw hbne
    cases k1 : sp.side p <;> cases k2 : sp.side p' <;> cases k3 : sp.side q <;>
      cases k4 : sp.side w <;> simp only [k1, k2, k3, ne_eq, not_true_eq_false] at hside s1 <;>
      simp only [Spine.key, k1, k2, k3, k4, d1, d2, d3, d4, ite_true, Bool.false_eq_true,
        ite_false] at H <;> omega
  · -- shape II
    have hAt : ¬ S.Adj t1 t2 := fun h4 =>
      S.no_square h1 h4 (hsym _ _ h3) (hsym _ _ hss) n2 n1.symm
    refine ⟨?_, fun h4 => absurd h4 fun h4 => S.no_triangle hss h3 h4⟩
    by_contra hside
    obtain ⟨u, huU, hu⟩ := hcl ms' (two_le_dg ms mt2 n2 (hsym _ _ hss) h3)
    have hu2 : S.cl s' t2 := by
      rcases hmem u huU with rfl | rfl | rfl | rfl
      · exact absurd hu hs''
      · exact absurd rfl (hclne hu)
      · exact absurd (S.cl_adj _ _ hu) h2
      · exact hu
    obtain ⟨q, hq, w, hw, hqt, hwt, hqw, _⟩ := h.pair mt1 mt2 n4 hAt
    have hpq : p ≠ q := by
      rintro rfl
      rcases honly w hw (hwt ▸ mt2) hqw.symm with h5 | h5
      · subst h5; exact n4 (hqt.symm.trans hwt)
      · subst h5; exact n3 (hpt'.symm.trans hwt)
    have hbne : blk p ≠ blk q := by
      intro h5
      rcases honly q hq (hqt ▸ mt1) h5.symm with h6 | h6
      · exact hpq h6.symm
      · subst h6; exact n1 (hpt'.symm.trans hqt)
    have s1 := sp.side_ne p hp q hq hpq (hpt.trans hqt.symm) (hpt ▸ h1)
    have s2 := sp.side_far s' t2 hu2 hss n2.symm p' hp' w hw hpt' hwt
    have d3 : sp.dep q = sp.pos t1 := by rw [sp.dep_eq q hq (hqt ▸ h1), hqt]
    have d4 : sp.dep w = sp.pos s' :=
      sp.dep_far s' w hw hss (by rw [hwt]; exact h3) (by rw [hwt]; exact n2.symm)
    have H := sp.noalt4 vp vp' ⟨hq, by rw [hqt]; exact (adj_ne h1).symm⟩
      ⟨hw, by rw [hwt]; exact n2.symm⟩ hb hqw hbne
    cases k1 : sp.side p <;> cases k2 : sp.side p' <;> cases k3 : sp.side q <;>
      cases k4 : sp.side w <;>
      simp only [k1, k2, k3, k4, ne_eq, not_true_eq_false] at hside s1 s2 <;>
      simp only [Spine.key, k1, k2, k3, k4, d1, d2, d3, d4, ite_true, Bool.false_eq_true,
        ite_false] at H <;> omega
  · -- shape III
    have hAt : ¬ S.Adj s' t2 := fun h4 =>
      S.no_square h1 h3 (hsym _ _ h4) (hsym _ _ hss) n2 n1.symm
    refine ⟨?_, fun h4 => absurd h4 fun h4 => S.no_triangle h1 h3 h4⟩
    by_contra hside
    obtain ⟨u, huU, hu⟩ := hcl mt1 (two_le_dg ms mt2 n2 (hsym _ _ h1) h3)
    obtain ⟨v, hvU, hv⟩ := hcl ms (two_le_dg ms' mt1 n1 hss h1)
    have hv2 : S.cl s t1 := by
      rcases hmem v hvU with rfl | rfl | rfl | rfl
      · exact absurd rfl (hclne hv)
      · exact absurd hv hs'
      · exact hv
      · exact absurd (S.cl_adj _ _ hv) fun h4 => S.no_triangle h1 h3 h4
    have hu2 : S.cl t1 t2 := by
      rcases hmem u huU with rfl | rfl | rfl | rfl
      · exact absurd hu (S.cl_asymm _ _ hv2)
      · exact absurd (hsym _ _ (S.cl_adj _ _ hu)) h2
      · exact absurd rfl (hclne hu)
      · exact hu
    obtain ⟨q, hq, w, hw, hqt, hwt, hqw, _⟩ := h.pair ms' mt2 n3 hAt
    have hpq : p' ≠ q := by
      rintro rfl
      rcases honly w hw (hwt ▸ mt2) (hqw.symm.trans hb.symm) with h5 | h5
      · subst h5; exact n4 (hpt.symm.trans hwt)
      · subst h5; exact n3 (hpt'.symm.trans hwt)
    have hbne : blk p ≠ blk q := by
      intro h5
      rcases honly q hq (hqt ▸ ms') h5.symm with h6 | h6
      · subst h6; exact n1 (hqt.symm.trans hpt)
      · exact hpq h6.symm
    have s1 := sp.side_ne p' hp' q hq hpq (hpt'.trans hqt.symm) (hpt' ▸ hss)
    have s2 := sp.side_far t1 t2 hu2 h1 n2.symm p hp w hw hpt hwt
    have d3 : sp.dep q = sp.pos s' := by rw [sp.dep_eq q hq (hqt ▸ hss), hqt]
    have d4 : sp.dep w = sp.pos t1 :=
      sp.dep_far t1 w hw h1 (by rw [hwt]; exact h3) (by rw [hwt]; exact n2.symm)
    have H := sp.noalt4 vp vp' ⟨hq, by rw [hqt]; exact (adj_ne hss).symm⟩
      ⟨hw, by rw [hwt]; exact n2.symm⟩ hb hqw hbne
    cases k1 : sp.side p <;> cases k2 : sp.side p' <;> cases k3 : sp.side q <;>
      cases k4 : sp.side w <;>
      simp only [k1, k2, k3, k4, ne_eq, not_true_eq_false] at hside s1 s2 <;>
      simp only [Spine.key, k1, k2, k3, k4, d1, d2, d3, d4, ite_true, Bool.false_eq_true,
        ite_false] at H <;> omega

end Stuck
end Sys
end RightAngle
