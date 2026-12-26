module

public import RightAngle.Spine
public import RightAngle.Arms

/-! # The exceptional case: sections 6.3 and 6.4 -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

/-- the three colours of section 6.3 -/
def cA : Col := (1, 0)
def cB : Col := (0, 1)
def cZ : Col := (1, 1)

theorem cAB : cA ≠ cB := by decide
theorem cA0 : cA ≠ 0 := by decide
theorem cB0 : cB ≠ 0 := by decide
theorem cZ0 : cZ ≠ 0 := by decide
theorem cAZ : cA ≠ cZ := by decide
theorem cBZ : cB ≠ cZ := by decide
theorem cAB_add : cA + cB = cZ := by decide

theorem cA_or_cB {c : Col} (h0 : c ≠ 0) (hz : c ≠ cZ) : c = cA ∨ c = cB :=
  col_two cA cB c cAB cA0 cB0 h0 (by rw [cAB_add]; exact hz)

variable {V ι β : Type*}

/-- The exceptional case with all names: section 6.1. -/
structure Conf (S : Sys V ι) (blk : ι → β) (U : Finset V) (s s' t1 t2 : V) (p p' : ι)
    (sp : Spine S blk s) : Prop where
  st : S.Stuck blk U
  fw : S.fw s s'
  adj1 : S.Adj s t1
  nadj : ¬ S.Adj s' t1
  hU : U = {s, s', t1, t2}
  n1 : s' ≠ t1
  n2 : s ≠ t2
  n3 : s' ≠ t2
  n4 : t1 ≠ t2
  hp : p ∈ S.E
  hp' : p' ∈ S.E
  hpt : S.tr p = t1
  hpt' : S.tr p' = s'
  hb : blk p = blk p'
  honly : ∀ x ∈ S.E, S.tr x ∈ U → blk x = blk p → x = p ∨ x = p'
  side : sp.side p = sp.side p'
  t2out : S.Adj s t2 → ¬ (sp.pos t1 < sp.pos t2 ∧ sp.pos t2 < sp.pos s') ∧
      ¬ (sp.pos s' < sp.pos t2 ∧ sp.pos t2 < sp.pos t1)

/-- What is proved in the end for the tracks. -/
def Sys.Concl (S : Sys V ι) (blk : ι → β) {s : V} (sp : Spine S blk s) : Prop :=
  ∃ phi : V → Col, (∀ t ∈ S.T, phi t ≠ 0) ∧
    (∀ t ∈ S.T, ∀ u ∈ S.T, S.Adj t u → phi t ≠ phi u) ∧
    ∀ Rt : ι → ι → Prop, (∀ p ∈ S.E, ∀ q ∈ S.E, p ≠ q → S.tr p = S.tr q → Rt p q) →
      sp.SignRule phi Rt → ∀ b, (∃ e ∈ S.E, blk e = b) → (S.occ blk).GoodB Rt phi b

/-- Colour the rest: from a tight set to all tracks (Lemma 3 and Lemma 1). -/
theorem Sys.Tight.extend {S : Sys V ι} {W : Finset V} (hW : S.Tight W) (blk : ι → β)
    {k : β → Kind} {phi : V → Col} (h : (S.occ blk).GoodOn S.Adj k W phi) :
    ∃ psi, (S.occ blk).GoodOn S.Adj k S.T psi ∧ ∀ t ∈ W, psi t = phi t :=
  (S.occ blk).greedy S.symm S.irrefl hW.sub h fun Z hWZ hZ hne => by
    obtain ⟨t, h1, h2, h3⟩ := hW.exists_w_le hWZ hZ hne
    exact ⟨t, h1, h2, (S.count_le_w blk k Z t).trans h3⟩

/-- Entries of a block without doubles lie on its support. -/
theorem Sys.tr_mem_supp {S : Sys V ι} {blk : ι → β} {c : β} (h : (S.occ blk).dbl c = ∅) {x : ι}
    (hx : x ∈ S.E) (hxc : blk x = c) : S.tr x ∈ (S.occ blk).supp c := by
  have h1 : 0 < (S.occ blk).cnt c (S.tr x) := (S.occ blk).cnt_pos.2 ⟨x, hx, rfl, hxc⟩
  have h2 := Occ.cnt_le c (S.ends_card_le blk (S.tr x))
  have h3 : (S.occ blk).cnt c (S.tr x) ≠ 2 := fun h3 => by
    have := (S.occ blk).mem_dbl.2 h3
    rw [h] at this
    simp at this
  rw [Occ.mem_supp, (by omega : (S.occ blk).cnt c (S.tr x) = 1)]
  decide

namespace Conf
variable {S : Sys V ι} {blk : ι → β} {U : Finset V} {s s' t1 t2 : V} {p p' : ι}
  {sp : Spine S blk s}

/-- the colours of `U` -/
def phi0 (s t2 : V) (t : V) : Col := if t = s then cZ else if t = t2 then cB else cA

/-- the tracks which cross `s` strictly between `t1` and `s'` -/
def R (S : Sys V ι) {blk : ι → β} {s : V} (sp : Spine S blk s) (s' t1 : V) : Finset V :=
  S.T.filter fun r => S.Adj s r ∧ ((sp.pos t1 < sp.pos r ∧ sp.pos r < sp.pos s') ∨
    (sp.pos s' < sp.pos r ∧ sp.pos r < sp.pos t1))

/-- what is asked: `x` for the block `P1`, the first choice for the others -/
def kind1 (S : Sys V ι) (blk : ι → β) (p : ι) (x : Kind) (c : β) : Kind :=
  if c = blk p then x else (S.occ blk).kind0 c

variable (C : Conf S blk U s s' t1 t2 p p' sp)
include C

theorem hss : S.Adj s s' := S.fw_adj _ _ C.fw
theorem ms : s ∈ U := by rw [C.hU]; simp
theorem ms' : s' ∈ U := by rw [C.hU]; simp
theorem mt1 : t1 ∈ U := by rw [C.hU]; simp
theorem mt2 : t2 ∈ U := by rw [C.hU]; simp
theorem mem_cases {x : V} (hx : x ∈ U) : x = s ∨ x = s' ∨ x = t1 ∨ x = t2 := by
  rw [C.hU] at hx; simpa using hx

theorem phi_s : phi0 s t2 s = cZ := by simp [phi0]
theorem phi_s' : phi0 s t2 s' = cA := by
  simp [phi0, C.n3, (Sys.adj_ne C.hss).symm]
theorem phi_t1 : phi0 s t2 t1 = cA := by
  simp [phi0, C.n4, (Sys.adj_ne C.adj1).symm]
theorem phi_t2 : phi0 s t2 t2 = cB := by simp [phi0, C.n2.symm]

theorem phi_ne0 (t : V) : phi0 s t2 t ≠ 0 := by
  unfold phi0
  split_ifs
  · exact cZ0
  · exact cB0
  · exact cA0

/-- Equal colours in `U` only on `t1, s'`. -/
theorem phi_eq {x y : V} (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (h : phi0 s t2 x = phi0 s t2 y) : (x = t1 ∧ y = s') ∨ (x = s' ∧ y = t1) := by
  have e1 := C.phi_s
  have e2 := C.phi_s'
  have e3 := C.phi_t1
  have e4 := C.phi_t2
  have f1 := cAB
  have f2 := cAZ
  have f3 := cBZ
  rcases C.mem_cases hx with rfl | rfl | rfl | rfl <;>
    rcases C.mem_cases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | (exfalso; simp only [e1, e2, e3, e4] at h; first | exact f1 h | exact f1 h.symm | exact f2 h | exact f2 h.symm | exact f3 h | exact f3 h.symm)

/-- The colours of 6.3 are good for `U` if `P1` is left out (or treated by beta). -/
theorem base {x : Kind} (hx : x = .skip ∨ ∃ a, x = .uni a) :
    (S.occ blk).GoodOn S.Adj (kind1 S blk p x) U (phi0 s t2) := by
  have h2 := S.ends_card_le blk
  refine ⟨fun t _ => C.phi_ne0 t, ?_, ?_⟩
  · intro t ht u hu htu h
    rcases C.phi_eq ht hu (Sys.adj_ne htu) h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact C.nadj (S.symm _ _ htu)
    · exact C.nadj htu
  · intro c
    have huni : ∀ a, (S.occ blk).BC (.uni a) U (phi0 s t2) c := by
      intro a h
      rw [C.st.sat.dbl_empty h2] at h
      simp at h
    unfold kind1
    split_ifs with hc
    · rcases hx with rfl | ⟨a, rfl⟩
      · trivial
      · exact huni a
    · unfold Occ.kind0
      split_ifs with hs
      · intro _ hcU
        rw [← C.st.sat.S_eq h2 _ hcU]
        obtain ⟨t, ht⟩ := hs
        obtain ⟨e, he, rfl, rfl⟩ := (S.occ blk).exists_of_mem_supp ht
        have heU : e ∈ ((S.occ blk).sub U).E := Occ.mem_sub.2 ⟨he, hcU ht⟩
        obtain ⟨e', he', h3, h4, h5, h6⟩ := C.st.cub.exc4_partner C.st.exc heU
        have hee : e ≠ e' := by rintro rfl; exact h4 rfl
        have h7 : (((S.occ blk).sub U).E.filter fun x => ((S.occ blk).sub U).blk x =
            (S.occ blk).blk e) = {e, e'} := by
          ext x
          simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h8, h9⟩; exact h6 x h8 h9
          · rintro (rfl | rfl)
            · exact ⟨heU, rfl⟩
            · exact ⟨he', h3⟩
        unfold Occ.S
        rw [h7, Finset.sum_pair hee, col_add_ne_zero]
        intro h8
        have m1 := (Occ.mem_sub.1 heU).2
        have m2 := (Occ.mem_sub.1 he').2
        have mp : p ∈ ((S.occ blk).sub U).E :=
          Occ.mem_sub.2 ⟨C.hp, by show S.tr p ∈ U; rw [C.hpt]; exact C.mt1⟩
        have mp' : p' ∈ ((S.occ blk).sub U).E :=
          Occ.mem_sub.2 ⟨C.hp', by show S.tr p' ∈ U; rw [C.hpt']; exact C.ms'⟩
        rcases C.phi_eq m1 m2 (Ne.symm h4) h8 with ⟨h9, h10⟩ | ⟨h9, h10⟩
        · have := C.st.cub.exc4_unique C.st.exc heU mp he' mp' (h9.trans C.hpt.symm)
            (h10.trans C.hpt'.symm) (Ne.symm h4) h3.symm C.hb
          subst this
          exact hc rfl
        · have := C.st.cub.exc4_unique C.st.exc heU mp' he' mp (h9.trans C.hpt'.symm)
            (h10.trans C.hpt.symm) (Ne.symm h4) h3.symm C.hb.symm
          subst this
          exact hc C.hb.symm
      · exact huni 0

theorem supp_P1 : (S.occ blk).supp (blk p) ⊆ U :=
  (C.st.sat p C.hp (by show S.tr p ∈ U; rw [C.hpt]; exact C.mt1)).2

theorem phi_supp_P1 {phi : V → Col} (h : ∀ t ∈ U, phi t = phi0 s t2 t) :
    ∀ t ∈ (S.occ blk).supp (blk p), phi t = cA := by
  intro t ht
  have htU := C.supp_P1 ht
  obtain ⟨e, he, h1, h2⟩ := (S.occ blk).exists_of_mem_supp ht
  rw [h t htU]
  rcases C.honly e he (by have : S.tr e = t := h1; rw [this]; exact htU) h2 with h3 | h3
  · subst h3
    rw [← h1]
    show phi0 s t2 (S.tr e) = cA
    rw [C.hpt]; exact C.phi_t1
  · subst h3
    rw [← h1]
    show phi0 s t2 (S.tr e) = cA
    rw [C.hpt']; exact C.phi_s'

omit C in
/-- Whatever is asked of `P1`: every other block that occurs is good. -/
theorem good_other {x : Kind} {phi : V → Col}
    (h1 : (S.occ blk).GoodOn S.Adj (kind1 S blk p x) S.T phi) {Rt : ι → ι → Prop}
    (hRt : ∀ p ∈ S.E, ∀ q ∈ S.E, p ≠ q → S.tr p = S.tr q → Rt p q) {c : β} (hcp : c ≠ blk p)
    (hc : ∃ e ∈ S.E, blk e = c) : (S.occ blk).GoodB Rt phi c :=
  Occ.goodB_of_kind0 h1 S.tr_mem (S.ends_card_le blk) hRt (by simp [kind1, hcp]) hc

/-- **The easy case of 6.3** for a given coloring `phi`: if `P1` contains both ends of some track and is
treated by beta, all blocks that occur are good. -/
theorem easy_of (h : ((S.occ blk).dbl (blk p)).Nonempty) {phi : V → Col}
    (h1 : (S.occ blk).GoodOn S.Adj (kind1 S blk p (.uni cA)) S.T phi)
    (h2 : ∀ t ∈ U, phi t = phi0 s t2 t) {Rt : ι → ι → Prop}
    (hRt : ∀ p ∈ S.E, ∀ q ∈ S.E, p ≠ q → S.tr p = S.tr q → Rt p q) {c : β}
    (hc : ∃ e ∈ S.E, blk e = c) : (S.occ blk).GoodB Rt phi c := by
  by_cases hcp : c = blk p
  · subst hcp
    exact Occ.goodB_of_uni h1 S.tr_mem (S.ends_card_le blk) hRt (a := cA)
      (by simp [kind1]) h (C.phi_supp_P1 h2)
  · exact good_other h1 hRt hcp hc

/-- **The easy case of 6.3**: `P1` contains both ends of some track. -/
theorem easy (h : ((S.occ blk).dbl (blk p)).Nonempty) : S.Concl blk sp := by
  obtain ⟨phi, h1, h2⟩ := C.st.tight.extend blk (C.base (x := .uni cA) (Or.inr ⟨_, rfl⟩))
  exact ⟨phi, h1.ne0, h1.prop, fun Rt hRt _ c hc => C.easy_of h h1 h2 hRt hc⟩

theorem mem_R {r : V} : r ∈ R S sp s' t1 ↔ r ∈ S.T ∧ S.Adj s r ∧
    ((sp.pos t1 < sp.pos r ∧ sp.pos r < sp.pos s') ∨
    (sp.pos s' < sp.pos r ∧ sp.pos r < sp.pos t1)) := mem_filter

theorem R_not_U {r : V} (hr : r ∈ R S sp s' t1) : r ∉ U := by
  intro hU
  obtain ⟨_, h1, h2⟩ := C.mem_R.1 hr
  rcases C.mem_cases hU with rfl | rfl | rfl | rfl
  · exact S.irrefl _ h1
  · omega
  · omega
  · have := C.t2out h1; tauto

/-- **`P1` is good by (E)** if it consists of `p, p'` only. -/
theorem good_P1 (h0 : (S.occ blk).dbl (blk p) = ∅) {phi : V → Col}
    (h : ∀ t ∈ U, phi t = phi0 s t2 t) (hE : Even ((R S sp s' t1).filter fun r => phi r = cA).card)
    {Rt : ι → ι → Prop} (hRt : sp.SignRule phi Rt) : (S.occ blk).GoodB Rt phi (blk p) := by
  have e1 : phi t1 = cA := by rw [h _ C.mt1]; exact C.phi_t1
  have e2 : phi s' = cA := by rw [h _ C.ms']; exact C.phi_s'
  have hall : ∀ x ∈ S.E, blk x = blk p → x = p ∨ x = p' := fun x hx hxb =>
    C.honly x hx (C.supp_P1 (Sys.tr_mem_supp h0 hx hxb)) hxb
  have hpp : p ≠ p' := by rintro rfl; exact C.n1 (C.hpt'.symm.trans C.hpt)
  have hpos : sp.pos t1 ≠ sp.pos s' := fun h => C.n1 (sp.pos_inj _ _ C.adj1 C.hss h).symm
  right
  rcases Nat.lt_or_gt_of_ne hpos with h1 | h1
  · refine ⟨p, C.hp, p', C.hp', hpp, rfl, C.hb.symm, ?_, fun x hx hxb _ => hall x hx hxb, ?_⟩
    · show phi (S.tr p) = phi (S.tr p')
      rw [C.hpt, C.hpt', e1, e2]
    · refine hRt p C.hp p' C.hp' (by rw [C.hpt]; exact C.adj1) (by rw [C.hpt']; exact C.hss)
        C.side (by rw [C.hpt, C.hpt']; exact h1) (by rw [C.hpt, C.hpt', e1, e2]) ?_
      rw [C.hpt, C.hpt', e1]
      have : (S.T.filter fun r => S.Adj s r ∧ sp.pos t1 < sp.pos r ∧ sp.pos r < sp.pos s' ∧
          phi r = cA) = (R S sp s' t1).filter fun r => phi r = cA := by
        ext r
        simp only [R, mem_filter]
        constructor
        · tauto
        · rintro ⟨⟨h2, h3, h4⟩, h5⟩
          exact ⟨h2, h3, by omega, by omega, h5⟩
      rw [this]; exact hE
  · refine ⟨p', C.hp', p, C.hp, hpp.symm, C.hb.symm, rfl, ?_, fun x hx hxb _ =>
      (hall x hx hxb).symm, ?_⟩
    · show phi (S.tr p') = phi (S.tr p)
      rw [C.hpt, C.hpt', e1, e2]
    · refine hRt p' C.hp' p C.hp (by rw [C.hpt']; exact C.hss) (by rw [C.hpt]; exact C.adj1)
        C.side.symm (by rw [C.hpt, C.hpt']; exact h1) (by rw [C.hpt, C.hpt', e1, e2]) ?_
      rw [C.hpt, C.hpt', e2]
      have : (S.T.filter fun r => S.Adj s r ∧ sp.pos s' < sp.pos r ∧ sp.pos r < sp.pos t1 ∧
          phi r = cA) = (R S sp s' t1).filter fun r => phi r = cA := by
        ext r
        simp only [R, mem_filter]
        constructor
        · tauto
        · rintro ⟨⟨h2, h3, h4⟩, h5⟩
          exact ⟨h2, h3, by omega, by omega, h5⟩
      rw [this]; exact hE

/-! ## Section 6.4 -/

/-- `phi` shows that `Z` is "solvable*". -/
def Ext (S : Sys V ι) (blk : ι → β) (U : Finset V) (s s' t1 t2 : V) (p : ι) (sp : Spine S blk s)
    (Z : Finset V) (phi : V → Col) : Prop :=
  (S.occ blk).GoodOn S.Adj (kind1 S blk p .skip) Z phi ∧ (∀ t ∈ U, phi t = phi0 s t2 t) ∧
    (R S sp s' t1 ⊆ Z → Even ((R S sp s' t1).filter fun r => phi r = cA).card)

theorem concl_of_ext (h0 : (S.occ blk).dbl (blk p) = ∅)
    (h : ∃ phi, Ext S blk U s s' t1 t2 p sp S.T phi) : S.Concl blk sp := by
  obtain ⟨phi, h1, h2, h3⟩ := h
  refine ⟨phi, h1.ne0, h1.prop, fun Rt hRt hs c hc => ?_⟩
  by_cases hcp : c = blk p
  · subst hcp
    exact C.good_P1 h0 h2 (h3 (filter_subset _ _)) hs
  · exact Occ.goodB_of_kind0 h1 S.tr_mem (S.ends_card_le blk) hRt (by simp [kind1, hcp]) hc

/-- One more track, with (E) as one more condition. -/
theorem step_ext {Z : Finset V} {t : V} {phi : V → Col} (hUZ : U ⊆ Z) (htZ : t ∈ Z) (htU : t ∉ U)
    (h : Ext S blk U s s' t1 t2 p sp (Z.erase t) phi)
    (hk : S.dg Z t + ((S.occ blk).rel (kind1 S blk p .skip) Z t).card +
      (if t ∈ R S sp s' t1 ∧ R S sp s' t1 ⊆ Z then 1 else 0) ≤ 2) :
    ∃ psi, Ext S blk U s s' t1 t2 p sp Z psi := by
  obtain ⟨h1, h2, h3⟩ := h
  set R := R S sp s' t1 with hR
  let X : Finset Col := if t ∈ R ∧ R ⊆ Z then
    {if Even ((R.erase t).filter fun r => phi r = cA).card then cA else cB} else ∅
  have hX : X.card = if t ∈ R ∧ R ⊆ Z then 1 else 0 := by
    simp only [X]; split_ifs <;> simp
  obtain ⟨c, h4, h5⟩ := (S.occ blk).step S.symm S.irrefl htZ X h1 (by rw [hX]; exact hk)
  refine ⟨_, h5, ?_, ?_⟩
  · intro u hu
    rw [Function.update_of_ne, h2 u hu]
    rintro rfl
    exact htU hu
  · intro hRZ
    replace hRZ : R ⊆ Z := hRZ
    by_cases htR : t ∈ R
    · have hts := (C.mem_R.1 htR).2.1
      have hc0 : c ≠ 0 := by simpa using h5.ne0 t htZ
      have hcz : c ≠ cZ := by
        have h6 := h5.prop s (hUZ C.ms) t htZ hts
        rw [Function.update_self, Function.update_of_ne (Sys.adj_ne hts), h2 s C.ms, C.phi_s] at h6
        exact h6.symm
      have h7 : R.filter (fun r => Function.update phi t c r = cA) =
          if c = cA then insert t ((R.erase t).filter fun r => phi r = cA)
          else (R.erase t).filter fun r => phi r = cA := by
        ext r
        by_cases hrt : r = t
        · subst hrt
          split_ifs with h8 <;> simp [h8, htR]
        · rw [mem_filter, Function.update_of_ne hrt]
          split_ifs <;> simp [hrt]
      have h9 : t ∉ (R.erase t).filter fun r => phi r = cA := by simp
      simp only [X, htR, hRZ, and_self, ite_true] at h4
      rw [h7]
      split_ifs at h4 with h10
      · rw [ite_eq_right (notMem_singleton.1 h4)]; exact h10
      · have hcA : c = cA := (cA_or_cB hc0 hcz).resolve_right (notMem_singleton.1 h4)
        rw [ite_eq_left hcA, card_insert_of_notMem h9]
        exact (Nat.not_even_iff_odd.1 h10).add_one
    · have h6 := h3 (subset_erase.2 ⟨hRZ, htR⟩)
      have h7 : R.filter (fun r => Function.update phi t c r = cA) =
          R.filter fun r => phi r = cA := filter_congr fun r hr => by
        rw [Function.update_of_ne]
        rintro rfl
        exact htR hr
      rw [h7]; exact h6

/-- The set `W` of section 6.4. -/
structure StuckW (S : Sys V ι) (blk : ι → β) (U R W : Finset V) (s : V) : Prop where
  UW : U ⊆ W
  tight : S.Tight W
  RW : R ⊆ W
  Rne : R.Nonempty
  cross : ∀ t ∈ U, ∀ u ∈ W, u ∉ U → S.Adj t u → t = s ∧ u ∈ R
  w3 : ∀ t ∈ W, t ∉ U → S.w W t + (if t ∈ R then 1 else 0) = 3
  sat : (S.occ blk).Sat (W \ U)

theorem exists_W (hn : ¬ ∃ phi, Ext S blk U s s' t1 t2 p sp S.T phi) :
    ∃ W, StuckW S blk U (R S sp s' t1) W s ∧ ¬ ∃ phi, Ext S blk U s s' t1 t2 p sp W phi := by
  set R := R S sp s' t1 with hR
  have hRU : ∀ r ∈ R, r ∉ U := fun r hr => C.R_not_U hr
  have hRs : ∀ r ∈ R, S.Adj s r := fun r hr => (C.mem_R.1 hr).2.1
  obtain ⟨W, hW, hmin⟩ := exists_min_image
    (S.T.powerset.filter fun Z => U ⊆ Z ∧ ¬ ∃ phi, Ext S blk U s s' t1 t2 p sp Z phi) card
    ⟨S.T, mem_filter.2 ⟨mem_powerset_self _, C.st.tight.sub, hn⟩⟩
  obtain ⟨hWT, hUW, hWn⟩ := mem_filter.1 hW
  rw [mem_powerset] at hWT
  have hWU : W ≠ U := by
    rintro rfl
    refine hWn ⟨phi0 s t2, C.base (Or.inl rfl), fun _ _ => rfl, fun hRW => ?_⟩
    have : (R.filter fun r => phi0 s t2 r = cA) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro r hr
      exact hRU r (mem_filter.1 hr).1 (hRW (mem_filter.1 hr).1)
    rw [← hR, this]
    simp
  have hk : ∀ t ∈ W, t ∉ U → 3 ≤ S.dg W t + ((S.occ blk).rel (kind1 S blk p .skip) W t).card +
      (if t ∈ R ∧ R ⊆ W then 1 else 0) := by
    intro t ht htU
    by_contra hc
    have h3 : ∃ phi, Ext S blk U s s' t1 t2 p sp (W.erase t) phi := by
      by_contra h3
      have := hmin (W.erase t) (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hWT),
        subset_erase.2 ⟨hUW, htU⟩, h3⟩)
      have := card_erase_lt_of_mem ht
      omega
    obtain ⟨phi, h3⟩ := h3
    exact hWn (C.step_ext hUW ht htU h3 (by rw [← hR]; omega))
  have hrel : ∀ t, ((S.occ blk).rel (kind1 S blk p .skip) W t).card ≤ S.o t :=
    (S.occ blk).rel_card_le _ W
  obtain ⟨t0, h4, h5, h6⟩ := C.st.tight.exists_w_le hUW hWT hWU
  have h7 : t0 ∈ R ∧ R ⊆ W := by
    by_contra h7
    have h8 := hk t0 h4 h5
    have h9 := hrel t0
    rw [ite_eq_right h7] at h8
    unfold Sys.w at h6
    omega
  have hRW := h7.2
  -- the sums
  have hk' : ∀ t ∈ W \ U, 3 ≤ S.w W t + (if t ∈ R then 1 else 0) := by
    intro t ht
    have h8 := hk t (mem_sdiff.1 ht).1 (mem_sdiff.1 ht).2
    have h9 := hrel t
    simp only [hRW, and_true] at h8
    unfold Sys.w
    omega
  have hRW' : R ⊆ W \ U := fun r hr => mem_sdiff.2 ⟨hRW hr, hRU r hr⟩
  have s1 : ∑ t ∈ W \ U, (if t ∈ R then 1 else 0) = R.card := by
    rw [← card_filter]
    congr 1
    ext r
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hRW' h, h⟩⟩
  have s2 := Finset.sum_sdiff hUW (f := S.w W)
  have s3 := S.sum_w_le' hWT (C.st.tight.ne.mono hUW)
  have s4 := card_sdiff_add_card_eq_card hUW
  have s5 : ∑ t ∈ W \ U, 3 ≤ ∑ t ∈ W \ U, (S.w W t + (if t ∈ R then 1 else 0)) :=
    Finset.sum_le_sum hk'
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, s1] at s5
  let P : V → ℕ := fun t => ((W \ U).filter (S.Adj t)).card
  have hP : ∀ t, S.w W t = S.w U t + P t := by
    intro t
    have : S.dg W t = S.dg U t + P t := by
      unfold Sys.dg
      rw [← card_union_of_disjoint]
      · congr 1
        ext u
        simp only [mem_filter, mem_union, mem_sdiff]
        constructor
        · rintro ⟨h8, h9⟩
          by_cases h10 : u ∈ U
          · exact Or.inl ⟨h10, h9⟩
          · exact Or.inr ⟨⟨h8, h10⟩, h9⟩
        · rintro (⟨h8, h9⟩ | ⟨⟨h8, _⟩, h9⟩)
          · exact ⟨hUW h8, h9⟩
          · exact ⟨h8, h9⟩
      · rw [Finset.disjoint_left]
        intro u h8 h9
        exact (mem_sdiff.1 (mem_filter.1 h9).1).2 (mem_filter.1 h8).1
    unfold Sys.w
    omega
  have s6 : ∑ t ∈ U, S.w W t = ∑ t ∈ U, S.w U t + ∑ t ∈ U, P t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => hP t
  have s7 := C.st.tight.sum
  have hRP : R ⊆ (W \ U).filter (S.Adj s) := fun r hr => mem_filter.2 ⟨hRW' hr, hRs r hr⟩
  have s8 : R.card ≤ P s := card_le_card hRP
  have s9 : P s ≤ ∑ t ∈ U, P t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) C.ms
  have hcross : ∀ t ∈ U, ∀ u ∈ W, u ∉ U → S.Adj t u → t = s ∧ u ∈ R := by
    intro t ht u hu huU htu
    have h8 : t = s := by
      by_contra h8
      have h9 : ∑ x ∈ ({s, t} : Finset V), P x ≤ ∑ x ∈ U, P x := by
        refine Finset.sum_le_sum_of_subset ?_
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact C.ms
        · rw [mem_singleton.1 hx]; exact ht
      rw [Finset.sum_pair (Ne.symm h8)] at h9
      have h10 : 0 < P t := card_pos.2 ⟨u, mem_filter.2 ⟨mem_sdiff.2 ⟨hu, huU⟩, htu⟩⟩
      omega
    refine ⟨h8, ?_⟩
    have h9 : R = (W \ U).filter (S.Adj s) :=
      eq_of_subset_of_card_le hRP (by show P s ≤ _; omega)
    rw [h9]
    exact mem_filter.2 ⟨mem_sdiff.2 ⟨hu, huU⟩, h8 ▸ htu⟩
  have hw3 : ∀ t ∈ W, t ∉ U → S.w W t + (if t ∈ R then 1 else 0) = 3 := by
    intro t ht htU
    by_contra hc
    have h8 := Finset.sum_lt_sum hk' ⟨t, mem_sdiff.2 ⟨ht, htU⟩,
      lt_of_le_of_ne (hk' t (mem_sdiff.2 ⟨ht, htU⟩)) (Ne.symm hc)⟩
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, s1] at h8
    omega
  refine ⟨W, ⟨hUW, ⟨hWT, C.st.tight.ne.mono hUW, by omega⟩, hRW, ⟨t0, h7.1⟩, hcross, hw3, ?_⟩,
    hWn⟩
  intro e he heW
  obtain ⟨m1, m2⟩ := mem_sdiff.1 heW
  have h8 := hk _ m1 m2
  have h9 := hw3 _ m1 m2
  simp only [hRW, and_true] at h8
  unfold Sys.w at h9
  have h10 : ((S.occ blk).ends ((S.occ blk).tr e)).card ≤
      ((S.occ blk).rel (kind1 S blk p .skip) W ((S.occ blk).tr e)).card := by
    show S.o _ ≤ _; omega
  obtain ⟨_, h11, h12⟩ := Occ.asks_all h10 he rfl
  refine ⟨h11, fun u hu => mem_sdiff.2 ⟨h12 hu, fun huU => ?_⟩⟩
  obtain ⟨x, hx, h13, h14⟩ := (S.occ blk).exists_of_mem_supp hu
  have h15 := (C.st.sat x hx (h13 ▸ huU)).2
  rw [h14] at h15
  exact m2 (h15 h11)

/-- The rest `W - U` as a rooted system. -/
theorem cubW (hev : ∀ b, Even ((S.occ blk).bs b)) {W : Finset V}
    (H : StuckW S blk U (R S sp s' t1) W s) :
    Occ.Cub S.Adj ((S.occ blk).sub (W \ U)) (W \ U) (R S sp s' t1) := by
  set R := R S sp s' t1 with hR
  have hRU : ∀ r ∈ R, r ∉ U := fun r hr => C.R_not_U hr
  have hRs : ∀ r ∈ R, S.Adj s r := fun r hr => (C.mem_R.1 hr).2.1
  have hRW' : R ⊆ W \ U := fun r hr => mem_sdiff.2 ⟨H.RW hr, hRU r hr⟩
  have h2 := S.ends_card_le blk
  have hsW : s ∈ W := H.UW C.ms
  have hd : ∀ t ∈ W \ U, S.dg W t = S.dg (W \ U) t + (if t ∈ R then 1 else 0) := by
    intro t ht
    obtain ⟨m1, m2⟩ := mem_sdiff.1 ht
    unfold Sys.dg
    split_ifs with htR
    · rw [← card_insert_of_notMem (a := s)]
      · congr 1
        ext u
        simp only [mem_filter, mem_insert, mem_sdiff]
        constructor
        · rintro ⟨h3, h4⟩
          by_cases h5 : u ∈ U
          · exact Or.inl (H.cross u h5 t m1 m2 (S.symm _ _ h4)).1
          · exact Or.inr ⟨⟨h3, h5⟩, h4⟩
        · rintro (rfl | ⟨⟨h3, _⟩, h4⟩)
          · exact ⟨hsW, S.symm _ _ (hRs t htR)⟩
          · exact ⟨h3, h4⟩
      · intro h3
        exact (mem_sdiff.1 (mem_filter.1 h3).1).2 C.ms
    · rw [add_zero]
      congr 1
      ext u
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨⟨h3, fun h5 => htR (H.cross u h5 t m1 m2 (S.symm _ _ h4)).2⟩, h4⟩
      · rintro ⟨⟨h3, _⟩, h4⟩
        exact ⟨h3, h4⟩
  have hWT := H.tight.sub
  refine ⟨⟨S.symm, S.irrefl, fun e he => (Occ.mem_sub.1 he).2, hRW', ?_, ?_, ?_, ?_, ?_⟩,
    H.sat.nodbl h2, H.sat.size h2 hev⟩
  · intro t ht htR
    rw [Occ.sub_ends ht]
    have h3 := H.w3 t (mem_sdiff.1 ht).1 (mem_sdiff.1 ht).2
    have h4 := hd t ht
    rw [ite_eq_right htR] at h3 h4
    unfold Sys.w at h3
    show S.dg (W \ U) t + S.o t = 3
    omega
  · intro t htR
    have ht := hRW' htR
    rw [Occ.sub_ends ht]
    have h3 := H.w3 t (mem_sdiff.1 ht).1 (mem_sdiff.1 ht).2
    have h4 := hd t ht
    rw [ite_eq_left htR] at h3 h4
    unfold Sys.w at h3
    show S.dg (W \ U) t + S.o t = 1
    omega
  · intro Z hZ hne _ hdis
    obtain ⟨t, ht, u, hu, huZ, htu⟩ := H.tight.conn (hZ.trans sdiff_subset) hne (by
      rintro rfl
      exact (mem_sdiff.1 (hZ hsW)).2 C.ms)
    obtain ⟨m1, m2⟩ := mem_sdiff.1 (hZ ht)
    refine ⟨t, ht, u, mem_sdiff.2 ⟨hu, fun huU => ?_⟩, huZ, htu⟩
    exact (Finset.disjoint_left.1 hdis) ht (H.cross u huU t m1 m2 (S.symm _ _ htu)).2
  · intro Z hZ hne
    have hsZ : s ∉ Z := fun h3 => (mem_sdiff.1 (hZ h3)).2 C.ms
    have h3 := S.sum_dg_le (U := insert s Z)
      (insert_subset (hWT hsW) ((hZ.trans sdiff_subset).trans hWT)) (insert_nonempty _ _)
    rw [Finset.sum_insert hsZ, card_insert_of_notMem hsZ] at h3
    have h4 : (Z ∩ R).card ≤ S.dg (insert s Z) s := by
      refine card_le_card ?_
      intro r hr
      rw [mem_inter] at hr
      exact mem_filter.2 ⟨mem_insert_of_mem hr.1, hRs r hr.2⟩
    have h5 : ∑ t ∈ Z, (S.dg Z t + (if t ∈ R then 1 else 0)) ≤ ∑ t ∈ Z, S.dg (insert s Z) t := by
      refine Finset.sum_le_sum fun t ht => ?_
      split_ifs with htR
      · unfold Sys.dg
        rw [← card_insert_of_notMem (a := s)]
        · refine card_le_card ?_
          intro u hu
          rcases mem_insert.1 hu with rfl | hu
          · exact mem_filter.2 ⟨mem_insert_self _ _, S.symm _ _ (hRs t htR)⟩
          · obtain ⟨h5, h6⟩ := mem_filter.1 hu
            exact mem_filter.2 ⟨mem_insert_of_mem h5, h6⟩
        · intro h5
          exact hsZ (mem_filter.1 h5).1
      · exact S.dg_mono (subset_insert _ _) t
    have h6 : ∑ t ∈ Z, (if t ∈ R then 1 else 0) = (Z ∩ R).card := by
      rw [← card_filter]
      congr 1
    rw [Finset.sum_add_distrib, h6] at h5
    show ∑ t ∈ Z, S.dg Z t + _ ≤ _
    omega
  · intro h3
    exact absurd h3 H.Rne.ne_empty

/-- Colours on `U` and on `W - U` put together are good for `W`. -/
theorem combine {W : Finset V} (H : StuckW S blk U (R S sp s' t1) W s) {phi : V → Col}
    {k : β → Kind} (hk : ∀ c, k c = kind1 S blk p .skip c ∨ k c = .skip ∨ ∃ a, k c = .uni a)
    (h0 : ∀ t ∈ W \ U, phi t ≠ 0) (h1 : ∀ t ∈ W \ U, ∀ u ∈ W \ U, S.Adj t u → phi t ≠ phi u)
    (h3 : ∀ r ∈ R S sp s' t1, phi r = cA ∨ phi r = cB)
    (h4 : ∀ e ∈ ((S.occ blk).sub (W \ U)).E, k (blk e) = .sum →
      ((S.occ blk).sub (W \ U)).S phi (blk e) ≠ 0) :
    (S.occ blk).GoodOn S.Adj k W (fun t => if t ∈ U then phi0 s t2 t else phi t) := by
  have h2 := S.ends_card_le blk
  have hB := C.base (x := .skip) (Or.inl rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    by_cases htU : t ∈ U
    · simp only [htU, ite_true]; exact C.phi_ne0 t
    · simp only [htU, ite_false]; exact h0 t (mem_sdiff.2 ⟨ht, htU⟩)
  · have key : ∀ t ∈ U, ∀ u ∈ W, u ∉ U → S.Adj t u → phi0 s t2 t ≠ phi u := by
      intro t ht u hu huU htu
      obtain ⟨rfl, h6⟩ := H.cross t ht u hu huU htu
      rw [C.phi_s]
      rcases h3 u h6 with h7 | h7 <;> rw [h7]
      · exact cAZ.symm
      · exact cBZ.symm
    intro t ht u hu htu
    by_cases htU : t ∈ U <;> by_cases huU : u ∈ U
    · simp only [htU, huU, ite_true]; exact hB.prop t htU u huU htu
    · simp only [htU, huU, ite_true, ite_false]; exact key t htU u hu huU htu
    · simp only [htU, huU, ite_true, ite_false]
      exact (key u huU t ht htU (S.symm _ _ htu)).symm
    · simp only [htU, huU, ite_false]
      exact h1 t (mem_sdiff.2 ⟨ht, htU⟩) u (mem_sdiff.2 ⟨hu, huU⟩) htu
  · intro c
    have huni : ∀ a, (S.occ blk).BC (.uni a) W
        (fun t => if t ∈ U then phi0 s t2 t else phi t) c := by
      intro a h
      exfalso
      obtain ⟨t, ht⟩ := h
      rw [mem_inter] at ht
      by_cases htU : t ∈ U
      · have : t ∈ (S.occ blk).dbl c ∩ U := mem_inter.2 ⟨ht.1, htU⟩
        rw [C.st.sat.dbl_empty h2] at this
        simp at this
      · have : t ∈ (S.occ blk).dbl c ∩ (W \ U) := mem_inter.2 ⟨ht.1, mem_sdiff.2 ⟨ht.2, htU⟩⟩
        rw [H.sat.dbl_empty h2] at this
        simp at this
    cases hkc : k c with
    | skip => trivial
    | uni a => exact huni a
    | sum =>
      intro hne hcW
      by_cases hcU : (S.occ blk).supp c ⊆ U
      · have hk1 : kind1 S blk p .skip c = .sum := by
          rcases hk c with h5 | h5 | ⟨a, h5⟩
          · rw [← h5, hkc]
          · rw [hkc] at h5; cases h5
          · rw [hkc] at h5; cases h5
        have h5 := hB.bc c
        rw [hk1] at h5
        have h6 : ∑ t ∈ (S.occ blk).supp c, (if t ∈ U then phi0 s t2 t else phi t) =
            ∑ t ∈ (S.occ blk).supp c, phi0 s t2 t :=
          Finset.sum_congr rfl fun t ht => ite_eq_left (hcU ht)
        rw [h6]
        exact h5 hne hcU
      · rw [not_subset] at hcU
        obtain ⟨t, ht, htU⟩ := hcU
        obtain ⟨e, he, rfl, rfl⟩ := (S.occ blk).exists_of_mem_supp ht
        have heW : (S.occ blk).tr e ∈ W \ U := mem_sdiff.2 ⟨hcW ht, htU⟩
        have h5 := (H.sat e he heW).2
        have h6 : ∑ t ∈ (S.occ blk).supp (blk e), (if t ∈ U then phi0 s t2 t else phi t) =
            ∑ t ∈ (S.occ blk).supp (blk e), phi t :=
          Finset.sum_congr rfl fun t ht => ite_eq_right (mem_sdiff.1 (h5 ht)).2
        show ∑ t ∈ (S.occ blk).supp (blk e), (if t ∈ U then phi0 s t2 t else phi t) ≠ 0
        rw [h6]
        intro h8
        exact h4 e (Occ.mem_sub.2 ⟨he, heW⟩) hkc ((H.sat.S_eq h2 phi h5).trans h8)

/-- **Sections 6.4 and 6.5**: either everything is coloured, or we are in the last case:
`W = U + R`, every track of `R` has one open end, an odd number of blocks. -/
theorem ext_or_last (hev : ∀ b, Even ((S.occ blk).bs b)) :
    (∃ phi, Ext S blk U s s' t1 t2 p sp S.T phi) ∨
    ∃ W, StuckW S blk U (R S sp s' t1) W s ∧ W \ U = R S sp s' t1 ∧
      Odd (((S.occ blk).sub (W \ U)).E.image ((S.occ blk).sub (W \ U)).blk).card := by
  by_cases hn : ∃ phi, Ext S blk U s s' t1 t2 p sp S.T phi
  · exact Or.inl hn
  right
  obtain ⟨W, H, hWn⟩ := C.exists_W hn
  have hcub := C.cubW hev H
  rcases hcub.arms cAB cA0 cB0 H.Rne with ⟨phi, h1⟩ | ⟨h1, _, h2⟩
  · exfalso
    refine hWn ⟨_, C.combine H (fun c => Or.inl rfl) h1.ne0 h1.prop h1.root
      (fun e he _ => h1.bl e he), fun t ht => by simp only [ht, ite_true], fun _ => ?_⟩
    have : ((R S sp s' t1).filter fun r => (if r ∈ U then phi0 s t2 r else phi r) = cA) =
        (R S sp s' t1).filter fun r => phi r = cA :=
      filter_congr fun r hr => by rw [ite_eq_right (C.R_not_U hr)]
    rw [this]
    exact h1.even
  · exact ⟨W, H, h1, h2⟩

end Conf
end RightAngle
