module

public import Algorithm.Colr.Greedy
public import Algorithm.Colr.Solve
public import Algorithm.Colr.Pot
public import Algorithm.Colr.Rep
public import Algorithm.Colr.Bridge
public import Algorithm.Colr.Flip
public import Algorithm.Colr.Systems

/-!
# A piece without cycle: some candidate of `treeC` is an answer

`tree_ok`: if `P` holds the lists of a region `K` without cycle, which is a piece of the net `M`, and the
other pieces hang together, then some pair in `treeC P` solves the piece: one of the two colorings is good
for all blocks (`E1`), or the two together are (`E2`).

* **Blocks of exits**: `bl` numbers the blocks; `evs` are the exits in blocks of even size, the only ones
  the lists keep.  `e1_of_all` and `e_of_flip` count: from good blocks to `E1` and `E2`.
* **Lists of names**: what `classes`, `tracksN`, `kinds`, `once`, `guard` say about a named copy (`Nm`).
* **The tables of a piece**: `P.D`, `P.trs`, `prsN P.Sd P.tr` are a named copy of the system of the tracks
  of the region (`nmT`), and colors of the tracks give a coloring of the corners (`paint_ok`).
* **The lists follow the proof** (`tree_lists`): core, colors of the core; else the four tracks, the base
  coloring, the flip.
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr.Tree
open Algorithm.Colr RightAngle RightAngle.QuadComplex

variable {Q : Type} [Fintype Q] {S : QuadComplex Q}

/-! ## Blocks of exits

`bl` numbers the blocks of the piece `K` of the net `M`. -/

/-- The exits of the piece `K`. -/
def exs (S : QuadComplex Q) (K : Finset Q) : Finset (Sd Q) := univ.filter fun s => s.1 ∈ K ∧ S.lk s ≠ s

/-- The exits in the block `b`. -/
def cls (S : QuadComplex Q) (K : Finset Q) (bl : Sd Q → ℕ) (b : ℕ) : Finset (Sd Q) :=
  (exs S K).filter fun x => bl x = b

/-- The exits in blocks of even size. -/
def evs (S : QuadComplex Q) (K : Finset Q) (bl : Sd Q → ℕ) : Finset (Sd Q) :=
  (exs S K).filter fun e => (cls S K bl (bl e)).card % 2 = 0

theorem mem_exs {K : Finset Q} {s : Sd Q} : s ∈ exs S K ↔ s.1 ∈ K ∧ S.lk s ≠ s := by simp [exs]

theorem mem_cls {K : Finset Q} {bl : Sd Q → ℕ} {b : ℕ} {s : Sd Q} :
    s ∈ cls S K bl b ↔ s ∈ exs S K ∧ bl s = b := mem_filter

theorem mem_evs {K : Finset Q} {bl : Sd Q → ℕ} {s : Sd Q} :
    s ∈ evs S K bl ↔ s ∈ exs S K ∧ (cls S K bl (bl s)).card % 2 = 0 := mem_filter

theorem evs_exit {K : Finset Q} {bl : Sd Q → ℕ} : ∀ e ∈ evs S K bl, e.1 ∈ K ∧ S.lk e ≠ e := fun _ he =>
  mem_exs.1 (mem_evs.1 he).1

/-- Blocks of even size are not changed. -/
theorem evs_filter {K : Finset Q} {bl : Sd Q → ℕ} {e : Sd Q} (he : e ∈ evs S K bl) :
    (evs S K bl).filter (fun x => bl x = bl e) = cls S K bl (bl e) := by
  ext x
  rw [mem_filter, mem_evs, mem_cls]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact (mem_evs.1 he).2⟩, h2⟩

/-- A good block of two sides with the same axis: opposite pairs. -/
theorem pair_neg {g : Sd Q → SP} {p r : Sd Q} (hpr : p ≠ r) (ha : (g r).1 = (g p).1)
    (h : GoodS g {p, r}) : g r = neg (g p) := by
  have key : ∀ x y : SP, y.1 = x.1 → x ≠ y → y = neg x := by decide +kernel
  refine key _ _ ha fun h1 => Paint.not_goodS_pair hpr h1 ?_
  convert h

section Count
variable {M : Net S.nd} (hM : NetOk M) {q0 : Q} {bl : Sd Q → ℕ}
  (hbl : ∀ s t : Sd Q, bl s = bl t ↔ Paint.blk M (S.region q0) s = Paint.blk M (S.region q0) t)
include hM hbl

theorem cls_eq (r : Sd Q) : cls S (S.region q0) bl (bl r) =
    blockOf S.nd S.ex (S.region q0) (Paint.blk M (S.region q0)) (Paint.blk M (S.region q0) r) := by
  ext x
  simp only [mem_cls, mem_exs, hbl, blockOf, mem_filter, mem_ex, nd_iff]
  tauto

theorem cls_KKs {r : Sd Q} (hr : r ∈ KKs M (S.region q0)) :
    cls S (S.region q0) bl (bl r) = {r, M.lk r} := by
  rw [cls_eq hM hbl, blockOf_KKs hM hr]

theorem cls_TT {r : Sd Q} (hr : r ∈ TT M (S.region q0)) :
    cls S (S.region q0) bl (bl r) = TT M (S.region q0) := by
  rw [cls_eq hM hbl, blockOf_TT hM hr]

theorem evs_KKs {r : Sd Q} (hr : r ∈ KKs M (S.region q0)) : r ∈ evs S (S.region q0) bl := by
  have h := mem_KKs.1 hr
  refine mem_evs.2 ⟨mem_exs.2 ⟨nd_iff.1 h.2.1, mem_ex.1 (hM.ex _ h.1)⟩, ?_⟩
  rw [cls_KKs hM hbl hr, card_pair h.1.symm]

theorem evs_TT {r : Sd Q} (hr : r ∈ TT M (S.region q0)) (h2 : (TT M (S.region q0)).card % 2 = 0) :
    r ∈ evs S (S.region q0) bl := by
  have h := mem_TT.1 hr
  refine mem_evs.2 ⟨mem_exs.2 ⟨nd_iff.1 h.2.1, mem_ex.1 (hM.ex _ h.1)⟩, ?_⟩
  rw [cls_TT hM hbl hr, h2]

/-- An exit in a block of even size has a link in the net. -/
theorem evs_cases {r : Sd Q} (hr : r ∈ evs S (S.region q0) bl) :
    r ∈ KKs M (S.region q0) ∨ r ∈ TT M (S.region q0) := by
  obtain ⟨h1, h2⟩ := mem_evs.1 hr
  have h3 := nd_iff.2 (mem_exs.1 h1).1
  by_cases h4 : M.lk r = r
  · exfalso
    have h5 : cls S (S.region q0) bl (bl r) = {r} := by
      ext x
      rw [mem_cls, mem_singleton, hbl]
      constructor
      · rintro ⟨_, h6⟩
        by_contra h7
        rcases Paint.blk_eq h7 h6 with h8 | ⟨_, h8, _⟩
        · apply h7
          rw [← M.inv x, h8, h4]
        · exact h8 h4
      · rintro rfl; exact ⟨h1, rfl⟩
    rw [h5, card_singleton] at h2
    cases h2
  · by_cases h5 : S.nd (M.lk r) = S.region q0
    · exact Or.inl (mem_KKs.2 ⟨h4, h3, h5⟩)
    · exact Or.inr (mem_TT.2 ⟨h4, h3, h5⟩)

/-- The block of the links to the other pieces is good, if it is good when it has even size. -/
theorem good_TT {f : Sd Q → Col × Col} {B : Finset (Sd Q)}
    (h : ∀ e ∈ evs S (S.region q0) bl, cls S (S.region q0) bl (bl e) ≠ B →
      GoodS (spS f) (cls S (S.region q0) bl (bl e))) (hne : (TT M (S.region q0)).Nonempty)
    (hB : TT M (S.region q0) ≠ B) : GoodS (spS f) (TT M (S.region q0)) := by
  obtain ⟨r, hr⟩ := hne
  by_cases h2 : (TT M (S.region q0)).card % 2 = 0
  · have h3 := h r (evs_TT hM hbl hr h2)
    rw [cls_TT hM hbl hr] at h3
    exact h3 hB
  · exact goodS_of_odd _ (Nat.odd_iff.2 (by omega))

/-- All blocks of even size good: the coloring is an answer. -/
theorem e1_of_all {f : Sd Q → Col × Col} (hP : S.Paints (S.region q0) f) (hb : brk (S.region q0) f = 0)
    (h : ∀ e ∈ evs S (S.region q0) bl, GoodS (spS f) (cls S (S.region q0) bl (bl e))) :
    E1 M (S.region q0) f := by
  refine e1_of_good hP (by rw [hb]; exact h_nonneg _) (fun r hr => ?_) fun hne => ?_
  · have h1 := h r (evs_KKs hM hbl hr)
    rwa [cls_KKs hM hbl hr] at h1
  · refine good_TT hM hbl (B := ∅) (fun e he _ => h e he) hne hne.ne_empty

/-- **The count for base and flip.**  `f` is good for all blocks but that of `p`, `g` for all but one,
and for that of `p` in any case; the block of `p` has two exits, of the same axis for `f` and for `g`. -/
theorem e_of_flip {f g : Sd Q → Col × Col} (hf : S.Paints (S.region q0) f)
    (bf : brk (S.region q0) f = 0) (hg : S.Paints (S.region q0) g) (bg : brk (S.region q0) g = 0)
    {p p' : Sd Q} (hp : p ∈ evs S (S.region q0) bl) (hpp : p ≠ p')
    (hcls : cls S (S.region q0) bl (bl p) = {p, p'}) (af : (spS f p').1 = (spS f p).1)
    (ag : (spS g p').1 = (spS g p).1)
    (hf' : ∀ e ∈ evs S (S.region q0) bl, bl e ≠ bl p → GoodS (spS f) (cls S (S.region q0) bl (bl e)))
    {b1 : ℕ} (hg' : ∀ e ∈ evs S (S.region q0) bl, bl e = bl p ∨ bl e ≠ b1 →
      GoodS (spS g) (cls S (S.region q0) bl (bl e))) :
    E1 M (S.region q0) f ∨ E1 M (S.region q0) g ∨ E2 M (S.region q0) f g := by
  have b0f : (brk (S.region q0) f : ℤ) ≤ S.paint.h (S.region q0) := by rw [bf]; exact h_nonneg _
  have b0g : (brk (S.region q0) g : ℤ) ≤ S.paint.h (S.region q0) := by rw [bg]; exact h_nonneg _
  by_cases h0 : GoodS (spS f) (cls S (S.region q0) bl (bl p))
  · left
    refine e1_of_all hM hbl hf bf fun e he => ?_
    by_cases h1 : bl e = bl p
    · rw [h1]; exact h0
    · exact hf' e he h1
  right
  have hneg : spS g p' = neg (spS g p) := by
    refine pair_neg hpp ag ?_
    rw [← hcls]
    exact hg' p hp (Or.inl rfl)
  have hB : ∀ e ∈ evs S (S.region q0) bl, cls S (S.region q0) bl (bl e) ≠ cls S (S.region q0) bl b1 →
      GoodS (spS g) (cls S (S.region q0) bl (bl e)) := fun e he h1 =>
    hg' e he (Or.inr fun h2 => h1 (by rw [h2]))
  have hKg : ∀ r ∈ KKs M (S.region q0), {r, M.lk r} ≠ cls S (S.region q0) bl b1 →
      GoodS (spS g) {r, M.lk r} := fun r hr h1 => by
    have h2 := hB r (evs_KKs hM hbl hr)
    rw [cls_KKs hM hbl hr] at h2
    exact h2 h1
  rcases evs_cases hM hbl hp with h1 | h1
  · left
    have h2 : M.lk p = p' := by
      have h3 := cls_KKs hM hbl h1
      rw [hcls] at h3
      have h4 : p' ∈ ({p, M.lk p} : Finset (Sd Q)) := by rw [← h3]; simp
      rw [mem_insert, mem_singleton] at h4
      exact (h4.resolve_left hpp.symm).symm
    exact e1_of_flip hg b0g h1 (by rw [h2]; exact hneg) hKg (good_TT hM hbl hB)
  · right
    have hT := cls_TT hM hbl h1
    rw [hcls] at hT
    have heq : spS f p' = spS f p := by
      by_contra h2
      have key : ∀ x y : SP, y.1 = x.1 → y ≠ x → y = neg x := by decide +kernel
      apply h0
      rw [hcls]
      refine Or.inr ⟨p, by simp, p', by simp, hpp, key _ _ af h2, fun r hr _ => by simpa using hr⟩
    refine e2_of_flip hf hg b0f b0g hpp hT.symm heq hneg (fun r hr => ?_) hKg
    have h2 := hf' r (evs_KKs hM hbl hr) fun h3 => ?_
    · rwa [cls_KKs hM hbl hr] at h2
    · have h4 : r ∈ cls S (S.region q0) bl (bl p) := by
        rw [← h3]; exact mem_cls.2 ⟨(mem_evs.1 (evs_KKs hM hbl hr)).1, rfl⟩
      rw [cls_TT hM hbl h1] at h4
      exact (mem_TT.1 h4).2.2 (mem_KKs.1 hr).2.2

end Count

/-! ## Lists of names -/

section Names
variable {V ι β : Type*} {O : Occ V ι β} {Adj : V → V → Prop} {T0 : Finset V} {D : Oc}
  {A : List (ℕ × ℕ)} {v : V → ℕ} {n : ι → ℕ} {bn : β → ℕ}

/-- An empty support in the lists. -/
theorem supp_zero (N : Nm O Adj T0 D A v n bn) (b : β) : (D.supp (bn b)).length = 0 ↔ O.supp b = ∅ := by
  rw [(N.supp_rl b).length_eq_zero, not_nonempty_iff_eq_empty]

/-- `once` is `onceS`. -/
theorem once_eq (N : Nm O Adj T0 D A v n bn) (phi : List Col) (b : β) :
    once D phi (bn b) = onceS O (fun t => clr phi (v t)) b := by
  have h : ∀ c : Col, decide (((D.dbl (bn b)).filter fun t => decide (clr phi t = c)).length = 1) =
      decide (((O.dbl b).filter fun t => clr phi (v t) = c).card = 1) := fun c => by
    refine decide_eq_decide.2 (Eq.congr ((Rl.card ((N.dbl_rl b).filter
      (q := fun t => clr phi (v t) = c) fun t _ => decide_eq_true_iff) ?_).trans ?_) rfl)
    · intro t ht u hu
      simp only [mem_filter] at ht hu
      obtain ⟨e, he, h1, _⟩ := O.exists_of_mem_dbl ht.1
      obtain ⟨e', he', h2, _⟩ := O.exists_of_mem_dbl hu.1
      exact N.v_inj t (h1 ▸ N.mem e he) u (h2 ▸ N.mem e' he')
    · congr!
  unfold once onceS
  simp only [h]
  rfl

/-- `guard` is `Fb`. -/
theorem guard_ok (N : Nm O Adj T0 D A v n bn) (h2 : ∀ t, (O.ends t).card ≤ 2) (b1 : β) (phi : List Col)
    {t : V} (ht : t ∈ T0) :
    (∀ c, c ∈ guard D (bn b1) phi (v t) ↔ c ∈ Fb O b1 (fun t => clr phi (v t)) t) ∧
      (guard D (bn b1) phi (v t)).length = (Fb O b1 (fun t => clr phi (v t)) t).card := by
  have hd : ∀ b, v t ∈ D.dbl (bn b) ↔ t ∈ O.dbl b := fun b => by
    rw [(N.dbl_rl b).2]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨e, he, h1, _⟩ := O.exists_of_mem_dbl hu
      rwa [← N.v_inj u (h1 ▸ N.mem e he) t ht h]
    · exact fun h => ⟨t, h, rfl⟩
  unfold guard
  cases e : D.bks.find? fun b => decide (b ≠ bn b1 ∧ (D.supp b).length = 0 ∧ v t ∈ D.dbl b) with
  | none =>
    have h1 := List.find?_eq_none.1 e
    rw [Fb_empty]
    · simp
    · intro b k1 k2 k3
      obtain ⟨x, hx, _, rfl⟩ := O.exists_of_mem_dbl k3
      refine h1 _ (N.mem_bks.2 ⟨x, hx, rfl⟩) (decide_eq_true ⟨N.bn_inj.ne k1, ?_, (hd _).2 k3⟩)
      exact (supp_zero N _).2 k2
  | some b' =>
    obtain ⟨x, hx, rfl⟩ := N.mem_bks.1 (List.mem_of_find?_eq_some e)
    have h1 := List.find?_some e
    rw [decide_eq_true_iff, supp_zero N, hd] at h1
    obtain ⟨k1, k2, k3⟩ := h1
    rw [Fb_eq (h2 t) (fun h => k1 (by rw [h])) k2 k3]
    simp only [once_eq N]
    exact three_filter _

end Names

/-! ## The tables of a piece without cycle -/

/-- The number of the block of a side. -/
def bl (nm : Q → ℕ) (P : Pc) (s : Sd Q) : ℕ := P.bk.getD (num nm s) 0

/-- The number of a track. -/
def vt (S : QuadComplex Q) (q0 : Q) (nm : Q → ℕ) (P : Pc) (t : Body.Trk Q) : ℕ :=
  if h : ∃ s, (S.rb q0).tr s = t then P.tr.getD (num nm h.choose) 0 else 0

/-- The system of the tracks of the piece, with the exits in blocks of even size. -/
def sy {q0 : Q} {L : LTree (Body.Trk Q) (Sd Q)} (nm : Q → ℕ) (P : Pc)
    (R : TreeRep S (S.region q0) (S.rb q0) L) : Sys (Body.Trk Q) (Sd Q) :=
  R.sys (evs S (S.region q0) (bl nm P)) evs_exit

section Tables
variable {nm : Q → ℕ} {M : Net S.nd} {q0 : Q} {P : Pc} (H : PcRep S nm M (S.region q0) P)
include H

theorem lkK_num (s : Sd Q) (d : ℕ) : P.lkK.getD (num nm s) d = num nm ((S.rb q0).lk s) := by
  rw [Pc.getD_lkK (H.num_lt s)]
  by_cases h : s.1 ∈ S.region q0
  · rw [ite_eq_left (Pc.inn_iff.2 (by rw [num_div, H.mem]; exact h)), H.lk, hl_eq_rb h]
  · have h1 : (S.rb q0).lk s = s := by
      by_contra h1; exact h (rb_ne h1).1
    rw [ite_eq_right fun h2 => h (by rwa [Pc.inn_iff, num_div, H.mem] at h2), h1]

theorem tr_iff (s t : Sd Q) : P.tr.getD (num nm s) 0 = P.tr.getD (num nm t) 0 ↔
    (S.rb q0).tr s = (S.rb q0).tr t :=
  tracks_iff H.inj H.num_lt (fun _ ha => H.num_surj ha) (fun s => lkK_num H s _) s t

theorem vt_tr (s : Sd Q) : vt S q0 nm P ((S.rb q0).tr s) = P.tr.getD (num nm s) 0 := by
  have h1 : ∃ s', (S.rb q0).tr s' = (S.rb q0).tr s := ⟨s, rfl⟩
  have h2 : vt S q0 nm P ((S.rb q0).tr s) = P.tr.getD (num nm h1.choose) 0 := dite_eq_left h1
  rw [h2, tr_iff H]; exact h1.choose_spec

theorem tr_lt (x : ℕ) : P.tr.getD x 0 < 4 * P.q :=
  classes_lt ((Nat.zero_le _).trans_lt (H.num_lt (q0, 0))) _ _

theorem vt_lt (t : Body.Trk Q) : vt S q0 nm P t < 4 * P.q := by
  unfold vt
  split_ifs
  · exact tr_lt H _
  · exact (Nat.zero_le _).trans_lt (H.num_lt (q0, 0))

theorem of_Sd {y : ℕ} (h : y ∈ P.Sd) : ∃ s : Sd Q, num nm s = y ∧ s.1 ∈ S.region q0 := by
  obtain ⟨s, rfl⟩ := H.num_surj (Pc.mem_Sd.1 h).1
  exact ⟨s, rfl, (H.mem_Sd s).1 h⟩

theorem mem_DE (s : Sd Q) : num nm s ∈ P.D.E ↔ s ∈ evs S (S.region q0) (bl nm P) := by
  have h1 : (P.ex.filter fun x => decide (P.bk.getD x 0 = P.bk.getD (num nm s) 0)).length =
      (cls S (S.region q0) (bl nm P) (bl nm P s)).card := by
    refine H.length_num (P.nodup_ex.filter _) (fun a ha => PcRep.lt_of_ex (List.mem_filter.1 ha).1)
      fun t => ?_
    rw [List.mem_filter, decide_eq_true_iff, mem_cls, mem_exs, H.mem_ex]
    rfl
  show num nm s ∈ P.ex.filter _ ↔ _
  rw [List.mem_filter, decide_eq_true_iff, h1, mem_evs, mem_exs, H.mem_ex]

variable {L : LTree (Body.Trk Q) (Sd Q)} (R : TreeRep S (S.region q0) (S.rb q0) L)

theorem vt_inj : ∀ t ∈ (sy nm P R).T, ∀ u ∈ (sy nm P R).T, vt S q0 nm P t = vt S q0 nm P u → t = u := by
  intro t ht u hu h
  obtain ⟨s, _, rfl⟩ := R.sys_T.1 ht
  obtain ⟨s', _, rfl⟩ := R.sys_T.1 hu
  rw [vt_tr H, vt_tr H] at h
  exact (tr_iff H _ _).1 h

/-- The list of the tracks. -/
theorem rl_trs : Rl (vt S q0 nm P) P.trs (sy nm P R).T := by
  refine ⟨P.nodup_trs, fun x => ?_⟩
  unfold Pc.trs
  rw [List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, rfl, hs⟩ := of_Sd H hy
    exact ⟨_, R.sys_mem hs, vt_tr H s⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := R.sys_T.1 ht
    exact ⟨_, (H.mem_Sd s).2 hs, (vt_tr H s).symm⟩

theorem mem_A {t u : Body.Trk Q} (ht : t ∈ (sy nm P R).T) (hu : u ∈ (sy nm P R).T) :
    (vt S q0 nm P t, vt S q0 nm P u) ∈ prsN P.Sd P.tr ↔ (sy nm P R).Adj t u := by
  refine Iff.trans ?_ R.sys_adj.symm
  obtain ⟨s, _, rfl⟩ := R.sys_T.1 ht
  obtain ⟨s', _, rfl⟩ := R.sys_T.1 hu
  rw [mem_prsN]
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨r, rfl, hr⟩ := of_Sd H hy
    rw [← num_nx] at h2
    rw [vt_tr H, tr_iff H] at h1 h2
    exact ⟨r, hr, h1, h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨num nm r, (H.mem_Sd r).2 hr, by rw [← h1, vt_tr H], by rw [← h2, vt_tr H, num_nx]⟩

/-- **The lists of `treeC` are a named copy of the system.** -/
theorem nmT : Nm ((sy nm P R).occ (bl nm P)) (sy nm P R).Adj (sy nm P R).T P.D (prsN P.Sd P.tr)
    (vt S q0 nm P) (num nm) id where
  nd := P.nodup_DE
  E x := by
    constructor
    · intro h
      obtain ⟨s, rfl⟩ := H.num_surj (PcRep.lt_of_ex (List.mem_filter.1 h).1)
      exact ⟨s, (mem_DE H s).1 h, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact (mem_DE H s).2 hs
  lt e _ := by
    show num nm e < P.tr.length ∧ num nm e < P.bk.length
    simp [H.num_lt e]
  tr e he := by
    show P.tr.getD (num nm e) 0 = vt S q0 nm P ((sy nm P R).tr e)
    rw [show (sy nm P R).tr e = (S.rb q0).tr e from R.sys_tr he, vt_tr H]
  blk _ _ := rfl
  mem e he := (sy nm P R).tr_mem e he
  n_inj _ _ _ _ h := num_inj H.inj h
  v_inj := vt_inj H R
  bn_inj := Function.injective_id
  adj _ ht _ hu := mem_A H R ht hu

/-- Colors of the tracks give a painting of the piece. -/
theorem paint_ok (hT : S.Tr (S.region q0)) {phi : List Col} {k : ℕ → Kind}
    (h : ((sy nm P R).occ (bl nm P)).GoodOn (sy nm P R).Adj k (sy nm P R).T
      fun t => clr phi (vt S q0 nm P t)) :
    ∃ w, Painted (S.region q0) (S.rb q0) (fun t => clr phi (vt S q0 nm P t)) w (rd nm (P.paintT phi)) := by
  have hc : ∀ s : Sd Q, clr (axes (4 * P.q) P.tr phi) (num nm s) =
      clr phi (vt S q0 nm P ((S.rb q0).tr s)) := fun s => by rw [clr_axes (H.num_lt s), vt_tr H]
  obtain ⟨w, w1, w2, w3⟩ := potL_ok H.inj H.lt (rb_tree hT)
    (χ := fun s => clr phi (vt S q0 nm P ((S.rb q0).tr s))) (fun s _ => by rw [Body.tr_op])
    (fun s => by rw [Body.tr_lk]) H.nodup (fun y => ⟨fun hy => by
      obtain ⟨x, rfl⟩ := H.surj y (H.mem_lt y hy)
      exact ⟨x, (H.mem x).1 hy, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact (H.mem x).2 hx⟩)
    (fun s => lkK_num H s _) hc
  refine ⟨w, R.painted (E0 := evs S (S.region q0) (bl nm P)) (h0 := evs_exit) h.ne0 h.prop w1 w2
    fun s _ => ?_⟩
  unfold rd Pc.paintT
  rw [fg_fw0 (H.num_lt s), hc]
  exact Prod.ext (w3 s) (congrArg (· + _) (w3 s))

/-- The tracks that keep their colors. -/
theorem rl_keep {Us : Finset (Body.Trk Q)} (hUT : Us ⊆ (sy nm P R).T) {U : List ℕ}
    (hU : Rl (vt S q0 nm P) U Us) {r : Body.Trk Q} (hr : r ∈ (sy nm P R).T) :
    Rl (vt S q0 nm P) (around (prsN P.Sd P.tr) U P.trs (vt S q0 nm P r) (4 * P.q) ++ [vt S q0 nm P r])
      (insert r (Around (sy nm P R) Us r)) := by
  have hT := rl_trs H R
  have hi := vt_inj H R
  have hA : ∀ p ∈ (prsN P.Sd P.tr).filter fun p => decide (p.1 ≠ vt S q0 nm P r ∧ p.2 ≠ vt S q0 nm P r),
      p.1 < 4 * P.q ∧ p.2 < 4 * P.q := by
    intro p hp
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hp).1
    exact ⟨tr_lt H _, tr_lt H _⟩
  have key : ∀ t ∈ (sy nm P R).T, ∀ u ∈ (sy nm P R).T, (classes (4 * P.q) ((prsN P.Sd P.tr).filter fun p =>
      decide (p.1 ≠ vt S q0 nm P r ∧ p.2 ≠ vt S q0 nm P r))).getD (vt S q0 nm P t) 0 =
      (classes (4 * P.q) ((prsN P.Sd P.tr).filter fun p =>
      decide (p.1 ≠ vt S q0 nm P r ∧ p.2 ≠ vt S q0 nm P r))).getD (vt S q0 nm P u) 0 ↔
      Relation.EqvGen (AdjOff (sy nm P R) r) t u := by
    intro t ht u hu
    rw [classes_ok hA (vt_lt H t) (vt_lt H u)]
    refine eqvGen_names hi ?_ ?_ ht hu
    · rintro a b ⟨h1, h2, h3⟩
      have ha := (sy nm P R).adj_mem _ _ h1
      have hb := (sy nm P R).adj_mem _ _ ((sy nm P R).symm _ _ h1)
      exact ⟨ha, hb, List.mem_filter.2 ⟨(mem_A H R ha hb).2 h1, decide_eq_true
        ⟨fun h => h2 (hi _ ha _ hr h), fun h => h3 (hi _ hb _ hr h)⟩⟩⟩
    · intro a b h
      obtain ⟨h1, h2⟩ := List.mem_filter.1 h
      rw [decide_eq_true_iff] at h2
      obtain ⟨s, hs, h3⟩ := List.mem_map.1 h1
      obtain ⟨x, rfl, hx⟩ := of_Sd H hs
      rw [← num_nx, ← vt_tr H, ← vt_tr H, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      refine ⟨_, R.sys_mem hx, _, R.sys_mem (s := x.nx) hx, rfl, rfl,
        (mem_A H R (R.sys_mem hx) (R.sys_mem (s := x.nx) hx)).1 h1, fun h => h2.1 (by rw [h]),
        fun h => h2.2 (by rw [h])⟩
  have hmem : ∀ x, x ∈ around (prsN P.Sd P.tr) U P.trs (vt S q0 nm P r) (4 * P.q) ↔
      ∃ t ∈ Around (sy nm P R) Us r, vt S q0 nm P t = x := by
    intro x
    unfold around
    rw [List.mem_filter, hT.2]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      rw [Bool.and_eq_true, decide_eq_true_iff, List.any_eq_true] at h
      obtain ⟨h1, x, hx, h2⟩ := h
      obtain ⟨u, hu, rfl⟩ := (hU.2 x).1 hx
      exact ⟨t, Flip.mem_around.2 ⟨ht, fun h => h1 (by rw [h]), u, hu,
        ((key t ht u (hUT hu)).1 (of_decide_eq_true h2)).symm⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨h1, h2, u, hu, h3⟩ := Flip.mem_around.1 ht
      refine ⟨⟨t, h1, rfl⟩, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_iff, List.any_eq_true]
      exact ⟨fun h => h2 (hi _ h1 _ hr h), _, (hU.2 _).2 ⟨u, hu, rfl⟩,
        decide_eq_true ((key t h1 u (hUT hu)).2 h3.symm)⟩
  refine ⟨List.nodup_append.2 ⟨hT.1.filter _, List.nodup_singleton _, ?_⟩, fun x => ?_⟩
  · intro a ha b hb hab
    obtain ⟨t, ht, rfl⟩ := (hmem a).1 ha
    rw [List.mem_singleton] at hb
    obtain ⟨h1, h2, _⟩ := Flip.mem_around.1 ht
    exact h2 (hi _ h1 _ hr (hab.trans hb))
  · rw [List.mem_append, hmem, List.mem_singleton]
    constructor
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · exact ⟨t, mem_insert_of_mem ht, rfl⟩
      · exact ⟨r, mem_insert_self _ _, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rcases mem_insert.1 ht with rfl | ht
      · exact Or.inr rfl
      · exact Or.inl ⟨t, ht, rfl⟩

end Tables

/-! ## The lists of `treeC` follow the proof -/

section Lists
variable {V ι : Type*} {Sy : Sys V ι} {blk : ι → ℕ}

/-- `φ` is proper, and good for the blocks in `B` whenever opposite pairs are as the spines say. -/
def OkB (sp : ∀ s, Spine Sy blk s) (φ : V → Col) (B : ℕ → Prop) : Prop :=
  (Sy.occ blk).GoodOn Sy.Adj (fun _ => .skip) Sy.T φ ∧
    ∀ Rt : ι → ι → Prop, (∀ p ∈ Sy.E, ∀ q ∈ Sy.E, p ≠ q → Sy.tr p = Sy.tr q → Rt p q) →
      (∀ s, (sp s).SignRule φ Rt) → ∀ b, (∃ e ∈ Sy.E, blk e = b) → B b → (Sy.occ blk).GoodB Rt φ b

theorem goodOn_skip {β : Type*} {O : Occ V ι β} {Adj : V → V → Prop} {k : β → Kind} {Z : Finset V}
    {φ : V → Col} (h : O.GoodOn Adj k Z φ) : O.GoodOn Adj (fun _ => .skip) Z φ :=
  ⟨h.ne0, h.prop, fun _ => trivial⟩

variable {D : Oc} {A : List (ℕ × ℕ)} {v : V → ℕ} {n : ι → ℕ}

/-- **Some candidate for the colors of the tracks is as the proof wants it.** -/
theorem tree_lists (N : Nm (Sy.occ blk) Sy.Adj Sy.T D A v n id) {m NN : ℕ} (hm : ∀ e ∈ Sy.E, blk e < m)
    (hv : ∀ t ∈ Sy.T, v t < NN) (hev : ∀ b, Even ((Sy.occ blk).bs b)) {T U : List ℕ}
    (hT : Rl v T Sy.T) (hU : U = core A D (D.kinds m) T)
    (hA : ∀ Us ⊆ Sy.T, Rl v U Us → ∀ r ∈ Sy.T,
      Rl v (around A U T (v r) NN ++ [v r]) (insert r (Around Sy Us r))) (sp : ∀ s, Spine Sy blk s) :
    OkB sp (fun t => clr (fill A D (D.kinds m) [] U
      (msolve A U ⟨D.E.filter fun e => decide (D.t e ∈ U), D.tr, D.blk⟩ NN) T) (v t)) (fun _ => True) ∨
    ∃ c ∈ flips A D (D.kinds m) U T NN, OkB sp (fun t => clr c.1 (v t)) (fun _ => True) ∨
      OkB sp (fun t => clr c.2 (v t)) (fun _ => True) ∨
      ∃ p ∈ Sy.E, ∃ p' ∈ Sy.E, p ≠ p' ∧ (∀ x ∈ Sy.E, blk x = blk p ↔ x = p ∨ x = p') ∧
        clr c.1 (v (Sy.tr p')) = clr c.1 (v (Sy.tr p)) ∧ clr c.2 (v (Sy.tr p')) = clr c.2 (v (Sy.tr p)) ∧
        OkB sp (fun t => clr c.1 (v t)) (fun b => b ≠ blk p) ∧
        ∃ b1, OkB sp (fun t => clr c.2 (v t)) (fun b => b = blk p ∨ b ≠ b1) := by
  have hs := Sy.symm
  have hi := Sy.irrefl
  have h2 := Sy.ends_card_le blk
  have hkind : ∀ e ∈ (Sy.occ blk).E, KK (D.kinds m) id ((Sy.occ blk).blk e) =
      (Sy.occ blk).kind0 ((Sy.occ blk).blk e) := fun e he =>
    (N.kinds_eq (hm e he)).trans (ite_eq_left (hev _))
  obtain ⟨Us, hUT, hUr, h3, hre⟩ := N.core_ok (k := D.kinds m) subset_rfl hT
  rw [← hU] at hUr
  simp only [Occ.rel_congr_kind _ hkind] at h3 hre
  -- the refill from the core
  have hfill : ∀ (k' : List Kd) (κ : ℕ → Kind) (phi0 : List Col), phi0.length = NN →
      (∀ e ∈ (Sy.occ blk).E, KK k' id ((Sy.occ blk).blk e) = κ ((Sy.occ blk).blk e)) →
      (Sy.occ blk).GoodOn Sy.Adj κ Us (fun t => clr phi0 (v t)) →
      (∀ Y, Us ⊆ Y → Y ⊆ Sy.T → Y ≠ Us → ∃ t ∈ Y, t ∉ Us ∧
        (Y.filter (Sy.Adj t)).card + ((Sy.occ blk).rel κ Y t).card ≤ 2) →
      (Sy.occ blk).GoodOn Sy.Adj κ Sy.T (fun t => clr (fill A D k' [] U phi0 T) (v t)) ∧
        ∀ t ∈ Us, clr (fill A D k' [] U phi0 T) (v t) = clr phi0 (v t) := by
    intro k' κ phi0 hl hκ h0 hr
    obtain ⟨c1, c2, _, _⟩ := N.fill_ok hs hi (F := []) hUT subset_rfl hUr hT
      (fun t ht => by rw [hl]; exact hv t ht) ((Occ.goodOn_congr_kind hκ).2 h0) fun Y y1 y2 y3 => by
        obtain ⟨t, d1, d2, d3⟩ := hr Y y1 y2 y3
        exact ⟨t, d1, d2, by rw [Occ.rel_congr_kind _ hκ]; simpa using d3⟩
    exact ⟨(Occ.goodOn_congr_kind hκ).1 c1, c2⟩
  -- the core can be colored
  by_cases h0 : (Sy.occ blk).GoodOn Sy.Adj (Sy.occ blk).kind0 Us fun t => clr
      (msolve A U ⟨D.E.filter fun e => decide (D.t e ∈ U), D.tr, D.blk⟩ NN) (v t)
  · left
    obtain ⟨c1, -⟩ := hfill _ _ _ (length_msolve _ _) hkind h0 hre
    exact ⟨goodOn_skip c1, fun Rt hRt _ b hb _ => Occ.goodB_of_kind0 c1 Sy.tr_mem h2 hRt rfl hb⟩
  right
  -- four tracks
  have hne : Us.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    exact h0 (Occ.goodOn_empty _ _ _ _)
  obtain ⟨k1, k2, k3, k4⟩ := Sys.stuck_of_three hev hUT hne h3
  have hst : Sy.Stuck blk Us := by
    refine ⟨k1, k2, k3, k4, ?_⟩
    rcases (N.sub hUT hUr).msolve_ok hUT hUr hv k4 with h | h | h
    · exact absurd (k3.good_of_sum h2 h) h0
    · exfalso
      obtain ⟨e, he, h5⟩ := h.odd
      have h6 := k3.even h2 hev he
      have h7 : ((Sy.occ blk).sub Us).bs ((Sy.occ blk).blk e) = 3 := h5
      rw [h7] at h6
      exact absurd h6 (by decide)
    · exact h
  obtain ⟨s, s', t1, t2, p, p', C⟩ := hst.exists_conf sp
  have hbase : ∀ t ∈ Us, clr (base NN (v s) (v s') (v t1) (v t2)) (v t) = Conf.phi0 s t2 t := by
    intro t ht
    have hvi : ∀ u ∈ Us, (v u = v t ↔ u = t) := fun u hu =>
      ⟨N.v_inj u (hUT hu) t (hUT ht), fun h => by rw [h]⟩
    unfold base
    simp only [clr_set, List.length_set, List.length_replicate, hvi _ C.ms, hvi _ C.ms', hvi _ C.mt1,
      hvi _ C.mt2, hv _ (hUT C.ms), hv _ (hUT C.ms'), hv _ (hUT C.mt1), hv _ (hUT C.mt2), and_true]
    have n0 := Sys.adj_ne C.hss
    rcases C.mem_cases ht with h | h | h | h
    · rw [h, C.phi_s, ite_eq_left rfl]; rfl
    · rw [h, C.phi_s', ite_eq_right n0, ite_eq_left rfl]; rfl
    · rw [h, C.phi_t1, ite_eq_right (Sys.adj_ne C.adj1), ite_eq_right C.n1, ite_eq_left rfl]; rfl
    · rw [h, C.phi_t2, ite_eq_right C.n2, ite_eq_right C.n3, ite_eq_right C.n4, ite_eq_left rfl]; rfl
  have hk1 : ∀ x : Kd, ∀ e ∈ (Sy.occ blk).E, KK ((D.kinds m).set (blk p) x) id ((Sy.occ blk).blk e) =
      Conf.kind1 Sy blk p (toKind x) ((Sy.occ blk).blk e) := by
    intro x e he
    have h7 := hkind e he
    generalize (Sy.occ blk).blk e = b at h7 ⊢
    have h5 : blk p < (D.kinds m).length := by rw [length_kinds]; exact hm p C.hp
    unfold Conf.kind1
    by_cases h6 : b = blk p
    · rw [ite_eq_left h6, h6]
      show toKind (((D.kinds m).set (blk p) x).getD (blk p) (some none)) = _
      rw [getD_set_self h5]
    · rw [ite_eq_right h6, ← h7]
      show toKind (((D.kinds m).set (blk p) x).getD b (some none)) = _
      rw [getD_set_ne (Ne.symm h6)]
      rfl
  have htest : good A D ((D.kinds m).set (blk p) none) U (base NN (v s) (v s') (v t1) (v t2)) = true :=
    (N.good_iff hUT hUr).2 ((Occ.goodOn_congr_kind (hk1 none)).2 (((C.base (Or.inl rfl)).congr hbase)))
  obtain ⟨e, he⟩ : ∃ e, e = fill A D ((D.kinds m).set (blk p) (some (some (1, 0)))) [] U
    (base NN (v s) (v s') (v t1) (v t2)) T := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = fill A D ((D.kinds m).set (blk p) none) [] U
    (base NN (v s) (v s') (v t1) (v t2)) T := ⟨_, rfl⟩
  have hgl : g.length = NN := by rw [hg]; simp
  have hmem : ∀ c ∈ (e, e) :: (g, g) :: (T.filter fun r => decide (r ∉ U ∧ (v s, r) ∈ A ∧
      clr g r = (1, 0))).flatMap (fun r => D.bks.map fun b1 =>
        (g, reb A D (D.kinds m).length U T NN g (blk p) r b1)), c ∈ flips A D (D.kinds m) U T NN := by
    intro c hc
    unfold flips
    simp only [List.mem_flatMap]
    refine ⟨v s, (hUr.2 _).2 ⟨s, C.ms, rfl⟩, v s', (hUr.2 _).2 ⟨s', C.ms', rfl⟩, v t1,
      (hUr.2 _).2 ⟨t1, C.mt1, rfl⟩, v t2, (hUr.2 _).2 ⟨t2, C.mt2, rfl⟩, blk p,
      N.mem_bks.2 ⟨p, C.hp, rfl⟩, ?_⟩
    unfold tryP
    rw [ite_eq_left htest]
    show c ∈ (_, _) :: (_, _) :: _
    rw [← he, ← hg]
    exact hc
  obtain ⟨e1, e2⟩ := hfill _ (Conf.kind1 Sy blk p (.uni cA)) _ (length_base _ _ _ _ _)
    (hk1 (some (some (1, 0)))) ((C.base (Or.inr ⟨_, rfl⟩)).congr hbase) (C.refill_U _)
  obtain ⟨g1, g2⟩ := hfill _ (Conf.kind1 Sy blk p .skip) _ (length_base _ _ _ _ _)
    (hk1 none) ((C.base (Or.inl rfl)).congr hbase) (C.refill_U _)
  rw [← he] at e1 e2
  rw [← hg] at g1 g2
  have e3 : ∀ t ∈ Us, clr e (v t) = Conf.phi0 s t2 t := fun t ht => (e2 t ht).trans (hbase t ht)
  have g3 : ∀ t ∈ Us, clr g (v t) = Conf.phi0 s t2 t := fun t ht => (g2 t ht).trans (hbase t ht)
  by_cases hd : (Sy.occ blk).dbl (blk p) = ∅
  swap
  · exact ⟨(e, e), hmem _ (by simp), Or.inl ⟨goodOn_skip e1, fun Rt hRt _ b hb _ =>
      C.good_dbl (ne_empty_iff_nonempty.1 hd) e1 e3 hRt b hb⟩⟩
  by_cases hE : Even ((Conf.R Sy (sp s) s' t1).filter fun r => clr g (v r) = cA).card
  · refine ⟨(g, g), hmem _ (by simp), Or.inl ⟨goodOn_skip g1, fun Rt hRt hSR b hb _ => ?_⟩⟩
    by_cases hbp : b = blk p
    · subst hbp
      exact C.good_P1 hd g3 hE (hSR s)
    · exact C.good_base g1 hRt b hb hbp
  -- the flip
  obtain ⟨r, a1, a2, a3, a4, a5, b1, a6, a7, a8, a9⟩ := C.flip hd g1 g3 hE
  have hvr : v r < g.length := by rw [hgl]; exact hv r a1
  have hkF : ∀ e ∈ (Sy.occ blk).E,
      KK ((List.range m).map fun b => if b = blk p ∨ b = b1 ∨ (D.supp b).length = 0 then none
        else some none) id ((Sy.occ blk).blk e) = kF Sy blk (blk p) b1 ((Sy.occ blk).blk e) := by
    have key : ∀ (a b : Prop) {_ : Decidable a} {_ : Decidable b}, (a ↔ b) →
        toKind (if a then none else some none) = if b then Kind.skip else Kind.sum := by
      intro a b _ _ hab
      by_cases h : b
      · rw [ite_eq_left h, ite_eq_left (hab.2 h)]; rfl
      · rw [ite_eq_right h, ite_eq_right (mt hab.1 h)]; rfl
    intro x hx
    show toKind (((List.range m).map _).getD (blk x) _) = _
    rw [getD_map_range _ (hm x hx)]
    exact key _ _ (or_congr Iff.rfl (or_congr Iff.rfl (supp_zero N (blk x))))
  have hset : ∀ t ∈ Sy.T, clr (g.set (v r) (0, 1)) (v t) =
      Function.update (fun t => clr g (v t)) r cB t := by
    intro t ht
    by_cases h5 : t = r
    · subst h5
      rw [Function.update_self, clr_set_self hvr]; rfl
    · rw [Function.update_of_ne h5, clr_set_ne fun h => h5 (N.v_inj r a1 t ht h).symm]
  have hKT : insert r (Around Sy Us r) ⊆ Sy.T := insert_subset a1 (filter_subset _ _)
  have hF : ∀ t ∈ Sy.T, ((List.range NN).map fun t => guard D b1 g t).getD (v t) [] = guard D b1 g (v t) :=
    fun t ht => getD_map_range _ (hv t ht) _
  obtain ⟨c1, c2, c3, _⟩ := N.fill_ok (k := (List.range m).map fun b =>
      if b = blk p ∨ b = b1 ∨ (D.supp b).length = 0 then none else some none) hs hi
    (F := (List.range NN).map fun t => guard D b1 g t) (phi0 := g.set (v r) (0, 1)) hKT subset_rfl
    (hA Us hUT hUr r a1) hT (fun t ht => by rw [List.length_set, hgl]; exact hv t ht)
    ((Occ.goodOn_congr_kind hkF).2 (a7.congr fun t ht => hset t (hKT ht))) fun Y y1 y2 y3 => by
      obtain ⟨t, d1, d2, d3⟩ := a8 Y y1 y2 y3
      refine ⟨t, d1, d2, ?_⟩
      have d4 : (guard D b1 g (v t)).length = _ := (guard_ok N h2 b1 g (y2 d1)).2
      rw [Occ.rel_congr_kind _ hkF, hF t (y2 d1), d4]
      exact d3
  obtain ⟨f, hf⟩ : ∃ f, f = reb A D (D.kinds m).length U T NN g (blk p) (v r) b1 := ⟨_, rfl⟩
  have hf' : fill A D ((List.range m).map fun b =>
      if b = blk p ∨ b = b1 ∨ (D.supp b).length = 0 then none else some none)
      ((List.range NN).map fun t => guard D b1 g t) (around A U T (v r) NN ++ [v r])
      (g.set (v r) (0, 1)) T = f := by
    rw [hf, length_kinds]; rfl
  rw [hf'] at c1 c2 c3
  have c4 : ∀ t ∈ insert r (Around Sy Us r), clr f (v t) = Function.update (fun t => clr g (v t)) r cB t :=
    fun t ht => (c2 t ht).trans (hset t (hKT ht))
  have c5 := a9 (fun t => clr f (v t)) ((Occ.goodOn_congr_kind hkF).1 c1) c4 fun t ht htK h =>
    c3 t ht htK (by rw [hF t ht]; exact ((guard_ok N h2 b1 g ht).1 _).2 h)
  have f3 : ∀ t ∈ Us, clr f (v t) = Conf.phi0 s t2 t := fun t ht => by
    rw [c4 t (mem_insert_of_mem (a5 ht)), Function.update_of_ne (ne_of_mem_of_not_mem ht a2)]
    exact g3 t ht
  refine ⟨(g, f), hmem _ ?_, Or.inr (Or.inr ⟨p, C.hp, p', C.hp', (C.only hd).1, (C.only hd).2, ?_, ?_,
    ⟨goodOn_skip g1, fun Rt hRt _ b hb hbp => C.good_base g1 hRt b hb hbp⟩, b1,
    ⟨goodOn_skip c1, fun Rt hRt hSR b hb hbb => c5 Rt hRt (hSR s) b hb hbb⟩⟩)⟩
  · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨v r, ?_, ?_⟩))
    · refine List.mem_filter.2 ⟨(hT.2 _).2 ⟨r, a1, rfl⟩, decide_eq_true ⟨fun h => ?_, ?_, a4⟩⟩
      · obtain ⟨u, hu, h5⟩ := (hUr.2 _).1 h
        exact a2 (N.v_inj u (hUT hu) r a1 h5 ▸ hu)
      · exact (N.adj s (hUT C.ms) r a1).2 a3
    · rw [hf]
      exact List.mem_map.2 ⟨b1, N.mem_bks.2 a6, rfl⟩
  · show clr g (v (Sy.tr p')) = clr g (v (Sy.tr p))
    rw [C.hpt, C.hpt', g3 _ C.ms', g3 _ C.mt1, C.phi_s', C.phi_t1]
  · show clr f (v (Sy.tr p')) = clr f (v (Sy.tr p))
    rw [C.hpt, C.hpt', f3 _ C.ms', f3 _ C.mt1, C.phi_s', C.phi_t1]

end Lists

end Algorithm.Colr.Tree

namespace Algorithm.Colr
open RightAngle RightAngle.QuadComplex _root_.Algorithm.Colr.Tree

/-- **A piece without cycle:** some candidate of `treeC` is an answer. -/
theorem tree_ok {Q : Type} [Fintype Q] {S : QuadComplex Q} {nm : Q → ℕ} {M : Net S.nd} {K : Finset Q}
    {P : Pc} (H : PcRep S nm M K P) (hM : NetOk M) (hcR : M.Conn (M.del K).X) (hT : S.Tr K) :
    ∃ c ∈ treeC P, E1 M K (rd nm c.1) ∨ E1 M K (rd nm c.2) ∨ E2 M K (rd nm c.1) (rd nm c.2) := by
  have hT' := hT
  obtain ⟨q0, rfl, _⟩ := hT'
  have hbl : ∀ s t : Sd Q, bl nm P s = bl nm P t ↔
      Paint.blk M (S.region q0) s = Paint.blk M (S.region q0) t :=
    fun s t => H.bk_eq_iff ⟨q0, rfl⟩ s t 0 0
  have hnc := H.noCross hM hcR hT
  obtain ⟨L, R⟩ := exists_tree hT
  have hs : ∀ s : Body.Trk Q, ∃ sp : Spine (sy nm P R) (bl nm P) s, ∀ (phi : Body.Trk Q → Col)
      (w : Sd Q → Col) (f : Sd Q → Col × Col), Painted (S.region q0) (S.rb q0) phi w f →
        sp.SignRule phi (Op f) :=
    fun s => R.signs (bl nm P) hnc (evs S (S.region q0) (bl nm P)) evs_exit s
  choose sp hsp using hs
  have hev : ∀ b, Even (((sy nm P R).occ (bl nm P)).bs b) := by
    intro b
    by_cases h : ∃ e ∈ evs S (S.region q0) (bl nm P), bl nm P e = b
    · obtain ⟨e, he, rfl⟩ := h
      have h1 : ((sy nm P R).occ (bl nm P)).bs (bl nm P e) =
          (cls S (S.region q0) (bl nm P) (bl nm P e)).card := by
        rw [← evs_filter he]
        unfold Occ.bs
        congr!
      rw [h1, Nat.even_iff]
      exact (mem_evs.1 he).2
    · have h1 : ((sy nm P R).occ (bl nm P)).bs b = 0 :=
        card_eq_zero.2 (eq_empty_of_forall_notMem fun e he => by
          simp only [mem_filter] at he
          exact h ⟨e, he⟩)
      rw [h1]
      exact Even.zero
  -- from the colors of the tracks to the coloring of the corners
  have key : ∀ (φ : List Col) (B : ℕ → Prop), OkB sp (fun t => clr φ (vt S q0 nm P t)) B →
      ∃ w, Painted (S.region q0) (S.rb q0) (fun t => clr φ (vt S q0 nm P t)) w (rd nm (P.paintT φ)) ∧
        ∀ e ∈ evs S (S.region q0) (bl nm P), B (bl nm P e) →
          GoodS (spS (rd nm (P.paintT φ))) (cls S (S.region q0) (bl nm P) (bl nm P e)) := by
    intro φ B h
    obtain ⟨w, hw⟩ := paint_ok H R hT h.1
    refine ⟨w, hw, fun e he hB => ?_⟩
    have h1 := R.goodS hw (h.2 (Op _) (R.track hw) (fun s => hsp s _ _ _ hw) _ ⟨e, he, rfl⟩ hB)
    rw [← evs_filter he]
    convert h1
  have hbk : ∀ e ∈ (sy nm P R).E, bl nm P e < 4 * P.q + 1 := fun e _ => Nat.lt_succ_of_le (H.bk_le e 0)
  rcases tree_lists (nmT H R) hbk (fun t _ => vt_lt H t) hev (rl_trs H R) (U := P.U) rfl
    (fun Us h1 h2 r hr => rl_keep H R h1 h2 hr) sp with h | ⟨c, hc, h⟩
  · obtain ⟨w, hw, hg⟩ := key _ _ h
    exact ⟨_, List.mem_cons_self, Or.inl (e1_of_all hM hbl hw.paints.1 hw.paints.2
      fun e he => hg e he trivial)⟩
  refine ⟨(P.paintT c.1, P.paintT c.2), List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, hc, rfl⟩), ?_⟩
  rcases h with h | h | ⟨p, hp, p', hp', h1, h2, h3, h4, h5, b1, h6⟩
  · obtain ⟨w, hw, hg⟩ := key _ _ h
    exact Or.inl (e1_of_all hM hbl hw.paints.1 hw.paints.2 fun e he => hg e he trivial)
  · obtain ⟨w, hw, hg⟩ := key _ _ h
    exact Or.inr (Or.inl (e1_of_all hM hbl hw.paints.1 hw.paints.2 fun e he => hg e he trivial))
  obtain ⟨w, hw, hg⟩ := key _ _ h5
  obtain ⟨w', hw', hg'⟩ := key _ _ h6
  have hp0 : p ∈ evs S (S.region q0) (bl nm P) := hp
  have hp0' : p' ∈ evs S (S.region q0) (bl nm P) := hp'
  have htr : ∀ x ∈ evs S (S.region q0) (bl nm P), (sy nm P R).tr x = (S.rb q0).tr x :=
    fun x hx => R.sys_tr hx
  rw [htr p hp0, htr p' hp0'] at h3 h4
  refine e_of_flip hM hbl hw.paints.1 hw.paints.2 hw'.paints.1 hw'.paints.2 (p := p) (p' := p') hp0 h1
    ?_ ?_ ?_ hg hg'
  · rw [← evs_filter hp0]
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h7, h8⟩; exact (h2 x h7).1 h8
    · intro h7
      have h8 : x ∈ evs S (S.region q0) (bl nm P) := by rcases h7 with rfl | rfl <;> assumption
      exact ⟨h8, (h2 x h8).2 h7⟩
  · rw [hw.axis (evs_exit p' hp0').1, hw.axis (evs_exit p hp0).1]; exact h3
  · rw [hw'.axis (evs_exit p' hp0').1, hw'.axis (evs_exit p hp0).1]; exact h4

end Algorithm.Colr
