module

public import RightAngle.Region
public import RightAngle.Plane

/-! # Theorem 3 from Propositions 7 and 8

`prop7`: a tree region (or a single straight quad) has a colouring without breaks and without bad
blocks. `Prop8 S`: the statement for the regions with a cycle. `theorem3_of_prop8`. -/

@[expose] public section

namespace RightAngle

set_option synthInstance.maxHeartbeats 400000 in
theorem quad_opp : ∀ a b c d : Col, [a, b, c, d].Nodup → sp c d = neg (sp a b) := by
  decide +kernel
theorem ip_neg_neg : ∀ x y : SP, ip (neg x) (neg y) = ip x y := by decide +kernel
theorem flip_neg : ∀ (b : Col) (x : SP), flip b (neg x) = neg (flip b x) := by decide +kernel
theorem rot_neg : ∀ x : SP, rot (neg x) = neg (rot x) := by decide +kernel
theorem ro_inj : ∀ x y : Col, ro x = ro y → x = y := by decide +kernel
theorem ro_surj : ∀ x : Col, ∃ y, ro y = x := by decide +kernel

/-- Lemma 3 for one straight quad: the inequality used for the count -/
theorem ip_tri : ∀ a x y : SP, a.1 ≠ 0 → x.1 ≠ 0 → y.1 ≠ 0 →
    1 + ip (neg x) (neg y) ≤ (1 + ip a x) + (1 + ip (neg a) y) := by decide +kernel
theorem ip_self_neg : ∀ x : SP, 1 + ip x (neg x) = 0 := by decide +kernel

/-- the number of breaks of one quad -/
def bq (h : Fin 4 → Col × Col) : ℕ := ∑ j, if (h j).2 ≠ (h (j + 1)).1 then 1 else 0

set_option synthInstance.maxHeartbeats 400000 in
/-- Lemma 3, one straight quad: walls for given colours `x1 x2`, `x3 x4` at the links -/
theorem walls : ∀ x1 x2 x3 x4 : Col, x1 ≠ x2 → x3 ≠ x4 → ∃ a b c d : Col, a ≠ b ∧ c ≠ d ∧
    (∀ x, x ∈ [x1, x2, x3, x4, a, b, c, d]) ∧
    ((if x2 ≠ a then 1 else 0) + (if b ≠ x3 then 1 else 0) + (if x4 ≠ c then 1 else 0) +
      (if d ≠ x1 then 1 else 0) : ℤ) = 1 + ip (sp x1 x2) (sp x3 x4) := by decide +kernel

theorem strip (i : Fin 4) (A C : Col × Col) (hA : A.1 ≠ A.2) (hC : C.1 ≠ C.2) :
    ∃ h : Fin 4 → Col × Col, h i = A ∧ h (i + 2) = C ∧ (∀ j, (h j).1 ≠ (h j).2) ∧
      (∀ x, ∃ j, (h j).1 = x ∨ (h j).2 = x) ∧
      (bq h : ℤ) = 1 + ip (sp A.1 A.2) (sp C.1 C.2) := by
  obtain ⟨a, b, c, d, hab, hcd, hx, hs⟩ := walls A.1 A.2 C.1 C.2 hA hC
  have key : ∃ h0 : Fin 4 → Col × Col, h0 0 = A ∧ h0 1 = (a, b) ∧ h0 2 = C ∧ h0 3 = (c, d) :=
    ⟨![A, (a, b), C, (c, d)], rfl, rfl, rfl, rfl⟩
  obtain ⟨h0, e0, e1, e2, e3⟩ := key
  have hall : ∀ x, ∃ j, (h0 j).1 = x ∨ (h0 j).2 = x := by
    intro x
    have hx' := hx x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with h | h | h | h | h | h | h | h
    · exact ⟨0, Or.inl (by rw [e0, h])⟩
    · exact ⟨0, Or.inr (by rw [e0, h])⟩
    · exact ⟨2, Or.inl (by rw [e2, h])⟩
    · exact ⟨2, Or.inr (by rw [e2, h])⟩
    · exact ⟨1, Or.inl (by rw [e1, h])⟩
    · exact ⟨1, Or.inr (by rw [e1, h])⟩
    · exact ⟨3, Or.inl (by rw [e3, h])⟩
    · exact ⟨3, Or.inr (by rw [e3, h])⟩
  have hne : ∀ j, (h0 j).1 ≠ (h0 j).2 := by
    refine fin4_all ?_ ?_ ?_ ?_
    · rw [e0]; exact hA
    · rw [e1]; exact hab
    · rw [e2]; exact hC
    · rw [e3]; exact hcd
  have h01 : (0 : Fin 4) + 1 = 1 := rfl
  have h12 : (1 : Fin 4) + 1 = 2 := rfl
  have h23 : (2 : Fin 4) + 1 = 3 := rfl
  have h30 : (3 : Fin 4) + 1 = 0 := rfl
  have hb : (bq h0 : ℤ) = 1 + ip (sp A.1 A.2) (sp C.1 C.2) := by
    rw [← hs]
    unfold bq
    rw [Fin.sum_univ_four, h01, h12, h23, h30, e0, e1, e2, e3]
    push_cast
    rfl
  refine ⟨fun j => h0 (j - i), by simp [e0], by simp [e2], fun j => hne _, fun x => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hall x
    exact ⟨j + i, by simpa using hj⟩
  · rw [← hb]
    unfold bq
    congr 1
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_
    have h : j + 1 - i = j - i + 1 := by abel
    simp only [Equiv.subRight_apply, h]

end RightAngle

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

section Gen
variable {N E β : Type*} {nd : E → N} {ex : Finset E} {g : E → SP} {K : N} {blk : E → β}

theorem mem_blockOf {b : β} {p : E} :
    p ∈ blockOf nd ex K blk b ↔ p ∈ ex ∧ nd p = K ∧ blk p = b := by simp [blockOf]

theorem bad_zero (h : ∀ p ∈ ex, nd p = K → GoodS g (blockOf nd ex K blk (blk p))) :
    bad nd ex g K blk = 0 := by
  unfold bad
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx
  rw [mem_image] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [mem_filter] at hp
  exact not_not.2 (h p hp.1 hp.2)

theorem QuadTree.mem_block {T : QuadTree E} {b : β} {p : E} :
    p ∈ T.block blk b ↔ p ∈ T.exits ∧ blk p = b := by
  simp [QuadTree.block]

end Gen

namespace QuadComplex
variable {Q : Type*} [Fintype Q] {S : QuadComplex Q}

theorem mem_ex {p : Sd Q} : p ∈ S.ex ↔ S.lk p ≠ p := by simp [ex]

theorem nd_iff {q : Q} {s : Sd Q} : S.nd s = S.region q ↔ s.1 ∈ S.region q :=
  ⟨fun h => by rw [← h]; exact region_self _, fun h => region_eq h⟩

theorem brk_eq (K : Finset Q) (f : Sd Q → Col × Col) :
    brk K f = ∑ q ∈ K, bq fun j => f (q, j) := by
  unfold brk bq
  rw [Finset.card_filter, Fintype.sum_prod_type, ← Finset.sum_subset (subset_univ K)]
  · refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun j _ => ?_
    simp only [hq, true_and]; rfl
  · intro q _ hq
    simp [hq]

theorem breaks_eq (f : Sd Q → Col × Col) : breaks f = ∑ q, bq fun j => f (q, j) := by
  rw [← brk_eq]
  unfold breaks brk
  simp

/-! ## The painting of the pieces -/

theorem Paints.map {K : Finset Q} {f : Sd Q → Col × Col} (h : S.Paints K f) (m : Col → Col)
    (hi : ∀ x y, m x = m y → x = y) (hs : ∀ x, ∃ y, m y = x) :
    S.Paints K (fun s => (m (f s).1, m (f s).2)) ∧ brk K (fun s => (m (f s).1, m (f s).2)) = brk K f := by
  refine ⟨⟨fun s hs' h' => h.ne s hs' (hi _ _ h'), fun s t hst hs' => ?_, fun q hq x => ?_,
    fun q hq hq' i => ?_⟩, ?_⟩
  · simp only [h.hard s t hst hs']
  · obtain ⟨y, rfl⟩ := hs x
    obtain ⟨i, hi'⟩ := h.all q hq y
    exact ⟨i, hi'.imp (fun h => by simp only [h]) fun h => by simp only [h]⟩
  · simp only [h.str q hq hq' i]
  · unfold brk
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun _ => not_congr ⟨fun h' => hi _ _ h', fun h' => by rw [h']⟩

theorem PP.fl {K : Finset Q} {c : ℕ} {g : Sd Q → SP} (b : Col) (h : S.PP K c g) :
    S.PP K c fun p => flip b (g p) := by
  obtain ⟨f, h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := h1.map (fun x => x + b) (fun x y h => add_right_cancel h)
    (fun x => ⟨x - b, sub_add_cancel x b⟩)
  refine ⟨_, h4, h5.trans h2, fun s hs => ?_⟩
  simp only [h3 s hs]
  unfold spS
  split_ifs
  · exact (sp_flip _ _ _).symm
  · rw [flip_neg, sp_flip]

theorem PP.ro {K : Finset Q} {c : ℕ} {g : Sd Q → SP} (h : S.PP K c g) :
    S.PP K c fun p => rot (g p) := by
  obtain ⟨f, h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := h1.map RightAngle.ro ro_inj ro_surj
  refine ⟨_, h4, h5.trans h2, fun s hs => ?_⟩
  simp only [h3 s hs]
  unfold spS
  split_ifs
  · exact (sp_rot _ _).symm
  · rw [rot_neg, sp_rot]

variable (S)

/-- kind (T) or a single straight quad -/
def Tr (K : Finset Q) : Prop :=
  ∃ q, K = S.region q ∧ (S.Straight q ∨ (¬ S.Straight q ∧ S.KindT (S.region q)))

theorem Tr.shows {K : Finset Q} (h : S.Tr K) : ∃ T, S.Shows K T := by
  obtain ⟨q, rfl, h⟩ := h
  exact region_shows h

/-- the exits of a tree, in their order round it -/
def ords (K : Finset Q) : List (Sd Q) := if h : S.Tr K then (Tr.shows S h).choose.exits else []

theorem ords_eq {K : Finset Q} (h : S.Tr K) : ∃ T, S.Shows K T ∧ S.ords K = T.exits :=
  ⟨_, (Tr.shows S h).choose_spec, by unfold ords; rw [dite_eq_left h]⟩

/-- kind (R) -/
def Rg (K : Finset Q) : Prop := ∃ q, K = S.region q ∧ ¬ S.Straight q ∧ S.KindR K

def paint : Paint S.nd where
  P K c g := (∃ q, K = S.region q) → S.PP K c g
  loc := by
    rintro K c g g' h hg hK
    obtain ⟨f, h1, h2, h3⟩ := h hK
    obtain ⟨q, rfl⟩ := hK
    exact ⟨f, h1, h2, fun s hs => (hg s (nd_iff.2 hs)).trans (h3 s hs)⟩
  fl K c g b h hK := (h hK).fl b
  ro K c g h hK := (h hK).ro
  ne := by
    rintro K c g h p rfl
    obtain ⟨f, h1, _, h3⟩ := h ⟨p.1, rfl⟩
    have h4 : p.1 ∈ S.nd p := region_self _
    rw [h3 p h4, spS_axis]
    exact sp_axis_ne _ _ (h1.ne p h4)
  h K := if S.Rg K then 1 else 0
  ex := S.ex
  tree := S.Tr
  ord := S.ords
  hord := by
    intro K p hp
    by_cases h : S.Tr K
    · obtain ⟨T, h1, h2⟩ := S.ords_eq h
      obtain ⟨q, rfl, _⟩ := h
      rw [h2] at hp
      exact nd_iff.2 ((h1.mem p).1 hp).2
    · unfold ords at hp; rw [dite_eq_right h] at hp; cases hp
  hnod := by
    intro K
    by_cases h : S.Tr K
    · obtain ⟨T, h1, h2⟩ := S.ords_eq h
      rw [h2]; exact h1.nodup
    · unfold ords; rw [dite_eq_right h]; exact List.nodup_nil

/-- **Proposition 8** (Proposition R of the text), statement: a region with one cycle has, for
every partition of its exits into blocks, a colouring with breaks + bad blocks at most 1. -/
def Prop8 : Prop := ∀ q, ¬ S.Straight q → S.KindR (S.region q) → ∀ blk : Sd Q → Finset (Sd Q),
  ∃ c g, S.PP (S.region q) c g ∧ c + bad S.nd S.ex g (S.region q) blk ≤ 1

end QuadComplex

/-! ## Proposition 7 -/

namespace QuadComplex
variable {Q : Type} [Fintype Q] {S : QuadComplex Q}

theorem fin4_nx : ∀ i : Fin 4, i ≠ i + 1 := by decide
theorem z2_cases : ∀ a b : ZMod 2, (a + b = 1 → (a = 0 ↔ ¬ b = 0)) ∧ (a + b = 0 → (a = 0 ↔ b = 0)) := by
  decide

/-- (5.1) for two sides and a number `n` of quads passed straight: equal pairs for even `n`, complementary
ones for odd `n` mean opposite signed pairs. -/
theorem spS_of_pairs {f : Sd Q → Col × Col} {p q : Sd Q} {n : ℕ} (h1 : par p + par q = n + 1)
    (hne : (f p).1 ≠ (f p).2)
    (hrt : if Even n then ({(f q).1, (f q).2} : Finset Col) = {(f p).1, (f p).2}
      else ({(f q).1, (f q).2} : Finset Col) = {(f p).1, (f p).2}ᶜ) :
    spS f q = neg (spS f p) := by
  unfold spS
  rw [even_par, even_par]
  by_cases hn : Even n
  · rw [ite_eq_left hn] at hrt
    have h2 : sp (f q).1 (f q).2 = sp (f p).1 (f p).2 := pair_eq_sp _ _ _ _ hrt
    have h3 : ((n : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact even_iff_two_dvd.1 hn
    rw [h3, zero_add] at h1
    have h5 := (z2_cases _ _).1 h1
    rw [h2]
    by_cases h6 : par p = 0
    · rw [ite_eq_left h6, ite_eq_right (h5.1 h6)]
    · have h7 : par q = 0 := by by_contra h7; exact h6 (h5.2 h7)
      rw [ite_eq_right h6, ite_eq_left h7, neg_neg']
  · rw [ite_eq_right hn] at hrt
    have h2 : sp (f q).1 (f q).2 = neg (sp (f p).1 (f p).2) :=
      pair_compl_sp _ _ _ _ hne hrt
    have h3 : ((n : ℕ) : ZMod 2) = 1 := by
      rw [ZMod.natCast_eq_one_iff_odd]; exact Nat.not_even_iff_odd.1 hn
    rw [h3, show (1 : ZMod 2) + 1 = 0 by decide] at h1
    have h5 := (z2_cases _ _).2 h1
    rw [h2]
    by_cases h6 : par p = 0
    · rw [ite_eq_left h6, ite_eq_left (h5.1 h6)]
    · rw [ite_eq_right h6, ite_eq_right fun h7 => h6 (h5.2 h7)]

/-- (5.1): `Rt(p, q) = +1` in a tree of quads means opposite signed pairs. -/
theorem spS_of_rtPlus {T : QuadTree (Sd Q)} {g : Sd Q → Finset Col} {f : Sd Q → Col × Col}
    {p q : Sd Q} (hpar : ∀ n, T.Between p q n → par p + par q = n + 1)
    (hp : g p = {(f p).1, (f p).2}) (hq : g q = {(f q).1, (f q).2}) (hne : (f p).1 ≠ (f p).2)
    (h : T.RtPlus g p q) : spS f q = neg (spS f p) := by
  obtain ⟨n, hbet, hrt⟩ := h
  rw [hp, hq] at hrt
  exact spS_of_pairs (hpar n hbet) hne hrt

/-- **Proposition 7** (Proposition T of the text). -/
theorem prop7 {K : Finset Q} (hK : S.Tr K) (blk : Sd Q → Finset (Sd Q))
    (hnc : ∀ a c b d, [a, c, b, d].Sublist (S.ords K) → blk a = blk b → blk c = blk d →
      blk a = blk c) :
    ∃ g, S.PP K 0 g ∧ bad S.nd S.ex g K blk = 0 := by
  obtain ⟨T, hT, hord⟩ := S.ords_eq hK
  obtain ⟨q, rfl, hq⟩ := hK
  set K := S.region q with hKdef
  have h4 : T.fourWays ≤ 1 := by
    rw [hT.four]
    rcases hq with hq | hq
    · rw [hKdef, region_straight hq]
      exact (card_filter_le _ _).trans (by simp)
    · exact hq.2.2
  have hnd := hT.nodup
  have hT' := hT
  obtain ⟨q0, K0, K1, K2, K3, A0, A1, A2, A3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTe⟩ := hT'
  rw [hord] at hnc
  obtain ⟨g, hg, hgood⟩ : ∃ g, T.Rainbow g ∧ ∀ x, (T.block blk x).Nonempty →
      Even (T.block blk x).card → T.Good g (T.block blk x) := by
    subst hTe
    exact QuadTree.prop7 A1 A2 A3 A0 blk hnd h4 hnc
  obtain ⟨X, hX, hfit, hpair⟩ := hT.paint hg
  let f : Sd Q → Col × Col := fun s => (X s.1 s.2, X s.1 (s.2 + 1))
  have hne : ∀ s : Sd Q, s.1 ∈ K → X s.1 s.2 ≠ X s.1 (s.2 + 1) := fun s hs h =>
    fin4_nx _ (hX _ hs h)
  have hP : S.Paints K f := by
    refine ⟨hne, fun s t hst hs => ?_, fun x hx c => ?_, fun _ _ _ _ => rfl⟩
    · have h1 : t.1 ∈ K := by
        have := region_hard hst.1 hst.2
        rw [← nd_iff (S := S)] at hs ⊢
        rw [← hs]; exact this
      have h2 := hfit s t hst hs h1
      exact Prod.ext h2.1 h2.2
    · have h1 : Function.Surjective (X x) := by
        have := (Fintype.bijective_iff_injective_and_card (X x)).2 ⟨hX x hx, by decide⟩
        exact this.2
      obtain ⟨i, hi⟩ := h1 c
      exact ⟨i, Or.inl hi⟩
  have hb : brk K f = 0 := by
    unfold brk
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro s _ ⟨_, h⟩
    exact h rfl
  refine ⟨spS f, ⟨f, hP, hb, fun _ _ => rfl⟩, ?_⟩
  refine bad_zero fun p0 hp0 hp0' => ?_
  obtain ⟨x, hx⟩ : ∃ x, blk p0 = x := ⟨_, rfl⟩
  rw [hx]
  have hB : blockOf S.nd S.ex K blk x = T.block blk x := by
    ext p
    rw [mem_blockOf, QuadTree.mem_block, mem_ex, hT.mem, hKdef, nd_iff]; tauto
  have hne' : (T.block blk x).Nonempty := ⟨p0, hB ▸ mem_blockOf.2 ⟨hp0, hp0', hx⟩⟩
  rw [hB]
  rcases Nat.even_or_odd (T.block blk x).card with he | ho
  swap
  · exact goodS_of_odd _ ho
  have hin : ∀ p ∈ T.block blk x, p ∈ T.exits ∧ p.1 ∈ K := by
    intro p hp
    rw [QuadTree.mem_block] at hp
    exact ⟨hp.1, ((hT.mem p).1 hp.1).2⟩
  have hax : ∀ p ∈ T.block blk x, ∀ q ∈ T.block blk x,
      (SameAxis (g p) (g q) ↔ (spS f q).1 = (spS f p).1) := by
    intro p hp q hq
    rw [hpair p (hin p hp).1, hpair q (hin q hq).1,
      sameAxis_iff (hne p (hin p hp).2) (hne q (hin q hq).2), spS_axis, spS_axis]
    exact eq_comm
  rcases hgood x hne' he with ⟨p, hp, hodd⟩ | ⟨p, hp, q', hq', hpq, hsa, honly, hrt⟩
  · left
    refine ⟨(spS f p).1, ?_⟩
    rw [← Finset.filter_congr fun q hq => hax p hp q hq]
    exact hodd
  · right
    refine ⟨p, hp, q', hq', hpq, ?_, fun r hr h => honly r hr ((hax p hp r hr).2 h)⟩
    exact spS_of_rtPlus (fun _ hbet => hT.between hbet) (hpair p (hin p hp).1)
      (hpair q' (hin q' hq').1) (hne p (hin p hp).2) hrt

/-- Propositions 7 and 8 give what the induction needs. -/
theorem prop78 (hC : S.InC) (h8 : S.Prop8) : S.paint.Prop78 := by
  intro K blk hnc
  by_cases hK : ∃ q, K = S.region q
  swap
  · refine ⟨0, fun _ => 0, fun h => absurd h hK, ?_⟩
    have h1 : bad S.nd S.ex (fun _ => 0) K blk = 0 :=
      bad_zero fun p _ hp => absurd ⟨p.1, hp.symm⟩ hK
    have h2 : bad S.nd S.paint.ex (fun _ => 0) K blk = 0 := h1
    rw [h2]
    show ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) ≤ if S.Rg K then 1 else 0
    split_ifs <;> simp
  by_cases hT : S.Tr K
  · obtain ⟨g, h1, h2⟩ := prop7 hT blk (hnc hT)
    refine ⟨0, g, fun _ => h1, ?_⟩
    have h3 : bad S.nd S.paint.ex g K blk = 0 := h2
    rw [h3]
    show ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) ≤ if S.Rg K then 1 else 0
    split_ifs <;> simp
  · obtain ⟨q, rfl⟩ := hK
    have hs : ¬ S.Straight q := fun h => hT ⟨q, rfl, Or.inl h⟩
    have hR : S.KindR (S.region q) := by
      rcases hC q hs with h | h
      · exact absurd ⟨q, rfl, Or.inr ⟨hs, h⟩⟩ hT
      · exact h
    obtain ⟨c, g, h1, h2⟩ := h8 q hs hR blk
    refine ⟨c, g, fun _ => h1, ?_⟩
    show (c : ℤ) + (bad S.nd S.ex g (S.region q) blk : ℤ) ≤ if S.Rg (S.region q) then 1 else 0
    rw [ite_eq_left ⟨q, rfl, hs, hR⟩]
    exact_mod_cast h2

end QuadComplex
end RightAngle
