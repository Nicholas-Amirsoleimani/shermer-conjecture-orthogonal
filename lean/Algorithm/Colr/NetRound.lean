module

public import RightAngle.Whole
public import RightAngle.RingLink

/-!
# One round of the net, without lists

The loop over the pieces takes a piece `K` out of the net `M`, asks for colorings of `K`, and goes on
with a smaller net `R`.  Coming back with a coloring `F` of `R`, it pastes one of the answers for `K`
and a turned copy of `F` (`paste`).  This file says what an answer is (`E1`: one coloring; `E2`: a pair
of colorings), which net is next (`Nxt`), and that for every coloring of `R` whose cost is at most the
bound of `R` some choice of the answer and of the turn gives such a coloring of `M` (`net_round`).  The
choice with the smallest value `val` is as good as any other (`net_round_min`).

* `Solves M F`: `F` is a coloring of all pieces of `M`, and its cost is at most the bound of `M`.
* `NetOk M`: what the induction knows about a net; `netOk_net`: the net of the complex.
* `e1_of_bad`, `e1_of_flip`, `e2_of_flip`: `E1` and `E2` from "the blocks of `K` are good, all but few".
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr
open RightAngle RightAngle.QuadComplex

/-! ## Signed pairs and turns -/

theorem rots_neg (i : Fin 3) (x : SP) : rots i (neg x) = neg (rots i x) := by
  unfold rots
  split_ifs
  · rfl
  · exact rot_neg _
  · rw [rot_neg, rot_neg]

theorem ip_self_neg' : ∀ x : SP, ip x (neg x) = -1 := by decide +kernel
theorem ip_neg_self : ∀ x : SP, ip (neg x) x = -1 := by decide +kernel
theorem eq_neg_of_ip : ∀ x y : SP, ip x y = -1 → y = neg x := by decide +kernel

/-- A turn of the four colors that takes the pair `y` to the opposite of `x`. -/
theorem exists_turn {x y : SP} (hx : x.1 ≠ 0) (hy : y.1 ≠ 0) :
    ∃ (i : Fin 3) (b : Col), RightAngle.flip b (rots i y) = neg x := by
  obtain ⟨b, h | h | h⟩ := exists_to_neg x y hx hy
  · exact ⟨0, b, h⟩
  · exact ⟨1, b, h⟩
  · exact ⟨2, b, h⟩

section Abstract
variable {N E : Type*} [Fintype N] [Fintype E] {nd : E → N}

/-- The sides of `K` that are linked to other pieces. -/
def TT (M : Net nd) (K : N) : Finset E := univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K

/-- The sides of `K` that are linked to sides of `K`. -/
def KKs (M : Net nd) (K : N) : Finset E := univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) = K

theorem mem_TT {M : Net nd} {K : N} {p : E} :
    p ∈ TT M K ↔ M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K := by simp [TT]

theorem mem_KKs {M : Net nd} {K : N} {p : E} :
    p ∈ KKs M K ↔ M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) = K := by simp [KKs]

/-- `p, q` have opposite pairs, and no other side of `T` has their axis. -/
structure Twn (g : E → SP) (T : Finset E) (p q : E) : Prop where
  hp : p ∈ T
  hq : q ∈ T
  ne : p ≠ q
  neg : g q = neg (g p)
  only : ∀ r ∈ T, (g r).1 = (g p).1 → r = p ∨ r = q

/-- For two sides `p, q` of `K` linked to the rest: `K` is taken out, their partners are linked. -/
def sewT (M : Net nd) (K : N) (p q : E) (hp : p ∈ TT M K) (hq : q ∈ TT M K) (h : p ≠ q) : Net nd :=
  M.sew K p q (mem_TT.1 hp) (mem_TT.1 hq) h

section Links
variable {M : Net nd} {K : N} {p q : E} (hp : p ∈ TT M K) (hq : q ∈ TT M K) (h : p ≠ q)

theorem sewT_lk_left : (sewT M K p q hp hq h).lk (M.lk p) = M.lk q := by
  simp [sewT, Net.sew_lk]

theorem sewT_lk_right : (sewT M K p q hp hq h).lk (M.lk q) = M.lk p := by
  have h1 : M.lk q ≠ M.lk p := fun h' => h (by rw [← M.inv p, ← h', M.inv])
  simp [sewT, Net.sew_lk, h1]

theorem sewT_lk_ne {r : E} (h1 : r ≠ M.lk p) (h2 : r ≠ M.lk q) :
    (sewT M K p q hp hq h).lk r = (M.del K).lk r := by
  simp [sewT, Net.sew_lk, h1, h2]

theorem del_lk_self {r : E} (h1 : nd r = K ∨ nd (M.lk r) = K) : (M.del K).lk r = r := by
  simp [Net.del, h1]

end Links

theorem mem_del {M : Net nd} {K K' : N} : K' ∈ (M.del K).X ↔ K' ≠ K ∧ K' ∈ M.X := mem_erase

/-- To ask whether the rest is connected, one may use the links of the net without `K`. -/
theorem conn_del_iff {M : Net nd} {K : N} :
    (M.del K).Conn (M.del K).X ↔ M.Conn (M.del K).X :=
  ⟨Net.del_conn, Net.conn_del (notMem_erase _ _)⟩

end Abstract

variable {Q : Type*} [Fintype Q] {S : QuadComplex Q}

/-! ## Answers for one piece -/

/-- One coloring of `K` that pays for the links from `K` to `K` and for the block of the links to the
other pieces. -/
def E1 (M : Net S.nd) (K : Finset Q) (f : Sd Q → Col × Col) : Prop := S.Paints K f ∧
  2 * (brk K f : ℤ) + ∑ p ∈ KKs M K, ip (spS f p) (spS f (M.lk p)) +
    (if (TT M K).Nonempty ∧ ¬ GoodS (spS f) (TT M K) then 2 else 0) ≤ 2 * S.paint.h K

/-- Two colorings of a piece `K` with two links to other pieces: at these the first one has equal
pairs, the second one opposite pairs. -/
def E2 (M : Net S.nd) (K : Finset Q) (f g : Sd Q → Col × Col) : Prop :=
  ∃ p p', p ≠ p' ∧ TT M K = {p, p'} ∧ S.Paints K f ∧ S.Paints K g ∧
    spS f p' = spS f p ∧ spS g p' = neg (spS g p) ∧
    2 * (brk K f : ℤ) + ∑ p ∈ KKs M K, ip (spS f p) (spS f (M.lk p)) ≤ 2 * S.paint.h K ∧
    2 * (brk K g : ℤ) + ∑ p ∈ KKs M K, ip (spS g p) (spS g (M.lk p)) ≤ 2 * S.paint.h K + 2

/-- `Nxt M K A R`: the colorings `A` are an answer for the piece `K` of the net `M`, and `R` is the net
that is colored next.  For one coloring with a twin pair `p, q` at the links to the rest, the partners of
`p` and `q` are linked to each other (whichever twin pair is taken); otherwise `K` is only taken out. -/
inductive Nxt (M : Net S.nd) (K : Finset Q) : Set (Sd Q → Col × Col) → Net S.nd → Prop
  | two (f g : Sd Q → Col × Col) (h : E2 M K f g) : Nxt M K {f, g} (M.del K)
  | none (f : Sd Q → Col × Col) (h : E1 M K f) (hn : ∀ p q, ¬ Twn (spS f) (TT M K) p q) :
      Nxt M K {f} (M.del K)
  | twin (f : Sd Q → Col × Col) (h : E1 M K f) (p q : Sd Q) (ht : Twn (spS f) (TT M K) p q) :
      Nxt M K {f} (sewT M K p q ht.hp ht.hq ht.ne)

/-! ## Colorings of a net -/

/-- What the induction knows about a net. -/
structure NetOk (M : Net S.nd) : Prop where
  sub : M.X ⊆ S.net.X
  conn : M.Conn M.X
  ex : ∀ p, M.lk p ≠ p → p ∈ S.ex
  nc : M.NoCross S.Tr S.ords

/-- `F` colors all pieces of `M`, with a cost at most the bound. -/
def Solves (M : Net S.nd) (F : Sd Q → Col × Col) : Prop :=
  (∀ K ∈ M.X, S.Paints K F) ∧ M.cost (fun K => brk K F) (spS F) ≤ M.bound S.paint.h

/-- The colors of `F` turned by `x` (this is `tu x` at both ends of a side). -/
def turned (x : Fin 3 × Col) (F : Sd Q → Col × Col) (s : Sd Q) : Col × Col :=
  (tnH x.1 (F s).1 + x.2, tnH x.1 (F s).2 + x.2)

/-- `f` on the piece `K`, the turned `F` elsewhere. -/
def paste (S : QuadComplex Q) (K : Finset Q) (f F : Sd Q → Col × Col) (x : Fin 3 × Col) (s : Sd Q) :
    Col × Col := if S.nd s = K then f s else turned x F s

/-- The part of the cost that depends on the choice of `f` and `x`; `1 + ip` is 0, 1 or 2. -/
def val (M : Net S.nd) (K : Finset Q) (F f : Sd Q → Col × Col) (x : Fin 3 × Col) : ℤ :=
  2 * (brk K f : ℤ) + ∑ p ∈ KKs M K, (1 + ip (spS f p) (spS f (M.lk p))) +
    2 * ∑ p ∈ TT M K, (1 + ip (spS f p) (spS (turned x F) (M.lk p)))

theorem netOk_net (hc : S.Connected) (hp : S.Planar) : NetOk S.net where
  sub := subset_rfl
  conn := net_conn hc
  ex _ hp := mem_ex.2 hp
  nc := noCross hc hp S.Tr S.ords fun K hK =>
    ⟨by obtain ⟨q, h, _⟩ := hK; exact ⟨q, h⟩, S.ords_eq hK⟩

/-- A net with pieces has one whose removal leaves the rest connected. -/
theorem NetOk.exists_end {M : Net S.nd} (hM : NetOk M) (h : M.X.Nonempty) :
    ∃ K ∈ M.X, M.Conn (M.del K).X := Net.exists_end hM.conn h

/-- The blocks of a tree `K` do not cross, if the rest is connected. -/
theorem NetOk.noCross_blk {M : Net S.nd} (hM : NetOk M) {K : Finset Q} (hcR : M.Conn (M.del K).X)
    (hT : S.Tr K) : ∀ a c b d, [a, c, b, d].Sublist (S.ords K) → Paint.blk M K a = Paint.blk M K b →
      Paint.blk M K c = Paint.blk M K d → Paint.blk M K a = Paint.blk M K c :=
  S.paint.noCross_blk hcR hM.nc hT

/-- A net without pieces: nothing to do. -/
theorem solves_empty {M : Net S.nd} (h : M.X = ∅) (F : Sd Q → Col × Col) : Solves M F := by
  have h1 : ∀ p, M.lk p = p := fun p => by
    by_contra h2
    have := M.mem p h2
    rw [h] at this
    exact notMem_empty _ this
  refine ⟨fun K hK => absurd (h ▸ hK) (notMem_empty _), ?_⟩
  have h2 : M.cost (fun K => brk K F) (spS F) = 0 := by unfold Net.cost Net.tm; simp [h1, h]
  have h3 : M.bound S.paint.h = 2 := by unfold Net.bound Net.Lk; simp [h1, h]
  rw [h2, h3]
  norm_num

theorem mem_reg {M : Net S.nd} (hM : NetOk M) {K : Finset Q} (hK : K ∈ M.X) : ∃ q, K = S.region q := by
  have h : K ∈ univ.image S.region := hM.sub hK
  obtain ⟨q, _, h1⟩ := mem_image.1 h
  exact ⟨q, h1.symm⟩

theorem spS_turned (x : Fin 3 × Col) (F : Sd Q → Col × Col) (s : Sd Q) :
    spS (turned x F) s = RightAngle.flip x.2 (rots x.1 (spS F s)) := by
  obtain ⟨i, b⟩ := x
  have key : ∀ x y : Col, sp (tnH i x + b) (tnH i y + b) = RightAngle.flip b (rots i (sp x y)) := by
    intro x y
    rw [sp_flip]
    congr 1
    fin_cases i
    · rfl
    · exact sp_rot _ _
    · show sp (ro (ro x)) (ro (ro y)) = rot (rot _)
      rw [sp_rot, sp_rot]
  unfold spS turned
  split_ifs
  · exact key _ _
  · rw [key, rots_neg, flip_neg]

theorem paints_turned {K : Finset Q} {F : Sd Q → Col × Col} (h : S.Paints K F) (x : Fin 3 × Col) :
    S.Paints K (turned x F) ∧ brk K (turned x F) = brk K F := by
  have h1 : Function.Injective fun y => tnH x.1 y + x.2 := fun y z h =>
    tnH_inj x.1 (add_right_cancel h)
  exact h.map (fun y => tnH x.1 y + x.2) (fun y z h => h1 h) (Finite.injective_iff_surjective.1 h1)

/-- Only the colors in the piece matter. -/
theorem paints_congr {q : Q} {f g : Sd Q → Col × Col} (h : S.Paints (S.region q) f)
    (hfg : ∀ s : Sd Q, s.1 ∈ S.region q → g s = f s) :
    S.Paints (S.region q) g ∧ brk (S.region q) g = brk (S.region q) f := by
  refine ⟨⟨fun s hs => ?_, fun s t hst hs => ?_, fun r hr x => ?_, fun r hr hr' i => ?_⟩, ?_⟩
  · rw [hfg s hs]; exact h.ne s hs
  · have ht : t.1 ∈ S.region q := by
      rw [← region_eq hs, ← region_hard hst.1 hst.2]; exact region_self _
    rw [hfg t ht, hfg s hs]; exact h.hard s t hst hs
  · obtain ⟨i, hi⟩ := h.all r hr x
    exact ⟨i, by rw [hfg (r, i) hr]; exact hi⟩
  · rw [hfg (r, i) hr, hfg (r, i + 1) hr]; exact h.str r hr hr' i
  · unfold brk
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun hs => ?_
    rw [hfg s hs, hfg s.nx hs]

/-- The pasted coloring colors all pieces. -/
theorem paste_paints {M : Net S.nd} (hM : NetOk M) {K : Finset Q}
    {f F : Sd Q → Col × Col} (hf : S.Paints K f) (hF : ∀ K' ∈ (M.del K).X, S.Paints K' F)
    (x : Fin 3 × Col) {K' : Finset Q} (hK' : K' ∈ M.X) : S.Paints K' (paste S K f F x) ∧
      brk K' (paste S K f F x) = if K' = K then brk K f else brk K' F := by
  obtain ⟨q, hq⟩ := mem_reg hM hK'
  by_cases h : K' = K
  · rw [ite_eq_left h]
    subst h
    rw [hq] at hf ⊢
    exact paints_congr hf fun s hs => ite_eq_left (nd_iff.2 hs)
  · rw [ite_eq_right h]
    obtain ⟨h1, h2⟩ := paints_turned (hF K' (mem_del.2 ⟨h, hK'⟩)) x
    rw [← h2]
    rw [hq] at h1 h ⊢
    exact paints_congr h1 fun s hs => ite_eq_right fun h' => h ((nd_iff.2 hs).symm.trans h')

/-- The cost of the pasted coloring. -/
theorem paste_cost {M : Net S.nd} (hM : NetOk M) {K : Finset Q} (hK : K ∈ M.X)
    {f F : Sd Q → Col × Col} (hf : S.Paints K f) (hF : ∀ K' ∈ (M.del K).X, S.Paints K' F)
    (x : Fin 3 × Col) :
    M.cost (fun K' => brk K' (paste S K f F x)) (spS (paste S K f F x)) =
      (M.del K).cost (fun K' => brk K' F) (spS F) + val M K F f x := by
  have h1 := M.glue_cost K (TT M K) (KKs M K) rfl rfl hK (brk K f) (spS f) (fun K' => brk K' F)
    (spS (turned x F))
  have h2 : spS (turned x F) = fun s => RightAngle.flip x.2 (rots x.1 (spS F s)) :=
    funext fun s => spS_turned x F s
  have h3 : (M.del K).cost (fun K' => brk K' F) (spS (turned x F)) =
      (M.del K).cost (fun K' => brk K' F) (spS F) := by rw [h2, Net.cost_act]
  have h4 : spS (paste S K f F x) = fun p => if S.nd p = K then spS f p else spS (turned x F) p := by
    funext p
    by_cases h : S.nd p = K <;> simp [spS, paste, h]
  have h5 : M.cost (fun K' => brk K' (paste S K f F x)) (spS (paste S K f F x)) =
      M.cost (fun K' => if K' = K then brk K f else brk K' F)
        (fun p => if S.nd p = K then spS f p else spS (turned x F) p) := by
    rw [h4]
    unfold Net.cost
    congr 2
    exact Finset.sum_congr rfl fun K' hK' => congrArg _ (paste_paints hM hf hF x hK').2
  rw [h3] at h1
  rw [h5]
  unfold val
  refine Eq.trans ?_ (h1.trans (by ring))
  congr!

/-! ## The round -/

/-- The next net is as good as the net before. -/
theorem Nxt.netOk {M : Net S.nd} (hM : NetOk M) {K : Finset Q} (hK : K ∈ M.X)
    (hcR : M.Conn (M.del K).X) {A : Set (Sd Q → Col × Col)} {R : Net S.nd} (h : Nxt M K A R) :
    NetOk R := by
  have h0 : NetOk (M.del K) := ⟨fun K' hK' => hM.sub (mem_del.1 hK').2, conn_del_iff.2 hcR,
    Net.del_ex hM.ex, Net.noCross_del hM.nc S.paint.hord S.paint.hnod⟩
  cases h with
  | two => exact h0
  | none => exact h0
  | twin f h p q ht => exact ⟨h0.sub, Net.sew_conn _ _ _ hcR, Net.sew_ex _ _ _ hM.ex,
      Net.sew_noCross _ _ _ hM.nc S.paint.hord S.paint.hnod hK⟩

theorem Nxt.X {M : Net S.nd} {K : Finset Q} {A : Set (Sd Q → Col × Col)} {R : Net S.nd}
    (h : Nxt M K A R) : R.X = (M.del K).X := by cases h <;> rfl

theorem Nxt.paints {M : Net S.nd} {K : Finset Q} {A : Set (Sd Q → Col × Col)} {R : Net S.nd}
    (h : Nxt M K A R) : ∀ f ∈ A, S.Paints K f := by
  cases h with
  | two f g h =>
    obtain ⟨_, _, _, _, h1, h2, _⟩ := h
    rintro f' (rfl | rfl)
    · exact h1
    · exact h2
  | none f h => rintro f' rfl; exact h.1
  | twin f h => rintro f' rfl; exact h.1

/-- What the pasted coloring must fulfill. -/
theorem solves_paste {M : Net S.nd} (hM : NetOk M) {K : Finset Q} (hK : K ∈ M.X)
    {f F : Sd Q → Col × Col} (hf : S.Paints K f) (hF : ∀ K' ∈ (M.del K).X, S.Paints K' F)
    (x : Fin 3 × Col) : Solves M (paste S K f F x) ↔
      (M.del K).cost (fun K' => brk K' F) (spS F) + val M K F f x ≤ M.bound S.paint.h := by
  rw [← paste_cost hM hK hf hF x]
  exact ⟨fun h => h.2, fun h => ⟨fun K' hK' => (paste_paints hM hf hF x hK').1, h⟩⟩

/-- The same, in the form in which the cases of the round give it. -/
theorem solves_of_le {M : Net S.nd} (hM : NetOk M) {K : Finset Q} (hK : K ∈ M.X)
    {f F : Sd Q → Col × Col} (hf : S.Paints K f) (hF : ∀ K' ∈ (M.del K).X, S.Paints K' F)
    {i : Fin 3} {b : Col}
    (h : 2 * (brk K f : ℤ) + ∑ p ∈ KKs M K, ip (spS f p) (spS f (M.lk p)) +
      ((M.del K).cost (fun K' => brk K' F) (spS F) +
        2 * ∑ p ∈ TT M K, ip (spS f p) (RightAngle.flip b (rots i (spS F (M.lk p))))) ≤
          (M.del K).bound S.paint.h + 2 * S.paint.h K - 2) : Solves M (paste S K f F (i, b)) := by
  rw [solves_paste hM hK hf hF, M.glue_bound K (TT M K) (KKs M K) rfl rfl hK]
  unfold val
  simp only [spS_turned, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- **One round.**  For every solution `F` of the next net some coloring `f` of the answer and some turn
`x` give a solution of the net. -/
theorem net_round {M : Net S.nd} (hM : NetOk M) {K : Finset Q} (hK : K ∈ M.X)
    {A : Set (Sd Q → Col × Col)} {R : Net S.nd} (h : Nxt M K A R)
    {F : Sd Q → Col × Col} (hF : Solves R F) :
    ∃ f ∈ A, ∃ x, Solves M (paste S K f F x) := by
  have hF1 : ∀ K' ∈ (M.del K).X, S.Paints K' F := by rw [← h.X]; exact hF.1
  have hfT : ∀ f, S.Paints K f → ∀ p ∈ TT M K, (spS f p).1 ≠ 0 := fun f hf p hp => by
    have h1 : p.1 ∈ K := by rw [← (mem_TT.1 hp).2.1]; exact region_self _
    rw [spS_axis]; exact sp_axis_ne _ _ (hf.ne p h1)
  have hyT : ∀ p ∈ TT M K, (spS F (M.lk p)).1 ≠ 0 := fun p hp => by
    have h1 := mem_TT.1 hp
    rw [spS_axis]
    exact sp_axis_ne _ _ ((hF1 _ (mem_del.2 ⟨h1.2.2, M.mem' h1.1⟩)).ne _ (region_self _))
  cases h with
  | two f g h =>
    obtain ⟨p, p', hpp, hT, h1, h2, h3, h4, h5, h6⟩ := h
    have hp : p ∈ TT M K := by rw [hT]; simp
    have hp' : p' ∈ TT M K := by rw [hT]; simp
    have hc := hF.2
    by_cases ha : spS F (M.lk p') = neg (spS F (M.lk p))
    · -- the second coloring
      obtain ⟨i, b, hb⟩ := exists_turn (hfT g h2 p hp) (hyT p hp)
      refine ⟨g, by simp, (i, b), solves_of_le hM hK h2 hF1 ?_⟩
      rw [hT, Finset.sum_pair hpp, ha, rots_neg, flip_neg, hb, h4, neg_neg', ip_self_neg', ip_neg_self]
      linarith
    · -- the first coloring
      obtain ⟨i, b, hb⟩ := exists_turn (hfT f h1 p hp) (hyT p hp)
      refine ⟨f, by simp, (i, b), solves_of_le hM hK h1 hF1 ?_⟩
      have h7 : ip (spS f p') (RightAngle.flip b (rots i (spS F (M.lk p')))) ≤ 0 := by
        by_contra h8
        have h9 : ip (spS f p') (RightAngle.flip b (rots i (spS F (M.lk p')))) = 1 := by
          have := ip_le (spS f p') (RightAngle.flip b (rots i (spS F (M.lk p')))); omega
        have h10 := ip_eq_one _ _ h9
        apply ha
        apply eq_neg_of_ip
        rw [← ip_rots i, ← ip_flip b, hb, ← h10, h3, ip_neg_self]
      rw [hT, Finset.sum_pair hpp, hb, ip_self_neg']
      linarith
  | none f h hn =>
    have hc := hF.2
    obtain ⟨h1, h2⟩ := h
    rcases (M.del K).X.eq_empty_or_nonempty with h0 | h0
    · obtain ⟨e1, e2, e3⟩ := Paint.part_empty S.paint.h (T := TT M K) rfl h0 (fun K' => brk K' F) (spS F)
      refine ⟨f, rfl, (0, 0), solves_of_le hM hK h1 hF1 ?_⟩
      rw [e2, e3, e1]
      split_ifs at h2 <;> simp <;> linarith
    have hTn : (TT M K).Nonempty := Paint.part_nonempty rfl hK hM.conn h0
    by_cases hg : GoodS (spS f) (TT M K)
    · rw [ite_eq_right fun h => h.2 hg] at h2
      rcases hg with ha | ⟨p, hp, q, hq, hpq, hneg, hr⟩
      · obtain ⟨i, b, h3⟩ := Paint.part_alpha S.paint.h (hfT f h1) hyT ha hc
        rw [Net.cost_act] at h3
        exact ⟨f, rfl, (i, b), solves_of_le hM hK h1 hF1 (by linarith)⟩
      · exact absurd ⟨hp, hq, hpq, hneg, hr⟩ (hn p q)
    · rw [ite_eq_left ⟨hTn, hg⟩] at h2
      obtain ⟨b, h3⟩ := Paint.part_bad S.paint.h (spS f) hyT hc
      rw [Net.cost_act] at h3
      exact ⟨f, rfl, (0, b), solves_of_le hM hK h1 hF1 (by linarith)⟩
  | twin f h p q ht =>
    have hc := hF.2
    obtain ⟨h1, h2⟩ := h
    have hg : GoodS (spS f) (TT M K) := Or.inr ⟨p, ht.hp, q, ht.hq, ht.ne, ht.neg, ht.only⟩
    rw [ite_eq_right fun h => h.2 hg] at h2
    obtain ⟨i, b, h3⟩ := Paint.part_beta S.paint.h (hfT f h1) hyT ht.hp ht.hq (mem_TT.1 ht.hp)
      (mem_TT.1 ht.hq) ht.ne ht.neg ht.only hc
    rw [Net.cost_act] at h3
    exact ⟨f, rfl, (i, b), solves_of_le hM hK h1 hF1 (by linarith)⟩

/-- **One round, with the smallest value.** -/
theorem net_round_min {M : Net S.nd} (hM : NetOk M) {K : Finset Q} (hK : K ∈ M.X)
    {A : Set (Sd Q → Col × Col)} {R : Net S.nd} (h : Nxt M K A R)
    {F : Sd Q → Col × Col} (hF : Solves R F) {f : Sd Q → Col × Col} (hf : f ∈ A) {x : Fin 3 × Col}
    (hmin : ∀ f' ∈ A, ∀ x', val M K F f x ≤ val M K F f' x') : Solves M (paste S K f F x) := by
  have hF1 : ∀ K' ∈ (M.del K).X, S.Paints K' F := by rw [← h.X]; exact hF.1
  obtain ⟨f', hf', x', h1⟩ := net_round hM hK h hF
  rw [solves_paste hM hK (h.paints f' hf') hF1] at h1
  rw [solves_paste hM hK (h.paints f hf) hF1]
  have := hmin f' hf' x'
  linarith

/-! ## `E1` and `E2` from good blocks -/

theorem h_nonneg (K : Finset Q) : 0 ≤ S.paint.h K := by
  show (0 : ℤ) ≤ if S.Rg K then 1 else 0
  split_ifs <;> norm_num

/-- Breaks and bad blocks together at most `h K`. -/
theorem e1_of_bad {M : Net S.nd} (hM : NetOk M) {K : Finset Q} {f : Sd Q → Col × Col}
    (hP : S.Paints K f)
    (h : (brk K f : ℤ) + bad S.nd S.ex (spS f) K (Paint.blk M K) ≤ S.paint.h K) : E1 M K f := by
  have h1 := Paint.bad_le (K := K) hM.ex (spS f) (T := TT M K) (KK := KKs M K) rfl rfl
  exact ⟨hP, by linarith⟩

/-- The block of a link from `K` to `K`. -/
theorem blockOf_KKs {M : Net S.nd} (hM : NetOk M) {K : Finset Q} {p : Sd Q} (hp : p ∈ KKs M K) :
    blockOf S.nd S.ex K (Paint.blk M K) (Paint.blk M K p) = {p, M.lk p} := by
  rw [Paint.blockOf_pair hM.ex (mem_KKs.1 hp)]
  ext; simp

/-- The block of the links to the other pieces. -/
theorem blockOf_TT {M : Net S.nd} (hM : NetOk M) {K : Finset Q} {p : Sd Q} (hp : p ∈ TT M K) :
    blockOf S.nd S.ex K (Paint.blk M K) (Paint.blk M K p) = TT M K := by
  have h := mem_TT.1 hp
  rw [(Paint.blk_empty p).2 ⟨h.1, h.2.2⟩, Paint.blockOf_rest hM.ex]
  rfl

theorem ip_le_of_good {g : Sd Q → SP} {p q : Sd Q} (hpq : p ≠ q) (h : GoodS g {p, q}) :
    ip (g p) (g q) ≤ 0 := by
  by_contra h1
  have h2 : ip (g p) (g q) = 1 := by have := ip_le (g p) (g q); omega
  refine Paint.not_goodS_pair hpq (ip_eq_one _ _ h2) ?_
  convert h

/-- If all pairs of `K` but the pair `B` are good, the links from `K` to `K` cost at most 2. -/
theorem sum_le_two {M : Net S.nd} {K : Finset Q} {g : Sd Q → SP} {B : Finset (Sd Q)}
    (h : ∀ r ∈ KKs M K, {r, M.lk r} ≠ B → GoodS g {r, M.lk r}) {Z : Finset (Sd Q)}
    (hZ : Z ⊆ KKs M K) : ∑ r ∈ Z, ip (g r) (g (M.lk r)) ≤ 2 := by
  have h1 : ∀ r ∈ Z, ip (g r) (g (M.lk r)) ≤ if {r, M.lk r} = B then 1 else 0 := fun r hr => by
    split_ifs with h2
    · exact ip_le _ _
    · exact ip_le_of_good (mem_KKs.1 (hZ hr)).1.symm (h r (hZ hr) h2)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : (Z.filter fun r => {r, M.lk r} = B).card ≤ 2 := by
    rcases (Z.filter fun r => {r, M.lk r} = B).eq_empty_or_nonempty with h4 | ⟨r, hr⟩
    · rw [h4]; simp
    · refine (card_le_card (t := {r, M.lk r}) fun x hx => ?_).trans card_le_two
      rw [(mem_filter.1 hr).2, ← (mem_filter.1 hx).2]
      simp
  exact_mod_cast h3

/-- If all of them are good, at most 0. -/
theorem sum_le_zero {M : Net S.nd} {K : Finset Q} {g : Sd Q → SP} {Z : Finset (Sd Q)}
    (hZ : Z ⊆ KKs M K) (h : ∀ r ∈ Z, GoodS g {r, M.lk r}) :
    ∑ r ∈ Z, ip (g r) (g (M.lk r)) ≤ 0 :=
  Finset.sum_nonpos fun r hr => ip_le_of_good (mem_KKs.1 (hZ hr)).1.symm (h r hr)

/-- One pair of `K` with opposite signs pays 2. -/
theorem sum_opposite {M : Net S.nd} {K : Finset Q} {g : Sd Q → SP} {p : Sd Q} (hp : p ∈ KKs M K)
    (hneg : g (M.lk p) = neg (g p)) : ∑ r ∈ KKs M K, ip (g r) (g (M.lk r)) =
      ∑ r ∈ KKs M K \ {p, M.lk p}, ip (g r) (g (M.lk r)) - 2 := by
  have h1 := mem_KKs.1 hp
  have h2 : {p, M.lk p} ⊆ KKs M K := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact mem_KKs.2 ⟨M.lk_ne h1.1, h1.2.2, by rw [M.inv]; exact h1.2.1⟩
  rw [← Finset.sum_sdiff h2, Finset.sum_pair h1.1.symm, M.inv, hneg, ip_self_neg', ip_neg_self]
  ring

/-- `E1` when all blocks are good. -/
theorem e1_of_good {M : Net S.nd} {K : Finset Q} {f : Sd Q → Col × Col} (hP : S.Paints K f)
    (hb : (brk K f : ℤ) ≤ S.paint.h K) (hK : ∀ r ∈ KKs M K, GoodS (spS f) {r, M.lk r})
    (hT : (TT M K).Nonempty → GoodS (spS f) (TT M K)) : E1 M K f := by
  refine ⟨hP, ?_⟩
  rw [ite_eq_right fun h => h.2 (hT h.1)]
  have := sum_le_zero subset_rfl hK
  linarith

/-- `E1` when a link `p` from `K` to `K` has opposite pairs and only one more block `B` may be bad. -/
theorem e1_of_flip {M : Net S.nd} {K : Finset Q} {f : Sd Q → Col × Col} (hP : S.Paints K f)
    (hb : (brk K f : ℤ) ≤ S.paint.h K) {p : Sd Q} (hp : p ∈ KKs M K)
    (hneg : spS f (M.lk p) = neg (spS f p)) {B : Finset (Sd Q)}
    (hK : ∀ r ∈ KKs M K, {r, M.lk r} ≠ B → GoodS (spS f) {r, M.lk r})
    (hT : (TT M K).Nonempty → TT M K ≠ B → GoodS (spS f) (TT M K)) : E1 M K f := by
  refine ⟨hP, ?_⟩
  rw [sum_opposite hp hneg]
  split_ifs with h
  · have hB : TT M K = B := by
      by_contra h1; exact h.2 (hT h.1 h1)
    have := sum_le_zero (M := M) (K := K) (g := spS f) (Z := KKs M K \ {p, M.lk p}) sdiff_subset
      fun r hr => by
        have hr1 := (mem_sdiff.1 hr).1
        refine hK r hr1 fun h1 => ?_
        have h2 : r ∈ TT M K := by rw [hB, ← h1]; simp
        exact (mem_TT.1 h2).2.2 (mem_KKs.1 hr1).2.2
    linarith
  · have := sum_le_two hK (Z := KKs M K \ {p, M.lk p}) sdiff_subset
    linarith

/-- `E2`: at the two links to other pieces `f` has equal and `g` opposite pairs; all other blocks are
good for `f`, and all but `B` are good for `g`. -/
theorem e2_of_flip {M : Net S.nd} {K : Finset Q} {f g : Sd Q → Col × Col} (hf : S.Paints K f)
    (hg : S.Paints K g) (bf : (brk K f : ℤ) ≤ S.paint.h K) (bg : (brk K g : ℤ) ≤ S.paint.h K)
    {p p' : Sd Q} (hpp : p ≠ p') (hT : TT M K = {p, p'}) (h1 : spS f p' = spS f p)
    (h2 : spS g p' = neg (spS g p)) (hf' : ∀ r ∈ KKs M K, GoodS (spS f) {r, M.lk r})
    {B : Finset (Sd Q)} (hg' : ∀ r ∈ KKs M K, {r, M.lk r} ≠ B → GoodS (spS g) {r, M.lk r}) :
    E2 M K f g := by
  have e1 := sum_le_zero subset_rfl hf'
  have e2 := sum_le_two hg' subset_rfl
  exact ⟨p, p', hpp, hT, hf, hg, h1, h2, by linarith, by linarith⟩

end Algorithm.Colr
