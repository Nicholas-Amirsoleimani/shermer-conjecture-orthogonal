module

public import Rooms.Cutting
public import Mathlib.Data.List.Chain

/-!
# Mountains: what happens under one ceiling

`Mtn m l`: the walls of the list `l` (from left to right) hang together by floors, all corners of
this chain (without the two ends that go up) are lower than `m`; by recursion on the highest floor.
`ceil`: a ceiling over such a chain; the part below it is cut into good quads.
-/

@[expose] public section

namespace Rooms
namespace Pos
variable {W : Type*} (c : Pos W)

inductive Mtn : ℝ → List W → Prop
  | single (m : ℝ) (F : W) : Mtn m [F]
  | join {m : ℝ} {A B : List W} {F G : W} (hF : F ∈ A.getLast?) (hG : G ∈ B.head?)
      (h1 : c.YB F < m) (h2 : c.YW G < m) (hX : c.X F < c.X G)
      (h : c.YB F = c.YW G ∨ (c.YB F < c.YW G ∧ B = [G]) ∨ (c.YW G < c.YB F ∧ A = [F]))
      (hA : Mtn (c.YB F) A) (hB : Mtn (c.YW G) B) : Mtn m (A ++ B)

/-- `σ` leads from every member of the list to the next one. -/
def Follows (σ : Equiv.Perm W) (l : List W) : Prop := l.IsChain fun E G => σ E = G

/-- The walls stand from left to right. -/
def Sorted (l : List W) : Prop := l.Pairwise fun E G => c.X E < c.X G

variable {c}

theorem Mtn.mono {m m' : ℝ} {l : List W} (h : c.Mtn m l) (hm : m ≤ m') : c.Mtn m' l := by
  cases h with
  | single => exact .single _ _
  | join hF hG h1 h2 hX h hA hB => exact .join hF hG (h1.trans_le hm) (h2.trans_le hm) hX h hA hB

theorem Mtn.ne_nil {m : ℝ} {l : List W} (h : c.Mtn m l) : l ≠ [] := by
  cases h with
  | single => simp
  | join hF hG => rintro h; simp only [List.append_eq_nil_iff] at h; simp [h.1] at hF

theorem mem_getLast?_append {A B : List W} (hB : B ≠ []) {F : W} :
    F ∈ (A ++ B).getLast? ↔ F ∈ B.getLast? := by
  rw [List.getLast?_append_of_ne_nil _ hB]

theorem mem_head?_append {A B : List W} (hA : A ≠ []) {F : W} :
    F ∈ (A ++ B).head? ↔ F ∈ A.head? := by
  rw [List.head?_append_of_ne_nil _ hA]

theorem Mtn.last {m : ℝ} {l : List W} (h : c.Mtn m l) : ∀ F ∈ l.getLast?, l = [F] ∨ c.YW F < m := by
  induction h with
  | single m F => intro G hG; simp at hG; simp [hG]
  | join hF hG h1 h2 hX h hA hB ihA ihB =>
    intro K hK
    rw [mem_getLast?_append hB.ne_nil] at hK
    rcases ihB K hK with h' | h'
    · subst h'; simp at hG; subst hG; exact .inr h2
    · exact .inr (h'.trans h2)

theorem Mtn.head {m : ℝ} {l : List W} (h : c.Mtn m l) : ∀ F ∈ l.head?, l = [F] ∨ c.YB F < m := by
  induction h with
  | single m F => intro G hG; simp at hG; simp [hG]
  | join hF hG h1 h2 hX h hA hB ihA ihB =>
    intro K hK
    rw [mem_head?_append hA.ne_nil] at hK
    rcases ihA K hK with h' | h'
    · subst h'; simp at hF; subst hF; exact .inr h1
    · exact .inr (h'.trans h1)

theorem Sorted.le_last {l : List W} (h : c.Sorted l) {F : W} (hF : F ∈ l.getLast?) :
    ∀ y ∈ l, y = F ∨ c.X y < c.X F := by
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 hF
  intro y hy
  rcases List.mem_append.1 hy with h' | h'
  · exact .inr ((List.pairwise_append.1 h).2.2 y h' F (by simp))
  · exact .inl (by simpa using h')

theorem Sorted.head_le {l : List W} (h : c.Sorted l) {F : W} (hF : F ∈ l.head?) :
    ∀ y ∈ l, y = F ∨ c.X F < c.X y := by
  obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.1 hF
  intro y hy
  rcases List.mem_cons.1 hy with h' | h'
  · exact .inl h'
  · exact .inr ((List.pairwise_cons.1 h).1 y h')

theorem Follows.congr {σ σ' : Equiv.Perm W} {l : List W} (h : Follows σ l) (hs : c.Sorted l)
    (h' : ∀ y ∈ l, y ∉ l.getLast? → σ' y = σ y) : Follows σ' l := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b l =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
      obtain ⟨h3, h4⟩ := List.pairwise_cons.1 hs
      refine List.isChain_cons_cons.2 ⟨?_, ih h2 h4 fun y hy hy' => h' y (by simp [hy]) ?_⟩
      · rw [h' a (by simp) ?_, h1]
        intro ha
        have : a ∈ (b :: l).getLast? := by simpa using ha
        exact lt_irrefl _ (h3 a (List.mem_of_mem_getLast? this))
      · simpa using hy'

variable [DecidableEq W]

/-- What is left of a chain under a ceiling `E → G`: `A'` = the walls left of `G` that hang
together with `G` now, `B'` = the walls right of `E` that hang together with `E` now. -/
structure Result (c : Pos W) (σ : Equiv.Perm W) (l : List W) (E G : W)
    (σ' : Equiv.Perm W) (A' B' : List W) : Prop where
  pre : A' <+: l
  suf : B' <:+ l
  left : ∀ y ∈ A', c.X y < c.X G
  right : ∀ y ∈ B', c.X E < c.X y
  nilA : A' = [] ↔ G ∈ l
  nilB : B' = [] ↔ E ∈ l
  mtnA : ∀ m, c.YW G < m → c.YB E < m → c.Mtn m (A' ++ [G])
  mtnB : ∀ m, c.YW G < m → c.YB E < m → c.Mtn m (E :: B')
  folA : Follows σ' (A' ++ [G])
  folB : Follows σ' (E :: B')
  fix : ∀ y ∈ l, y ∉ A' → y ∉ B' → σ' y = y
  same : ∀ y, y ∉ l → y ≠ E → σ' y = σ y
  lst : ∀ y ∈ l.getLast?, y ≠ E → σ' y = σ y

/-- All black ends of a chain, except the last one, are lower than `m`. -/
theorem Mtn.lower {m : ℝ} {l : List W} (h : c.Mtn m l) : ∀ y ∈ l, y ∉ l.getLast? → c.YB y < m := by
  induction h with
  | single m F => intro y hy hy'; simp at hy hy'; exact absurd hy.symm hy'
  | @join m A B F K hF hG h1 h2 hX h hA hB ihA ihB =>
    intro y hy hy'
    rw [mem_getLast?_append hB.ne_nil] at hy'
    rcases List.mem_append.1 hy with e | e
    · by_cases e1 : y ∈ A.getLast?
      · rw [Option.mem_unique e1 hF]; exact h1
      · exact (ihA y e e1).trans h1
    · exact (ihB y e hy').trans h2

/-- `P σ ts` is inherited backwards along the steps of the stack machine: `ts` = the ceilings `E → σ E`
that are still to be done, each with the chain under it. -/
structure Runs (c : Pos W) (P : Equiv.Perm W → List (W × List W) → Prop) : Prop where
  pop : ∀ σ E l ts, l ≠ [] → ¬ c.X (σ E) < c.X E → P σ ts → P σ ((E, l) :: ts)
  cut : ∀ σ E F A B ts, F ∈ A.getLast? → B ≠ [] → c.Sorted (A ++ B) →
    (∀ y ∈ A ++ B, y ∉ (A ++ B).getLast? → y ≠ F → c.YB y < c.YB F) →
    c.X (σ E) < c.X E → c.Good F (σ F) E (σ E) →
    P (σ * Equiv.swap F E) ((F, A) :: (E, B) :: ts) → P σ ((E, A ++ B) :: ts)

/-- A chain `l` under the ceiling `E → G`: it is enough to know `P` for the result. -/
theorem run {P : Equiv.Perm W → List (W × List W) → Prop} (hP : c.Runs P)
    (hinj : Function.Injective c.X) {u : ℝ} {l : List W} (hm : c.Mtn u l) :
    ∀ (ts : List (W × List W)) (σ : Equiv.Perm W) (E G : W), c.Sorted l → Follows σ l → σ E = G →
    u ≤ c.YB E → u ≤ c.YW G →
    (E ∈ l.getLast? ∨ (E ∉ l ∧ (∀ h ∈ l.getLast?, c.X E < c.X h) ∧ c.YB E < c.YW E)) →
    (G ∈ l.head? ∨ (G ∉ l ∧ (∀ h ∈ l.head?, c.X h < c.X G) ∧ c.YW G < c.YB G)) →
    ((c.YB E = c.YW G ∧ c.X G < c.X E) ∨ (c.YB E < c.YW G ∧ E ∈ l.getLast?) ∨
      (c.YW G < c.YB E ∧ G ∈ l.head?)) →
    (∀ σ' A' B', c.Result σ l E G σ' A' B' → P σ' ts) → P σ ((E, l) :: ts) := by
  induction hm with
  | single m F =>
    intro ts σ E G hs hf hEG huE huG hE hG hY cb
    simp only [List.getLast?_singleton, List.head?_cons, Option.mem_def, Option.some.injEq,
      List.mem_singleton] at hE hG hY
    rcases hE with rfl | ⟨hE1, hE2, hE3⟩
    · rcases hG with h | ⟨hG1, hG2, hG3⟩
      · subst h
        refine hP.pop σ _ _ ts (by simp) (by rw [hEG]; exact lt_irrefl _) <|
          cb σ [] [] ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_,
            fun _ _ _ => rfl⟩
        · intros; exact .single _ _
        · intros; exact .single _ _
        · exact .singleton _
        · exact .singleton _
        · intro y hy _ _; simp at hy; subst hy; exact hEG
        · intros; rfl
      · have hX := hG2 _ rfl
        have hY' : c.YB F < c.YW G := by
          rcases hY with h | h | h
          · exact absurd h.2 (lt_asymm hX)
          · exact h.1
          · exact absurd h.2.symm hG1
        refine hP.pop σ _ _ ts (by simp) (by rw [hEG]; exact lt_asymm hX) <|
          cb σ [F] [] ⟨by simp, by simp, by simpa using hX, by simp, by simpa using hG1,
            by simp, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
        · intro m h1 h2
          exact .join (F := F) (G := G) (by simp) (by simp) h2 h1 hX (.inr (.inl ⟨hY', rfl⟩))
            (.single _ _) (.single _ _)
        · intros; exact .single _ _
        · simpa [Follows] using hEG
        · exact .singleton _
        · intro y hy h; exact absurd hy h
        · intros; rfl
    · have hX := hE2 _ rfl
      rcases hG with h | ⟨hG1, hG2, hG3⟩
      · subst h
        have hY' : c.YW F < c.YB E := by
          rcases hY with h | h | h
          · exact absurd h.2 (lt_asymm hX)
          · exact absurd h.2.symm hE1
          · exact h.1
        refine hP.pop σ _ _ ts (by simp) (by rw [hEG]; exact lt_asymm hX) <|
          cb σ [] [F] ⟨by simp, by simp, by simp, by simpa using hX, by simp,
            by simpa using hE1, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
        · intros; exact .single _ _
        · intro m h1 h2
          exact .join (A := [E]) (B := [F]) (F := E) (G := F) (by simp) (by simp) h2 h1 hX
            (.inr (.inr ⟨hY', rfl⟩)) (.single _ _) (.single _ _)
        · exact .singleton _
        · simpa [Follows] using hEG
        · intro y hy _ h; exact absurd hy h
        · intros; rfl
      · exfalso
        have := hG2 _ rfl
        rcases hY with h | h | h
        · linarith [h.2]
        · exact hE1 h.2.symm
        · exact hG1 h.2.symm
  | @join m A B F K hF hK h1 h2 hX h hA hB ihA ihB =>
    intro ts σ E G hs hf hEG huE huG hE hG hY cb
    have hAn := hA.ne_nil
    have hBn := hB.ne_nil
    have hFA := List.mem_of_mem_getLast? hF
    have hKB := List.mem_of_mem_head? hK
    obtain ⟨sA, sB, sAB⟩ := List.pairwise_append.1 hs
    obtain ⟨fA, fB, fAB⟩ := List.isChain_append.1 hf
    have hFK : σ F = K := fAB F hF K hK
    have hEl : E ∈ (A ++ B).getLast? ↔ E ∈ B.getLast? := mem_getLast?_append hBn
    have hGl : G ∈ (A ++ B).head? ↔ G ∈ A.head? := mem_head?_append hAn
    have hl0 : A ++ B ≠ [] := by simp [hAn]
    rcases lt_trichotomy (c.X E) (c.X G) with hlt | heq | hgt
    · -- the new edge is a floor
      rcases hY with h' | ⟨hY, h'⟩ | ⟨hY, h'⟩
      · exact absurd h'.2 (lt_asymm hlt)
      · have hlt' : ∀ y ∈ A ++ B, c.X y < c.X G := fun y hy =>
          (hs.le_last h' y hy).elim (fun h => h ▸ hlt) fun h => h.trans hlt
        have hGn : G ∉ A ++ B := fun h => lt_irrefl _ (hlt' G h)
        have hEm := List.mem_of_mem_getLast? h'
        refine hP.pop σ _ _ ts hl0 (by rw [hEG]; exact lt_asymm hlt) <|
          cb σ (A ++ B) [] ⟨List.prefix_rfl, List.nil_suffix, hlt', by simp,
            by simp only [hl0, hGn], by simp only [hEm], ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
        · intro m' e1 e2
          exact .join (F := E) (G := G) h' (by simp) e2 e1 hlt (.inr (.inl ⟨hY, rfl⟩))
            ((Mtn.join hF hK h1 h2 hX h hA hB).mono huE) (.single _ _)
        · intros; exact .single _ _
        · refine hf.append (.singleton _) fun x hx y hy => ?_
          simp at hy; subst hy
          rw [Option.mem_unique hx h', hEG]
        · exact .singleton _
        · intro y hy h; exact absurd hy h
        · intros; rfl
      · have hlt' : ∀ y ∈ A ++ B, c.X E < c.X y := fun y hy =>
          (hs.head_le h' y hy).elim (fun h => h ▸ hlt) fun h => hlt.trans h
        have hEn : E ∉ A ++ B := fun h => lt_irrefl _ (hlt' E h)
        have hGm := List.mem_of_mem_head? h'
        refine hP.pop σ _ _ ts hl0 (by rw [hEG]; exact lt_asymm hlt) <|
          cb σ [] (A ++ B) ⟨List.nil_prefix, List.suffix_rfl, by simp, hlt',
            by simp only [hGm], by simp only [hl0, hEn], ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
        · intros; exact .single _ _
        · intro m' e1 e2
          exact .join (A := [E]) (F := E) (G := G) (by simp) h' e2 e1 hlt
            (.inr (.inr ⟨hY, rfl⟩)) (.single _ _)
            ((Mtn.join hF hK h1 h2 hX h hA hB).mono huG)
        · exact .singleton _
        · refine List.IsChain.cons hf fun y hy => ?_
          rw [Option.mem_unique hy h', hEG]
        · intro y hy _ h; exact absurd hy h
        · intros; rfl
    · exfalso
      have hEG' : E = G := hinj heq
      subst hEG'
      rw [hEl] at hE
      rw [hGl] at hG
      rcases hE with hE | ⟨hE1, _, hE3⟩
      · rcases hG with hG | ⟨hG1, _, _⟩
        · exact lt_irrefl _ (sAB _ (List.mem_of_mem_head? hG) _ (List.mem_of_mem_getLast? hE))
        · exact hG1 (List.mem_append_right _ (List.mem_of_mem_getLast? hE))
      · rcases hG with hG | ⟨_, _, hG3⟩
        · exact hE1 (List.mem_append_left _ (List.mem_of_mem_head? hG))
        · rcases hY with h' | h' | h'
          · exact lt_irrefl _ h'.2
          · exact hE1 (List.mem_of_mem_getLast? h'.2)
          · exact hE1 (List.mem_of_mem_head? h'.2)
    · -- one quad: floor `F → K`, ceiling `E → G`
      rw [hEl] at hE hY
      rw [hGl] at hG hY
      have hFne : F ≠ E := by
        rintro rfl
        rcases hE with hE | ⟨hE1, _, _⟩
        · exact lt_irrefl _ (sAB _ hFA _ (List.mem_of_mem_getLast? hE))
        · exact hE1 (List.mem_append_left _ hFA)
      have hu1 : c.YB F < c.YB E := h1.trans_le huE
      have hu2 : c.YB F < c.YW G := h1.trans_le huG
      have hv1 : c.YW K < c.YB E := h2.trans_le huE
      have hv2 : c.YW K < c.YW G := h2.trans_le huG
      have hEK : B = [K] → c.X E ≤ c.X K := by
        rintro rfl
        rcases hE with hE | ⟨_, hE2, _⟩
        · simp at hE; rw [hE]
        · exact (hE2 K (by simp)).le
      have hFG : A = [F] → c.X F ≤ c.X G := by
        rintro rfl
        rcases hG with hG | ⟨_, hG2, _⟩
        · simp at hG; rw [hG]
        · exact (hG2 F (by simp)).le
      have hleE : E ∈ B.getLast? → ∀ y ∈ A ++ B, c.X y ≤ c.X E := fun h' y hy =>
        (hs.le_last (hEl.2 h') y hy).elim (fun h => h ▸ le_rfl) le_of_lt
      have hgeG : G ∈ A.head? → ∀ y ∈ A ++ B, c.X G ≤ c.X y := fun h' y hy =>
        (hs.head_le (hGl.2 h') y hy).elim (fun h => h ▸ le_rfl) le_of_lt
      have hFl : F ∈ A ++ B := List.mem_append_left _ hFA
      have hKl : K ∈ A ++ B := List.mem_append_right _ hKB
      have hbel : ∀ y ∈ A ++ B, c.YB E = c.YW G ∨ (c.YB E < c.YW G ∧ c.X y ≤ c.X E) ∨
          (c.YW G < c.YB E ∧ c.X G ≤ c.X y) := by
        intro y hy
        rcases hY with h' | h' | h'
        · exact .inl h'.1
        · exact .inr (.inl ⟨h'.1, hleE h'.2 y hy⟩)
        · exact .inr (.inr ⟨h'.1, hgeG h'.2 y hy⟩)
      have hleft : c.LeftOk F G := by
        rcases lt_trichotomy (c.X F) (c.X G) with e | e | e
        · refine .inr (.inl ⟨e, ?_⟩)
          rcases hG with hG | ⟨_, _, hG3⟩
          · exact absurd (hgeG hG F hFl) (not_le.2 e)
          · exact hG3
        · exact .inl (hinj e)
        · refine .inr (.inr ⟨e, ?_⟩)
          rcases hA.last F hF with h' | h'
          · exact absurd (hFG h') (not_le.2 e)
          · exact h'
      have hright : c.RightOk E K := by
        rcases lt_trichotomy (c.X E) (c.X K) with e | e | e
        · refine .inr (.inl ⟨e, ?_⟩)
          rcases hE with hE | ⟨_, _, hE3⟩
          · exact absurd (hleE hE K hKl) (not_le.2 e)
          · exact hE3
        · exact .inl (hinj e)
        · refine .inr (.inr ⟨e, ?_⟩)
          rcases hB.head K hK with h' | h'
          · exact absurd (hEK h') (not_le.2 e)
          · exact h'
      have hgood : c.Good F (σ F) E (σ E) := by
        rw [hFK, hEG]
        refine ⟨hX, hgt, ccw_above hX hu1 hv1 ?_, ccw_above hX hu2 hv2 ?_,
          ccw_below hgt hu1 hu2 (hbel F hFl), ccw_below hgt hv1 hv2 (hbel K hKl), hleft, hright⟩
        · rcases h with h | h | h
          · exact .inl h
          · exact .inr (.inl ⟨h.1, hEK h.2⟩)
          · exact .inr (.inr ⟨h.1, (hFG h.2).trans hgt.le⟩)
        · rcases h with h | h | h
          · exact .inl h
          · exact .inr (.inl ⟨h.1, hgt.le.trans (hEK h.2)⟩)
          · exact .inr (.inr ⟨h.1, hFG h.2⟩)
      have htop : ∀ y ∈ A ++ B, y ∉ (A ++ B).getLast? → y ≠ F → c.YB y < c.YB F := by
        intro y hy hy' hyF
        rw [mem_getLast?_append hBn] at hy'
        rcases List.mem_append.1 hy with e | e
        · exact hA.lower y e fun e1 => hyF (Option.mem_unique e1 hF)
        · have h3 := hB.lower y e hy'
          rcases h with h | h | h
          · rw [h]; exact h3
          · exfalso; rw [h.2] at e hy'; simp at e hy'; exact hy' e.symm
          · exact h3.trans h.1
      refine hP.cut σ E F A B ts hF hBn hs htop (by rw [hEG]; exact hgt) hgood ?_
      have s1F : (σ * Equiv.swap F E) F = G := by simp [hEG]
      have s1E : (σ * Equiv.swap F E) E = K := by simp [hFK]
      have s1 : ∀ y, y ≠ F → y ≠ E → (σ * Equiv.swap F E) y = σ y := fun y e1 e2 => by
        simp [Equiv.swap_apply_of_ne_of_ne e1 e2]
      generalize σ * Equiv.swap F E = σ1 at s1F s1E s1 ⊢
      have hEA : E ∉ A := by
        intro hEA
        rcases hE with hE | ⟨hE1, _, _⟩
        · exact lt_irrefl _ (sAB _ hEA _ (List.mem_of_mem_getLast? hE))
        · exact hE1 (List.mem_append_left _ hEA)
      have hGB : G ∉ B := by
        intro hGB
        rcases hG with hG | ⟨hG1, _, _⟩
        · exact lt_irrefl _ (sAB _ (List.mem_of_mem_head? hG) _ hGB)
        · exact hG1 (List.mem_append_right _ hGB)
      have hAB : ∀ y, y ∈ A → y ∉ B := fun y e1 e2 => lt_irrefl _ (sAB _ e1 _ e2)
      have fA1 : Follows σ1 A := by
        refine Follows.congr fA sA fun y hy hy' => s1 y ?_ (fun e => hEA (e ▸ hy))
        rintro rfl; exact hy' hF
      refine ihA ((E, B) :: ts) σ1 F G sA fA1 s1F le_rfl hu2.le (.inl hF) ?_ (.inr (.inl ⟨hu2, hF⟩)) ?_
      · rcases hG with hG | ⟨hG1, hG2, hG3⟩
        · exact .inl hG
        · exact .inr ⟨fun e => hG1 (List.mem_append_left _ e),
            fun h e => hG2 h ((mem_head?_append hAn).2 e), hG3⟩
      intro σ2 A' B1 r1
      have hB1 : B1 = [] := r1.nilB.2 hFA
      subst hB1
      have s2E : σ2 E = K := by rw [r1.same E hEA hFne.symm, s1E]
      have fB2 : Follows σ2 B := by
        refine Follows.congr fB sB fun y hy hy' => ?_
        have hyA : y ∉ A := fun e => hAB y e hy
        have hyF : y ≠ F := fun e => hyA (e ▸ hFA)
        rw [r1.same y hyA hyF]
        refine s1 y hyF ?_
        rintro rfl
        rcases hE with hE | ⟨hE1, _, _⟩
        · exact hy' hE
        · exact hE1 (List.mem_append_right _ hy)
      refine ihB ts σ2 E K sB fB2 s2E hv1.le le_rfl ?_ (.inl hK) (.inr (.inr ⟨hv1, hK⟩)) ?_
      · rcases hE with hE | ⟨hE1, hE2, hE3⟩
        · exact .inl hE
        · exact .inr ⟨fun e => hE1 (List.mem_append_right _ e),
            fun h e => hE2 h ((mem_getLast?_append hBn).2 e), hE3⟩
      intro σ3 A1 B' r2
      have hA1 : A1 = [] := r2.nilA.2 hKB
      subst hA1
      have hA'A : ∀ y ∈ A', y ∈ A := fun y hy => r1.pre.subset hy
      have s3 : ∀ y ∈ A, σ3 y = σ2 y := fun y hy =>
        r2.same y (hAB y hy) (fun e => hEA (e ▸ hy))
      refine cb σ3 A' B' ⟨r1.pre.trans (List.prefix_append _ _), r2.suf.trans (List.suffix_append _ _),
        r1.left, r2.right, ?_, ?_, ?_, ?_, ?_, r2.folB, ?_, ?_, ?_⟩
      · rw [r1.nilA, List.mem_append]; exact ⟨.inl, fun h => h.resolve_right hGB⟩
      · rw [r2.nilB, List.mem_append]; exact ⟨.inr, fun h => h.resolve_left hEA⟩
      · exact fun m' e1 e2 => r1.mtnA m' e1 (hu1.trans e2)
      · exact fun m' e1 e2 => r2.mtnB m' (hv2.trans e1) e2
      · refine Follows.congr (c := c) r1.folA ?_ fun y hy hy' => ?_
        · refine List.pairwise_append.2 ⟨sA.sublist r1.pre.sublist, by simp, ?_⟩
          intro x hx y hy
          simp at hy; subst hy; exact r1.left x hx
        · rcases List.mem_append.1 hy with e | e
          · exact s3 y (hA'A y e)
          · simp at e; subst e; simp at hy'
      · intro y hy e1 e2
        rcases List.mem_append.1 hy with e | e
        · rw [s3 y e]; exact r1.fix y e e1 (by simp)
        · exact r2.fix y e (by simp) e2
      · intro y hy e1
        have hyA : y ∉ A := fun e => hy (List.mem_append_left _ e)
        have hyB : y ∉ B := fun e => hy (List.mem_append_right _ e)
        have hyF : y ≠ F := fun e => hyA (e ▸ hFA)
        rw [r2.same y hyB e1, r1.same y hyA hyF, s1 y hyF e1]
      · intro y hy e1
        rw [mem_getLast?_append hBn] at hy
        have hyA : y ∉ A := fun e => hAB y e (List.mem_of_mem_getLast? hy)
        have hyF : y ≠ F := fun e => hyA (e ▸ hFA)
        rw [r2.lst y hy e1, r1.same y hyA hyF, s1 y hyF e1]

end Pos
end Rooms
