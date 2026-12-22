import Mathlib.Data.Finset.Card

/-!
The component argument of §10 of "Two simultaneous insertions".
The finite menu lemma (§6) is an explicit input, as is availability of the
private menus from §9. All rows here are actual sets of points.
-/
namespace TwoInsertions
open Finset

abbrev Row (α : Type*) := Finset α
variable {α : Type*} [DecidableEq α]

def Avoid (p q : Row α) : Prop := (p ∩ q).card ≤ 2

def Touch (p q : Row α) : Prop := 3 ≤ (p ∩ q).card

theorem flip {p q : Row α} (h : Avoid p q) : Avoid q p := by
  unfold Avoid
  rw [inter_comm]
  exact h

theorem apart {p q : Row α} (h : Avoid p q) (size : p.card = 4) : p ≠ q := by
  intro heq
  unfold Avoid at h
  rw [← heq, inter_self, size] at h
  omega

def Packing (M : Finset (Row α)) : Prop :=
  ∀ v ∈ M, ∀ w ∈ M, v ≠ w → Avoid v w

def Private (F M : Finset (Row α)) (v p : Row α) : Prop :=
  p ∈ F ∧ p ∉ M ∧ Touch p v ∧ ∀ w ∈ M, w ≠ v → Avoid p w

def Live (T S p : Row α) : Prop := Avoid p T ∧ Avoid p S

def Owner (T S v : Row α) : Prop := Touch T v ∨ Touch S v

/-- At each row, lists are sets of actual four-sets, not just colors.
An ordinary list deletes the entire intersection with the primary target.
A short list deletes two of those points. -/
def SameTip (v A : Row α) (L : Finset (Row α)) (short : Bool) : Prop :=
  ∃ (y : α) (J : Row α), y ∉ v ∧ y ∉ A ∧
    (if short then J ⊆ v ∩ A ∧ J.card = 2 else J = v ∩ A) ∧
    L = J.image (fun j => insert y (v.erase j))

def Book (v T S : Row α) (L : Finset (Row α)) : Prop :=
  ∃ (H : Row α) (e f : α), H ⊆ v ∧ H.card = 3 ∧ e ∉ v ∧ f ∉ v ∧ e ≠ f ∧
    ¬ H ⊆ T ∧ ¬ H ⊆ S ∧ L = {insert e H, insert f H} ∧ ∃ q ∈ L, Live T S q

def Menu (T S v : Row α) (L : Finset (Row α)) (aux : Prop) : Prop :=
  let A := if 3 ≤ (T ∩ v).card then T else S
  SameTip v A L false ∨ (aux ∧
    ((SameTip v A L true ∧ (Touch T v → Touch S v → ∃ q ∈ L, Live T S q)) ∨
     Book v T S L))

/-- The finite lemma is conditional on the fixed pair of targets.
This definition makes no assumptions about contacts across different components. -/
def SelectionLemma (U T S : Row α) : Prop :=
  ∀ (C : Finset (Row α)) (L : Row α → Finset (Row α)) (aux : Row α → Prop),
    Packing C →
    (∀ v ∈ C, v.card = 4 ∧ Avoid v U ∧ Owner T S v) →
    (∀ v ∈ C, ∀ w ∈ C, aux v → aux w → v = w) →
    (∀ v ∈ C, Menu T S v (L v) (aux v)) →
    (∀ v ∈ C, ∀ p ∈ L v, p.card = 4 ∧ Avoid p U ∧
      ∀ w ∈ C, w ≠ v → Avoid p w) →
    ∃ r : Row α → Row α, (∀ v ∈ C, r v ∈ L v ∧ Live T S (r v)) ∧
      ∀ v ∈ C, ∀ w ∈ C, v ≠ w → Avoid (r v) (r w)

/-- Two distinct owners meet in precisely two points. -/
theorem two {u v t : Row α} (size : t.card = 4) (hu : Touch t u) (hv : Touch t v)
    (sep : Avoid v u) : (u ∩ v).card = 2 := by
  have hs : (t ∩ u) ∪ (t ∩ v) ⊆ t :=
    union_subset inter_subset_left inter_subset_left
  have hi : (t ∩ u) ∩ (t ∩ v) ⊆ u ∩ v :=
    inter_subset_inter inter_subset_right inter_subset_right
  have hun := card_le_card hs
  have hin := card_le_card hi
  have h := card_union_add_card_inter (t ∩ u) (t ∩ v)
  have he := flip sep
  unfold Touch at hu hv
  unfold Avoid at he
  omega

/-- Condition A in terms of component labels. One may give each connected
component a distinct label. The implication for different labels only concerns
private members, and is required on the full candidate graph. -/
def ConditionA (F M W : Finset (Row α)) (U : Row α)
    (aux : Row α → Prop) (lab : Row α → ℕ) : Prop :=
  ∀ v ∈ M \ W, (U ∩ v).card = 2 → ∀ w ∈ M \ W, (U ∩ w).card = 2 →
    (lab v = lab w → aux v → aux w → v = w) ∧
    (lab v ≠ lab w → ∀ p q, Private F M v p → Private F M w q → Avoid p q)

theorem glue {F M W : Finset (Row α)} {U T S : Row α}
    (size : ∀ p ∈ F, p.card = 4) (sub : M ⊆ F) (pack : Packing M)
    (hu : U ∈ M) (ht : T ∈ F) (hs : S ∈ F)
    (tu : Touch T U) (su : Touch S U) (ts : Avoid T S)
    (uniqueW : ∀ v ∈ M, v ≠ U → Owner T S v → v ∉ W)
    (aux : Row α → Prop) (lab : Row α → ℕ) (cond : ConditionA F M W U aux lab)
    (L : Row α → Finset (Row α))
    (available : ∀ v ∈ M \ W, Owner T S v → Menu T S v (L v) (aux v) ∧
      ∀ p ∈ L v, Private F M v p)
    (lemmaThree : SelectionLemma U T S) :
    ∃ R : Finset (Row α), R ⊆ F ∧ Packing R ∧ R.card = M.card + 1 := by
  classical
  let J := M.erase U
  let O := J.filter (Owner T S)
  have data (v : Row α) (hv : v ∈ O) :
      v ∈ M \ W ∧ v ≠ U ∧ Owner T S v ∧ (U ∩ v).card = 2 := by
    obtain ⟨hj, ho⟩ := mem_filter.mp hv
    obtain ⟨hne, hm⟩ := mem_erase.mp hj
    refine ⟨mem_sdiff.mpr ⟨hm, uniqueW v hm hne ho⟩, hne, ho, ?_⟩
    rcases ho with h | h
    · exact two (size _ ht) tu h (pack _ hm _ hu hne)
    · exact two (size _ hs) su h (pack _ hm _ hu hne)
  have avail (v : Row α) (hv : v ∈ O) := available v (data v hv).1 (data v hv).2.2.1
  let C := fun k : ℕ => O.filter (fun v => lab v = k)
  have selected (k : ℕ) : ∃ r : Row α → Row α,
      (∀ v ∈ C k, r v ∈ L v ∧ Live T S (r v)) ∧
      ∀ v ∈ C k, ∀ w ∈ C k, v ≠ w → Avoid (r v) (r w) := by
    have mem (v) (hv : v ∈ C k) : v ∈ O := (mem_filter.mp hv).1
    have m (v) (hv : v ∈ C k) := mem_sdiff.mp (data v (mem v hv)).1
    apply lemmaThree (C k) L aux
    · exact fun v hv w hw => pack v (m v hv).1 w (m w hw).1
    · intro v hv
      have h := data v (mem v hv)
      exact ⟨size _ (sub (m v hv).1), pack _ (m v hv).1 U hu h.2.1, h.2.2.1⟩
    · intro v hv w hw
      have a := data v (mem v hv)
      have b := data w (mem w hw)
      exact (cond _ a.1 a.2.2.2 _ b.1 b.2.2.2).1
        ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
    · exact fun v hv => (avail v (mem v hv)).1
    · intro v hv p hp
      have a := (avail v (mem v hv)).2 p hp
      exact ⟨size _ a.1, a.2.2.2 U hu (data v (mem v hv)).2.1.symm,
        fun w hw => a.2.2.2 w (m w hw).1⟩
  choose r hr sep using selected
  let fill := fun v => if v ∈ O then r (lab v) v else v
  have inC (v) (hv : v ∈ O) : v ∈ C (lab v) := mem_filter.mpr ⟨hv, rfl⟩
  have good (v) (hv : v ∈ O) : Private F M v (fill v) ∧ Live T S (fill v) := by
    simp only [fill, ite_eq_left hv]
    have a := hr (lab v) v (inC v hv)
    exact ⟨(avail v hv).2 _ a.1, a.2⟩
  have doneRows (v) (hv : v ∈ J) : fill v ∈ F ∧ Live T S (fill v) := by
    by_cases h : v ∈ O
    · exact ⟨(good v h).1.1, (good v h).2⟩
    have hn : ¬ Owner T S v := fun ho => h (mem_filter.mpr ⟨hv, ho⟩)
    simp only [fill, ite_eq_right h]
    refine ⟨sub (mem_erase.mp hv).2, ?_⟩
    unfold Live Avoid
    unfold Owner Touch at hn
    rw [inter_comm v T, inter_comm v S]
    omega
  have separate (v) (hv : v ∈ J) (w) (hw : w ∈ J) (hne : v ≠ w) :
      Avoid (fill v) (fill w) := by
    by_cases a : v ∈ O
    · by_cases b : w ∈ O
      · by_cases h : lab v = lab w
        · simp only [fill, ite_eq_left a, ite_eq_left b, ← h]
          exact sep _ v (inC v a) w (mem_filter.mpr ⟨b, h.symm⟩) hne
        have va := data v a
        have wb := data w b
        exact (cond _ va.1 va.2.2.2 _ wb.1 wb.2.2.2).2 h _ _ (good v a).1 (good w b).1
      simp only [fill, ite_eq_right b]
      exact (good v a).1.2.2.2 w (mem_erase.mp hw).2 hne.symm
    simp only [fill, ite_eq_right a]
    by_cases b : w ∈ O
    · exact flip ((good w b).1.2.2.2 v (mem_erase.mp hv).2 hne)
    simp only [ite_eq_right b]
    exact pack v (mem_erase.mp hv).2 w (mem_erase.mp hw).2 hne
  let R := J.image fill
  have inj : Set.InjOn fill (↑J) := by
    intro v hv w hw heq
    by_contra hn
    exact apart (separate v hv w hw hn) (size _ (doneRows v hv).1) heq
  have liveR (p) (hp : p ∈ R) : p ∈ F ∧ Live T S p := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact doneRows v hv
  have add (A : Finset (Row α)) (p : Row α) (ha : Packing A)
      (hp : ∀ q ∈ A, Avoid q p) : Packing (insert p A) := by
    intro v hv w hw hne
    rcases mem_insert.mp hv with rfl | a <;> rcases mem_insert.mp hw with rfl | b
    · exact False.elim (hne rfl)
    · exact flip (hp w b)
    · exact hp v a
    · exact ha v a w b hne
  have pr : Packing R := by
    intro p hp q hq hne
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hq
    exact separate v hv w hw (fun h => hne (congrArg fill h))
  have ls : ∀ q ∈ R, Avoid q S := fun q hq => (liveR q hq).2.2
  have lt : ∀ q ∈ insert S R, Avoid q T := by
    intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact flip ts
    · exact (liveR q h).2.1
  have ns : S ∉ R := fun h => apart (ls S h) (size _ hs) rfl
  have nt : T ∉ insert S R := fun h => apart (lt T h) (size _ ht) rfl
  refine ⟨insert T (insert S R), insert_subset ht (insert_subset hs ?_),
    add _ _ (add _ _ pr ls) lt, ?_⟩
  · exact fun p hp => (liveR p hp).1
  rw [card_insert_of_notMem nt, card_insert_of_notMem ns]
  have hR : R.card = J.card := card_image_iff.mpr inj
  have hJ : J.card = M.card - 1 := card_erase_of_mem hu
  have hm := card_pos.mpr ⟨U, hu⟩
  omega

/-- If either of two unpaid deletions is used, all points of U apart from
the missing point survive. -/
theorem deletion {U T : Row α} {a b : α} (size : U.card = 4) (hit : Touch T U)
    (miss : ¬ U ⊆ T)
    (paid : ∀ c ∈ U, c ≠ a → c ≠ b → ¬ U.erase c ⊆ T) :
    (a ∉ T ∧ U.erase a ⊆ T) ∨ (b ∉ T ∧ U.erase b ⊆ T) := by
  obtain ⟨p, hp, hn⟩ := not_subset.mp miss
  have one : (U \ T).card ≤ 1 := by
    have hc := card_sdiff_add_card_inter U T
    unfold Touch at hit
    rw [inter_comm] at hit
    omega
  have hsub : U.erase p ⊆ T := by
    intro w hw
    by_contra he
    obtain ⟨hwp, hwu⟩ := mem_erase.mp hw
    exact hwp (card_le_one.mp one _ (mem_sdiff.mpr ⟨hwu, he⟩) _ (mem_sdiff.mpr ⟨hp, hn⟩))
  by_cases ha : p = a
  · subst p
    exact Or.inl ⟨hn, hsub⟩
  by_cases hb : p = b
  · subst p
    exact Or.inr ⟨hn, hsub⟩
  exact False.elim (paid p hp ha hb hsub)

/-- Two remaining deletion classes force a common tip. -/
theorem lastFace {U : Row α} {a b : α} {R : Finset (Row α)} (size : U.card = 4)
    (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (rows : ∀ p ∈ R, p.card = 4 ∧ Touch p U ∧ ¬ U ⊆ p)
    (paid : ∀ p ∈ R, ∀ c ∈ U, c ≠ a → c ≠ b → ¬ U.erase c ⊆ p)
    (contacts : ∀ p ∈ R, ∀ q ∈ R, Touch p q) :
    ∃ H : Row α, H.card = 3 ∧ ∀ p ∈ R, H ⊆ p := by
  classical
  by_cases h : ∀ p ∈ R, U.erase a ⊆ p
  · exact ⟨U.erase a, by rw [card_erase_of_mem ha, size], h⟩
  by_cases k : ∀ p ∈ R, U.erase b ⊆ p
  · exact ⟨U.erase b, by rw [card_erase_of_mem hb, size], k⟩
  have split (p) (hp : p ∈ R) := deletion size (rows p hp).2.1 (rows p hp).2.2 (paid p hp)
  simp only [not_forall] at h k
  obtain ⟨Y, hy, nay⟩ := h
  obtain ⟨X, hx, nbx⟩ := k
  have hX := (split X hx).resolve_right (fun t => nbx t.2)
  have hY := (split Y hy).resolve_left (fun t => nay t.2)
  let K := (U.erase a).erase b
  have hc : K.card = 2 := by
    have hm : b ∈ U.erase a := mem_erase.mpr ⟨ne.symm, hb⟩
    rw [show K = (U.erase a).erase b from rfl, card_erase_of_mem hm, card_erase_of_mem ha, size]
  have outside (p q : Row α) (hp : p ∈ R) (hq : q ∈ R) (pa : a ∉ p) (qb : b ∉ q) :
      ∃ z, z ∈ p ∧ z ∈ q ∧ z ∉ U := by
    have ns : ¬ p ∩ q ⊆ K := by
      intro hh
      have h1 := card_le_card hh
      have h2 := contacts p hp q hq
      unfold Touch at h2
      omega
    obtain ⟨z, hz, hn⟩ := not_subset.mp ns
    obtain ⟨zp, zq⟩ := mem_inter.mp hz
    refine ⟨z, zp, zq, fun zu => hn (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, zu⟩⟩)⟩
    · exact fun hz => qb (hz ▸ zq)
    · exact fun hz => pa (hz ▸ zp)
  obtain ⟨z, zx, zy, zu⟩ := outside X Y hx hy hX.1 hY.1
  have tip (p) (hp : p ∈ R) (hz : z ∈ p) (w) (hw : w ∈ p) (wu : w ∉ U) : z = w := by
    have one : (p \ U).card ≤ 1 := by
      have h1 := card_sdiff_add_card_inter p U
      have h2 := (rows p hp).1
      have h3 := (rows p hp).2.1
      unfold Touch at h3
      omega
    exact card_le_one.mp one _ (mem_sdiff.mpr ⟨hz, zu⟩) _ (mem_sdiff.mpr ⟨hw, wu⟩)
  have nz : z ∉ K := fun hz => zu (mem_erase.mp (mem_erase.mp hz).2).2
  refine ⟨insert z K, by rw [card_insert_of_notMem nz, hc], ?_⟩
  intro p hp
  rcases split p hp with hpa | hpb
  · obtain ⟨w, wp, wy, wu⟩ := outside p Y hp hy hpa.1 hY.1
    rw [tip Y hy zy w wy wu]
    exact insert_subset wp ((erase_subset _ _).trans hpa.2)
  · obtain ⟨w, wx, wp, wu⟩ := outside X p hx hp hX.1 hpb.1
    rw [tip X hx zx w wx wu]
    exact insert_subset wp (fun _ hv => hpb.2 (mem_erase.mpr
      ⟨(mem_erase.mp hv).1, (mem_erase.mp (mem_erase.mp hv).2).2⟩))

/-- The final local implication. R consists of the residual rows at U.
Input Lemma 3 and the lists supplied by §9 for each hypothetical avoiding pair.
The cover then needs at most one more face at U. -/
theorem oneMore {F M W R : Finset (Row α)} {U : Row α} {a b : α}
    (size : ∀ p ∈ F, p.card = 4) (sub : M ⊆ F) (pack : Packing M)
    (maximal : ∀ K ⊆ F, Packing K → K.card ≤ M.card)
    (hu : U ∈ M) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (rows : ∀ p ∈ R, p ∈ F ∧ p ∉ M ∧ Touch p U ∧
      ∀ v ∈ M, v ≠ U → Touch p v → v ∉ W)
    (paid : ∀ p ∈ R, ∀ c ∈ U, c ≠ a → c ≠ b → ¬ U.erase c ⊆ p)
    (aux : Row α → Prop) (lab : Row α → ℕ) (cond : ConditionA F M W U aux lab)
    (available : ∀ T ∈ R, ∀ S ∈ R, Avoid T S →
      ∃ L : Row α → Finset (Row α), ∀ v ∈ M \ W, Owner T S v →
      Menu T S v (L v) (aux v) ∧ ∀ p ∈ L v, Private F M v p)
    (lemmaThree : ∀ T ∈ R, ∀ S ∈ R, Avoid T S → SelectionLemma U T S) :
    ∃ H : Row α, H.card = 3 ∧ ∀ p ∈ R, H ⊆ p := by
  apply lastFace (size _ (sub hu)) ha hb ne _ paid
  · intro T ht S hs
    by_contra hn
    have hts : Avoid T S := by unfold Avoid; unfold Touch at hn; omega
    obtain ⟨L, hl⟩ := available T ht S hs hts
    have t := rows T ht
    have s := rows S hs
    have uniq : ∀ v ∈ M, v ≠ U → Owner T S v → v ∉ W :=
      fun v hv hne h => h.elim (t.2.2.2 v hv hne) (s.2.2.2 v hv hne)
    obtain ⟨K, hk, pk, ck⟩ := glue size sub pack hu t.1 s.1 t.2.2.1 s.2.2.1 hts uniq
      aux lab cond L hl (lemmaThree T ht S hs hts)
    have hle := maximal K hk pk
    omega
  · intro p hp
    have t := rows p hp
    refine ⟨size _ t.1, t.2.2.1, fun h => ?_⟩
    have he := eq_of_subset_of_card_le h (by rw [size _ t.1, size _ (sub hu)])
    exact t.2.1 (he ▸ hu)

#print axioms glue
#print axioms lastFace
#print axioms oneMore
end TwoInsertions
