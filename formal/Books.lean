import Glue

/-!
The joint bound in §9, including the two-tip purchase from §4.
The union of lost tips is counted as a set, even if a single target
touches more than one page. No assumption that the two targets avoid
each other is needed for these local implications.
-/
namespace TwoInsertions
open Finset

variable {α : Type*} [DecidableEq α]

/-- U and V are the active row and the book row. The book has base H
and tips Z. Both targets meet U, at least one meets V, and neither
contains the already purchased base. Only privacy against U is used. -/
structure BookData (U V H T S Z : Row α) : Prop where
  sizeU : U.card = 4
  sizeV : V.card = 4
  sizeT : T.card = 4
  sizeS : S.card = 4
  base : H ⊆ V
  three : H.card = 3
  sep : Avoid V U
  tu : Touch T U
  su : Touch S U
  own : Owner T S V
  notT : ¬ H ⊆ T
  notS : ¬ H ⊆ S
  tips : ∀ e ∈ Z, e ∉ V ∧ Avoid U (insert e H)

/-- The excluded tips are defined by the actual two intersection tests. -/
def lost (H T S Z : Row α) : Row α :=
  Z.filter (fun e => 3 ≤ (T ∩ insert e H).card ∨ 3 ≤ (S ∩ insert e H).card)

/-- Specialize the two-tip purchase to the possible forbidden pair coming
from U. Any other member of the packing can only trigger more payments. -/
def PaidPairs (U V H T S Z : Row α) : Prop :=
  ∀ P : Row α, P ⊆ H → P.card = 2 → (V \ P) ∪ Z = U →
    ∀ b ∈ P, ¬ V.erase b ⊆ T ∧ ¬ V.erase b ⊆ S

namespace BookData
variable {U V H T S Z : Row α}

private theorem diffSmall {A B : Row α} (size : A.card = 4) (hit : Touch A B) :
    (A \ B).card ≤ 1 := by
  have hc := card_sdiff_add_card_inter A B
  unfold Touch at hit
  omega

private theorem lostPoint {R : Row α} {e : α} (size : H.card = 3) (miss : ¬ H ⊆ R)
    (hit : 3 ≤ (R ∩ insert e H).card) : e ∈ R ∧ 2 ≤ (H ∩ R).card := by
  constructor
  · by_contra hn
    have hs : R ∩ insert e H ⊆ H := by
      intro a ha
      obtain ⟨hr, he⟩ := mem_inter.mp ha
      rcases mem_insert.mp he with rfl | hh
      · exact False.elim (hn hr)
      exact hh
    have eq := eq_of_subset_of_card_le hs (size.le.trans hit)
    exact miss (eq ▸ (inter_subset_left : R ∩ insert e H ⊆ R))
  · have hs : R ∩ insert e H ⊆ insert e (H ∩ R) := by
      intro a ha
      obtain ⟨hr, he⟩ := mem_inter.mp ha
      rcases mem_insert.mp he with rfl | hh
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_inter.mpr ⟨hh, hr⟩)
    have hc := (card_le_card hs).trans (card_insert_le _ _)
    omega

private theorem jointSubset {R : Row α} (size : R.card = 4) (a : Touch R U)
    (b : Touch R V) (sep : Avoid V U) : R ⊆ U ∪ V := by
  have hs : (R ∩ V) ∪ (R ∩ U) ⊆ R := union_subset inter_subset_left inter_subset_left
  have hi : (R ∩ V) ∩ (R ∩ U) ⊆ V ∩ U :=
    inter_subset_inter inter_subset_right inter_subset_right
  have hc := card_le_card hi
  have hu := card_union_add_card_inter (R ∩ V) (R ∩ U)
  unfold Touch at a b
  unfold Avoid at sep
  have he := eq_of_subset_of_card_le hs (by omega)
  intro x hx
  have hm : x ∈ (R ∩ V) ∪ (R ∩ U) := he.symm ▸ hx
  rcases mem_union.mp hm with hv | hu'
  · exact mem_union_right _ (mem_inter.mp hv).2
  exact mem_union_left _ (mem_inter.mp hu').2

private theorem fromU {R : Row α} {e : α} (size : R.card = 4) (a : Touch R U)
    (thin : (H ∩ U).card ≤ 1) (he : e ∉ H) (hr : e ∈ R)
    (h2 : 2 ≤ (H ∩ R).card) : e ∈ U := by
  by_contra hn
  have one := diffSmall size a
  have hs : H ∩ R ⊆ H ∩ U := by
    intro w hw
    obtain ⟨wh, wr⟩ := mem_inter.mp hw
    refine mem_inter.mpr ⟨wh, ?_⟩
    by_contra wu
    have eq := card_le_one.mp one _ (mem_sdiff.mpr ⟨wr, wu⟩) _ (mem_sdiff.mpr ⟨hr, hn⟩)
    exact he (eq ▸ wh)
  have hc := card_le_card hs
  omega

theorem gaps (d : BookData U V H T S Z) : (U \ V).card = 2 ∧ (V \ U).card = 2 := by
  have hu := card_sdiff_add_card_inter U V
  have hv := card_sdiff_add_card_inter V U
  have hi : (U ∩ V).card = 2 := d.own.elim
    (fun h => two d.sizeT d.tu h d.sep) (fun h => two d.sizeS d.su h d.sep)
  rw [inter_comm V U] at hv
  rw [d.sizeU] at hu
  rw [d.sizeV] at hv
  omega

/-- Either there is at most one loss, or the only possible losses lie
in U minus V and both points of V minus U lie in the base. -/
theorem shape (d : BookData U V H T S Z) :
    (lost H T S Z).card ≤ 1 ∨ (lost H T S Z ⊆ U \ V ∧ V \ U ⊆ H) := by
  by_cases hh : ∃ a ∈ Z, a ∈ U
  · right
    obtain ⟨a, haz, hau⟩ := hh
    have na : a ∉ H ∩ U := fun h => (d.tips a haz).1 (d.base (mem_inter.mp h).1)
    have hl : insert a (H ∩ U) ⊆ U ∩ insert a H := by
      intro w hw
      rcases mem_insert.mp hw with rfl | h
      · exact mem_inter.mpr ⟨hau, mem_insert_self _ _⟩
      exact mem_inter.mpr ⟨(mem_inter.mp h).2, mem_insert_of_mem (mem_inter.mp h).1⟩
    have thin : (H ∩ U).card ≤ 1 := by
      have hc := (card_le_card hl).trans (d.tips a haz).2
      rw [card_insert_of_notMem na] at hc
      omega
    constructor
    · intro e he
      obtain ⟨hz, hk⟩ := mem_filter.mp he
      have nv := (d.tips e hz).1
      have nh : e ∉ H := fun h => nv (d.base h)
      refine mem_sdiff.mpr ⟨?_, nv⟩
      rcases hk with ht | hs
      · obtain ⟨hr, h2⟩ := lostPoint d.three d.notT ht
        exact fromU d.sizeT d.tu thin nh hr h2
      obtain ⟨hr, h2⟩ := lostPoint d.three d.notS hs
      exact fromU d.sizeS d.su thin nh hr h2
    · have hsub : H \ U ⊆ V \ U := fun _ h =>
        mem_sdiff.mpr ⟨d.base (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
      have hc := card_sdiff_add_card_inter H U
      rw [d.three] at hc
      have he := eq_of_subset_of_card_le hsub (by rw [d.gaps.2]; omega)
      exact he ▸ (sdiff_subset : H \ U ⊆ H)
  · left
    have outside (e) (hz : e ∈ Z) : e ∉ U := fun h => hh ⟨e, hz, h⟩
    rcases d.own with ht | hs
    · have sub : lost H T S Z ⊆ S \ U := by
        intro e he
        obtain ⟨hz, hk⟩ := mem_filter.mp he
        refine mem_sdiff.mpr ⟨?_, outside e hz⟩
        rcases hk with h | h
        · have hv := jointSubset d.sizeT d.tu ht d.sep (lostPoint d.three d.notT h).1
          exact False.elim ((mem_union.mp hv).elim (outside e hz) (d.tips e hz).1)
        exact (lostPoint d.three d.notS h).1
      exact (card_le_card sub).trans (diffSmall d.sizeS d.su)
    have sub : lost H T S Z ⊆ T \ U := by
      intro e he
      obtain ⟨hz, hk⟩ := mem_filter.mp he
      refine mem_sdiff.mpr ⟨?_, outside e hz⟩
      rcases hk with h | h
      · exact (lostPoint d.three d.notT h).1
      have hv := jointSubset d.sizeS d.su hs d.sep (lostPoint d.three d.notS h).1
      exact False.elim ((mem_union.mp hv).elim (outside e hz) (d.tips e hz).1)
    exact (card_le_card sub).trans (diffSmall d.sizeT d.tu)

/-- The corrected joint bound on the number of excluded tips. -/
theorem atMostTwo (d : BookData U V H T S Z) : (lost H T S Z).card ≤ 2 := by
  rcases d.shape with small | h
  · omega
  exact (card_le_card h.1).trans d.gaps.1.le

private theorem uncoveredImpossible {R : Row α} (d : BookData U V H T S Z)
    (size : R.card = 4) (hitU : Touch R U) (hitV : Touch R V)
    (paid : ∀ b ∈ V \ U, ¬ V.erase b ⊆ R) : False := by
  have hn : ¬ V \ U ⊆ R := by
    intro hs
    have hc : V \ U ⊆ R \ U := fun _ h => mem_sdiff.mpr ⟨hs h, (mem_sdiff.mp h).2⟩
    have h := (card_le_card hc).trans (diffSmall size hitU)
    rw [d.gaps.2] at h
    omega
  obtain ⟨b, hb, br⟩ := not_subset.mp hn
  have rv : Touch V R := by
    unfold Touch
    rw [inter_comm]
    exact hitV
  have one := diffSmall d.sizeV rv
  apply paid b hb
  intro x hx
  by_contra xr
  obtain ⟨hne, hv⟩ := mem_erase.mp hx
  exact hne (card_le_one.mp one _ (mem_sdiff.mpr ⟨hv, xr⟩)
    _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, br⟩))

/-- If the book has at least two tips and the §4 purchases do not hit
either target, there is a page avoiding both. In particular this covers
exactly two tips, for which the cardinal bound alone would be insufficient. -/
theorem livePage (d : BookData U V H T S Z) (count : 2 ≤ Z.card)
    (paid : PaidPairs U V H T S Z) : ∃ e ∈ Z, Live T S (insert e H) := by
  by_contra hn
  have allLost : Z ⊆ lost H T S Z := by
    intro e he
    have h : ¬ Live T S (insert e H) := fun hl => hn ⟨e, he, hl⟩
    unfold Live Avoid at h
    refine mem_filter.mpr ⟨he, ?_⟩
    rw [inter_comm T, inter_comm S]
    omega
  have low := count.trans (card_le_card allLost)
  rcases d.shape with small | h
  · omega
  have eq := eq_of_subset_of_card_le (allLost.trans h.1) (d.gaps.1.le.trans count)
  have old : (V \ (V \ U)) ∪ Z = U := by
    rw [eq]
    ext a
    by_cases av : a ∈ V <;> by_cases au : a ∈ U <;> simp [av, au]
  have pay := paid (V \ U) h.2 d.gaps.2 old
  rcases d.own with ht | hs
  · exact uncoveredImpossible d d.sizeT d.tu ht (fun b hb => (pay b hb).1)
  exact uncoveredImpossible d d.sizeS d.su hs (fun b hb => (pay b hb).2)

/-- A book of three or more tips needs no forbidden-pair hypothesis. -/
theorem largeBook (d : BookData U V H T S Z) (count : 3 ≤ Z.card) :
    ∃ e ∈ Z, Live T S (insert e H) := by
  have hn : ¬ Z ⊆ lost H T S Z := by
    intro hs
    have h := (card_le_card hs).trans d.atMostTwo
    omega
  obtain ⟨e, he, hl⟩ := not_subset.mp hn
  have h : ¬ (3 ≤ (T ∩ insert e H).card ∨ 3 ≤ (S ∩ insert e H).card) :=
    fun ht => hl (mem_filter.mpr ⟨he, ht⟩)
  refine ⟨e, he, ?_⟩
  unfold Live Avoid
  rw [inter_comm _ T, inter_comm _ S]
  omega

/-- This conclusion supplies precisely the two availability clauses in
glue and oneMore for a book. Full privacy of the input pages is inherited. -/
theorem menuExists {F M : Finset (Row α)} (d : BookData U V H T S Z)
    (count : 2 ≤ Z.card) (paid : Z.card = 2 → PaidPairs U V H T S Z)
    {aux : Prop} (ha : aux) (privatePages : ∀ e ∈ Z, Private F M V (insert e H)) :
    ∃ L : Finset (Row α), Menu T S V L aux ∧ ∀ p ∈ L, Private F M V p := by
  have live : ∃ e ∈ Z, Live T S (insert e H) := by
    by_cases h : Z.card = 2
    · exact d.livePage count (paid h)
    exact d.largeBook (by omega)
  obtain ⟨e, he, hl⟩ := live
  have many : ¬ Z ⊆ {e} := by
    intro hs
    have h := card_le_card hs
    rw [card_singleton] at h
    omega
  obtain ⟨f, hf, hn⟩ := not_subset.mp many
  have ne : e ≠ f := fun h => hn (mem_singleton.mpr h.symm)
  refine ⟨{insert e H, insert f H}, Or.inr ⟨ha, Or.inr ?_⟩, ?_⟩
  · exact ⟨H, e, f, d.base, d.three, (d.tips e he).1, (d.tips f hf).1, ne,
      d.notT, d.notS, rfl, insert e H, mem_insert_self _ _, hl⟩
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact privatePages e he
  exact privatePages f hf

#print axioms atMostTwo
#print axioms livePage
#print axioms largeBook
#print axioms menuExists
end BookData
end TwoInsertions
