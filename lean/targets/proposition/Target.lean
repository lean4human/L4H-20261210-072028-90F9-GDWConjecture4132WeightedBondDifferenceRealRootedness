import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic

open Finset

structure GDW4132.WeightedPartition (V : Type*) [Fintype V] [DecidableEq V] where
  partition : Finpartition (univ : Finset V)
  weight : Finset V -> Fin (Fintype.card V + 1)
  weight_lt_card : ∀ block ∈ partition.parts, (weight block : Nat) < block.card
  weight_eq_zero : ∀ block ∉ partition.parts, weight block = 0

noncomputable instance GDW4132.weightedPartitionDecidableEq
    (V : Type*) [Fintype V] [DecidableEq V] : DecidableEq (GDW4132.WeightedPartition V) :=
  (show Function.Injective (fun P : GDW4132.WeightedPartition V => (P.partition, P.weight)) from by
    rintro ⟨P, weightP, boundP, zeroP⟩ ⟨Q, weightQ, boundQ, zeroQ⟩ h
    change (P, weightP) = (Q, weightQ) at h
    cases h
    rfl).decidableEq

noncomputable instance GDW4132.weightedPartitionFintype
    (V : Type*) [Fintype V] [DecidableEq V] : Fintype (GDW4132.WeightedPartition V) := by
  classical
  refine Fintype.ofInjective (fun P => (P.partition, P.weight)) ?_
  rintro ⟨P, weightP, boundP, zeroP⟩ ⟨Q, weightQ, boundQ, zeroQ⟩ h
  change (P, weightP) = (Q, weightQ) at h
  cases h
  rfl

noncomputable def GDW4132.children {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (upper : Finset V) : Finset P.parts :=
  P.parts.attach.filter fun lower => lower.val ⊆ upper

theorem GDW4132.children_self
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (upper : P.parts) :
    GDW4132.children P upper.val = {upper} := by
  ext lower
  simp only [GDW4132.children, mem_filter, mem_attach, true_and, mem_singleton]
  constructor
  · intro hle
    apply Subtype.ext
    exact P.disjoint.eq_of_le lower.property upper.property
      (P.ne_bot lower.property) hle
  · rintro rfl
    exact Subset.rfl

noncomputable def GDW4132.parentBlock
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : Finpartition (univ : Finset V)} (hPQ : P ≤ Q)
    (lower : P.parts) : Q.parts :=
  ⟨(hPQ lower.property).choose, (hPQ lower.property).choose_spec.1⟩

theorem GDW4132.parentBlock_eq_of_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : Finpartition (univ : Finset V)} (hPQ : P ≤ Q)
    (lower : P.parts) (upper : Q.parts) (hsub : lower.val ⊆ upper.val) :
    GDW4132.parentBlock hPQ lower = upper := by
  apply Subtype.ext
  by_contra hne
  have hdisjoint := Q.disjoint (GDW4132.parentBlock hPQ lower).property upper.property hne
  obtain ⟨vertex, hvertex⟩ := nonempty_iff_ne_empty.mpr (P.ne_bot lower.property)
  exact Finset.disjoint_left.mp hdisjoint
    ((hPQ lower.property).choose_spec.2 hvertex) (hsub hvertex)

theorem GDW4132.parentBlock_trans
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q R : Finpartition (univ : Finset V)}
    (hPQ : P ≤ Q) (hQR : Q ≤ R) (lower : P.parts) :
    GDW4132.parentBlock hQR (GDW4132.parentBlock hPQ lower) = GDW4132.parentBlock (hPQ.trans hQR) lower := by
  apply Subtype.ext
  by_contra hne
  have hdisjoint := R.disjoint
    (GDW4132.parentBlock hQR (GDW4132.parentBlock hPQ lower)).property
    (GDW4132.parentBlock (hPQ.trans hQR) lower).property hne
  obtain ⟨vertex, hvertex⟩ := nonempty_iff_ne_empty.mpr (P.ne_bot lower.property)
  exact Finset.disjoint_left.mp hdisjoint
    ((hQR (GDW4132.parentBlock hPQ lower).property).choose_spec.2
      ((hPQ lower.property).choose_spec.2 hvertex))
    ((hPQ.trans hQR lower.property).choose_spec.2 hvertex)

theorem GDW4132.parentBlock_mem_children
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q R : Finpartition (univ : Finset V)}
    (hPQ : P ≤ Q) (hQR : Q ≤ R) (upper : R.parts)
    {lower : P.parts} (hlower : lower ∈ GDW4132.children P upper.val) :
    GDW4132.parentBlock hPQ lower ∈ GDW4132.children Q upper.val := by
  simp only [GDW4132.children, mem_filter, mem_attach, true_and] at hlower ⊢
  have hparent : GDW4132.parentBlock (hPQ.trans hQR) lower = upper :=
    GDW4132.parentBlock_eq_of_subset (hPQ.trans hQR) lower upper
      hlower
  rw [← hparent, ← GDW4132.parentBlock_trans hPQ hQR lower]
  exact (hQR (GDW4132.parentBlock hPQ lower).property).choose_spec.2

theorem GDW4132.children_parent_fiber
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q R : Finpartition (univ : Finset V)}
    (hPQ : P ≤ Q) (upper : R.parts) {middle : Q.parts}
    (hmiddle : middle ∈ GDW4132.children Q upper.val) :
    (GDW4132.children P upper.val).filter (fun lower => GDW4132.parentBlock hPQ lower = middle) =
      GDW4132.children P middle.val := by
  ext lower
  simp only [mem_filter, GDW4132.children, mem_attach, true_and]
  simp only [GDW4132.children, mem_filter, mem_attach, true_and] at hmiddle
  constructor
  · rintro ⟨_, heq⟩
    rw [← heq]
    exact (hPQ lower.property).choose_spec.2
  · intro hsub
    exact ⟨hsub.trans hmiddle, GDW4132.parentBlock_eq_of_subset hPQ lower middle hsub⟩

noncomputable def GDW4132.childWeightSum {V : Type*} [Fintype V] [DecidableEq V]
    (P : GDW4132.WeightedPartition V) (upper : Finset V) : Nat :=
  ∑ lower ∈ GDW4132.children P.partition upper, (P.weight lower.val : Nat)

theorem GDW4132.childWeightSum_decompose
    {V : Type*} [Fintype V] [DecidableEq V]
    (P Q : GDW4132.WeightedPartition V) (R : Finpartition (univ : Finset V))
    (hPQ : P.partition ≤ Q.partition) (hQR : Q.partition ≤ R)
    (upper : R.parts) :
    GDW4132.childWeightSum P upper.val =
      ∑ middle ∈ GDW4132.children Q.partition upper.val,
        GDW4132.childWeightSum P middle.val := by
  classical
  let lowerChildren := GDW4132.children P.partition upper.val
  let middleChildren := GDW4132.children Q.partition upper.val
  have hmaps : Set.MapsTo (GDW4132.parentBlock hPQ)
      (lowerChildren : Set P.partition.parts)
      (middleChildren : Set Q.partition.parts) :=
    fun lower hlower => GDW4132.parentBlock_mem_children hPQ hQR upper hlower
  symm
  calc
    ∑ middle ∈ middleChildren, GDW4132.childWeightSum P middle.val =
        ∑ middle ∈ middleChildren,
          ∑ lower ∈ lowerChildren with GDW4132.parentBlock hPQ lower = middle,
            (P.weight lower.val : Nat) := by
      apply Finset.sum_congr rfl
      intro middle hmiddle
      rw [GDW4132.children_parent_fiber hPQ upper hmiddle]
      rfl
    _ = ∑ lower ∈ lowerChildren, (P.weight lower.val : Nat) :=
      Finset.sum_fiberwise_of_maps_to hmaps _
    _ = GDW4132.childWeightSum P upper.val := rfl

theorem GDW4132.children_card_decompose
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q R : Finpartition (univ : Finset V)}
    (hPQ : P ≤ Q) (hQR : Q ≤ R) (upper : R.parts) :
    (GDW4132.children P upper.val).card =
      ∑ middle ∈ GDW4132.children Q upper.val, (GDW4132.children P middle.val).card := by
  classical
  let lowerChildren := GDW4132.children P upper.val
  let middleChildren := GDW4132.children Q upper.val
  have hmaps : Set.MapsTo (GDW4132.parentBlock hPQ)
      (lowerChildren : Set P.parts) (middleChildren : Set Q.parts) :=
    fun lower hlower => GDW4132.parentBlock_mem_children hPQ hQR upper hlower
  calc
    lowerChildren.card =
        ∑ middle ∈ middleChildren,
          (lowerChildren.filter (fun lower => GDW4132.parentBlock hPQ lower = middle)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ middle ∈ middleChildren, (GDW4132.children P middle.val).card := by
      apply Finset.sum_congr rfl
      intro middle hmiddle
      rw [GDW4132.children_parent_fiber hPQ upper hmiddle]

noncomputable def GDW4132.WeightedRefines {V : Type*} [Fintype V] [DecidableEq V]
    (P Q : GDW4132.WeightedPartition V) : Prop :=
  P.partition ≤ Q.partition ∧
    ∀ upper : Q.partition.parts,
      ∃ d : Nat, d < (GDW4132.children P.partition upper.val).card ∧
        (Q.weight upper.val : Nat) = GDW4132.childWeightSum P upper.val + d

theorem GDW4132.weightedRefines_refl
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : GDW4132.WeightedPartition V) : GDW4132.WeightedRefines P P := by
  refine ⟨le_rfl, fun upper => ⟨0, ?_, ?_⟩⟩
  · simp [GDW4132.children_self]
  · simp [GDW4132.childWeightSum, GDW4132.children_self]

theorem GDW4132.weightedRefines_antisymm
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : GDW4132.WeightedPartition V}
    (hPQ : GDW4132.WeightedRefines P Q) (hQP : GDW4132.WeightedRefines Q P) : P = Q := by
  have hpartition : P.partition = Q.partition := le_antisymm hPQ.1 hQP.1
  have hweight : P.weight = Q.weight := by
    funext block
    by_cases hblock : block ∈ P.partition.parts
    · have hblockQ : block ∈ Q.partition.parts := hpartition ▸ hblock
      rcases hPQ.2 ⟨block, hblockQ⟩ with ⟨d, hd, heq⟩
      have hchildren : GDW4132.children P.partition block = {⟨block, hblock⟩} :=
        GDW4132.children_self P.partition ⟨block, hblock⟩
      have hd0 : d = 0 := by
        rw [hchildren, Finset.card_singleton] at hd
        omega
      apply Fin.ext
      symm
      rw [GDW4132.childWeightSum, hchildren] at heq
      simpa [hd0] using heq
    · have hblockQ : block ∉ Q.partition.parts := by
        simpa [hpartition] using hblock
      rw [P.weight_eq_zero block hblock, Q.weight_eq_zero block hblockQ]
  rcases P with ⟨P, weightP, boundP, zeroP⟩
  rcases Q with ⟨Q, weightQ, boundQ, zeroQ⟩
  simp only at hpartition hweight
  cases hpartition
  cases hweight
  rfl

theorem GDW4132.weightedRefines_trans
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q R : GDW4132.WeightedPartition V}
    (hPQ : GDW4132.WeightedRefines P Q) (hQR : GDW4132.WeightedRefines Q R) :
    GDW4132.WeightedRefines P R := by
  refine ⟨hPQ.1.trans hQR.1, ?_⟩
  intro upper
  choose delta hdelta hweight using hPQ.2
  rcases hQR.2 upper with ⟨outerDelta, houterDelta, houterWeight⟩
  let middleChildren := GDW4132.children Q.partition upper.val
  let totalDelta := (∑ middle ∈ middleChildren, delta middle) + outerDelta
  refine ⟨totalDelta, ?_, ?_⟩
  · have hsum :
        (∑ middle ∈ middleChildren, delta middle) + middleChildren.card ≤
          ∑ middle ∈ middleChildren, (GDW4132.children P.partition middle.val).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun middle _ => Nat.succ_le_of_lt (hdelta middle)
    have hcard := GDW4132.children_card_decompose hPQ.1 hQR.1 upper
    have htotalBound :
        (∑ middle ∈ middleChildren, delta middle) + middleChildren.card ≤
          (GDW4132.children P.partition upper.val).card := by
      rw [hcard]
      exact hsum
    dsimp only [totalDelta]
    exact (Nat.add_lt_add_left houterDelta _).trans_le htotalBound
  · calc
      (R.weight upper.val : Nat) = GDW4132.childWeightSum Q upper.val + outerDelta :=
        houterWeight
      _ = (∑ middle ∈ middleChildren,
            (GDW4132.childWeightSum P middle.val + delta middle)) + outerDelta := by
        dsimp only [middleChildren]
        apply congrArg (fun n => n + outerDelta)
        apply Finset.sum_congr rfl
        intro middle _
        exact hweight middle
      _ = GDW4132.childWeightSum P upper.val + totalDelta := by
        rw [Finset.sum_add_distrib,
          ← GDW4132.childWeightSum_decompose P Q R.partition hPQ.1 hQR.1 upper]
        simp only [totalDelta, middleChildren, Nat.add_assoc]

noncomputable instance GDW4132.weightedPartitionLE
    {V : Type*} [Fintype V] [DecidableEq V] : LE (GDW4132.WeightedPartition V) :=
  ⟨GDW4132.WeightedRefines⟩

noncomputable instance GDW4132.weightedPartitionPartialOrder
    {V : Type*} [Fintype V] [DecidableEq V] : PartialOrder (GDW4132.WeightedPartition V) where
  le_refl := GDW4132.weightedRefines_refl
  le_trans _ _ _ := GDW4132.weightedRefines_trans
  le_antisymm _ _ := GDW4132.weightedRefines_antisymm

noncomputable def GDW4132.weightedBottom
    (V : Type*) [Fintype V] [DecidableEq V] : GDW4132.WeightedPartition V where
  partition := ⊥
  weight := fun _ => 0
  weight_lt_card := by
    intro block hblock
    rw [Finpartition.mem_bot_iff] at hblock
    obtain ⟨vertex, _, rfl⟩ := hblock
    simp
  weight_eq_zero := by simp

theorem GDW4132.children_bot_card
    {V : Type*} [Fintype V] [DecidableEq V] (upper : Finset V) :
    (GDW4132.children (⊥ : Finpartition (univ : Finset V)) upper).card = upper.card := by
  classical
  symm
  apply Finset.card_bij
    (fun vertex _ =>
      (⟨{vertex}, Finpartition.mem_bot_iff.mpr ⟨vertex, mem_univ _, rfl⟩⟩ :
        (⊥ : Finpartition (univ : Finset V)).parts))
  · intro vertex hvertex
    simp only [GDW4132.children, mem_filter, mem_attach, true_and]
    simpa using hvertex
  · intro left _ right _ heq
    have hsets := congrArg Subtype.val heq
    simpa using hsets
  · intro block hblock
    obtain ⟨vertex, _, hsingleton⟩ :=
      Finpartition.mem_bot_iff.mp block.property
    have hvertex : vertex ∈ upper := by
      simp only [GDW4132.children, mem_filter, mem_attach, true_and] at hblock
      have hsubset := hblock
      exact hsubset (hsingleton ▸ mem_singleton_self vertex)
    refine ⟨vertex, hvertex, ?_⟩
    apply Subtype.ext
    exact hsingleton

theorem GDW4132.weightedBottom_le
    {V : Type*} [Fintype V] [DecidableEq V] (P : GDW4132.WeightedPartition V) :
    GDW4132.WeightedRefines (GDW4132.weightedBottom V) P := by
  refine ⟨bot_le, ?_⟩
  intro upper
  refine ⟨P.weight upper.val, ?_, ?_⟩
  · change (P.weight upper.val : Nat) <
      (GDW4132.children (⊥ : Finpartition (univ : Finset V)) upper.val).card
    rw [GDW4132.children_bot_card]
    exact P.weight_lt_card upper.val upper.property
  · simp [GDW4132.childWeightSum, GDW4132.weightedBottom]

noncomputable instance GDW4132.weightedPartitionOrderBot
    {V : Type*} [Fintype V] [DecidableEq V] : OrderBot (GDW4132.WeightedPartition V) where
  bot := GDW4132.weightedBottom V
  bot_le := GDW4132.weightedBottom_le

noncomputable instance GDW4132.weightedPartitionLocallyFiniteOrder
    {V : Type*} [Fintype V] [DecidableEq V] : LocallyFiniteOrder (GDW4132.WeightedPartition V) := by
  classical
  exact Fintype.toLocallyFiniteOrder

noncomputable def GDW4132.ConnectedWeightedPartition
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :=
  {P : GDW4132.WeightedPartition V //
    ∀ block ∈ P.partition.parts, (G.induce (block : Set V)).Connected}

noncomputable instance GDW4132.connectedWeightedPartitionDecidableEq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (GDW4132.ConnectedWeightedPartition G) :=
  Subtype.instDecidableEq

noncomputable instance GDW4132.connectedWeightedPartitionFintype
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Fintype (GDW4132.ConnectedWeightedPartition G) := by
  classical
  unfold GDW4132.ConnectedWeightedPartition
  infer_instance

noncomputable instance GDW4132.connectedWeightedPartitionPartialOrder
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    PartialOrder (GDW4132.ConnectedWeightedPartition G) := by
  unfold GDW4132.ConnectedWeightedPartition
  infer_instance

noncomputable instance GDW4132.connectedWeightedPartitionLocallyFiniteOrder
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    LocallyFiniteOrder (GDW4132.ConnectedWeightedPartition G) := by
  classical
  exact Fintype.toLocallyFiniteOrder

noncomputable def GDW4132.connectedWeightedBottom
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    GDW4132.ConnectedWeightedPartition G := by
  refine ⟨(GDW4132.weightedBottom V : GDW4132.WeightedPartition V), ?_⟩
  intro block hblock
  change block ∈ (⊥ : Finpartition (univ : Finset V)).parts at hblock
  rw [Finpartition.mem_bot_iff] at hblock
  obtain ⟨vertex, _, rfl⟩ := hblock
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨vertex, by simp⟩⟩
  intro left right
  have heq : left = right := Subtype.ext (by
    have hleft : left.val = vertex := by simpa using left.property
    have hright : right.val = vertex := by simpa using right.property
    exact hleft.trans hright.symm)
  subst right
  exact SimpleGraph.Reachable.rfl

noncomputable instance GDW4132.connectedWeightedPartitionOrderBot
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    OrderBot (GDW4132.ConnectedWeightedPartition G) where
  bot := GDW4132.connectedWeightedBottom G
  bot_le P := GDW4132.weightedBottom_le P.val

noncomputable def GDW4132.totalBlockWeight
    {V : Type*} [Fintype V] [DecidableEq V] (P : GDW4132.WeightedPartition V) : Nat :=
  ∑ block ∈ P.partition.parts, (P.weight block : Nat)

noncomputable def GDW4132.sourceMobiusPolynomial
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Polynomial ℝ := by
  classical
  exact ∑ P ∈ (Finset.univ.filter (IsMax : GDW4132.ConnectedWeightedPartition G → Prop)),
    Polynomial.C (((IncidenceAlgebra.mu ℤ) (⊥ : GDW4132.ConnectedWeightedPartition G) P : ℤ) : ℝ) *
      Polynomial.X ^ GDW4132.totalBlockWeight P.val


def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V),
    H ≤ G → Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent →
      Polynomial.Splits
        ((-1 : Polynomial ℝ) ^
            (Fintype.card V - Nat.card G.ConnectedComponent) *
          (GDW4132.sourceMobiusPolynomial G - GDW4132.sourceMobiusPolynomial H))
