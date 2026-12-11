-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S0.Certificates.GonzalezDLeonWachsWeightedBondDifferenceRefutation

open Finset
open D5.S0.Certificates.GonzalezDLeonWachsWeightedBondSource

private noncomputable def gdw_orderIso
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    GDW4132.ConnectedWeightedPartition G ≃o ConnectedWeightedPartition G where
  toFun P :=
    ⟨⟨P.val.partition, P.val.weight, P.val.weight_lt_card, P.val.weight_eq_zero⟩,
      P.property⟩
  invFun P :=
    ⟨⟨P.val.partition, P.val.weight, P.val.weight_lt_card, P.val.weight_eq_zero⟩,
      P.property⟩
  left_inv := by
    rintro ⟨⟨P, w, hbound, hzero⟩, hconn⟩
    rfl
  right_inv := by
    rintro ⟨⟨P, w, hbound, hzero⟩, hconn⟩
    rfl
  map_rel_iff' := by
    intro P Q
    rfl

private theorem gdw_mu_orderIso
    {α β : Type*} [Finite α] [PartialOrder α] [PartialOrder β]
    [DecidableEq α] [DecidableEq β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] (e : α ≃o β) (a b : α) :
    (IncidenceAlgebra.mu ℤ) (e a) (e b) = (IncidenceAlgebra.mu ℤ) a b := by
  classical
  induction b using (Finite.wellFounded_of_trans_of_irrefl
      ((· < ·) : α → α → Prop)).induction with
  | h b ih =>
    by_cases hab : a = b
    · subst b; simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (e.injective.ne hab),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hab]
      congr 1
      symm
      apply Finset.sum_bij (fun x _ => e x)
      · intro x hx
        simpa only [Finset.mem_Ico, e.le_iff_le, e.lt_iff_lt] using hx
      · intro x _ y _ hxy
        exact e.injective hxy
      · intro y hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simpa only [Finset.mem_Ico, ← e.le_iff_le, ← e.lt_iff_lt,
          e.apply_symm_apply] using hy
      · intro x hx
        exact (ih x (Finset.mem_Ico.mp hx).2).symm

private theorem gdw_polynomial_eq
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    GDW4132.sourceMobiusPolynomial G = sourceMobiusPolynomial G := by
  classical
  let e := gdw_orderIso G
  unfold GDW4132.sourceMobiusPolynomial sourceMobiusPolynomial
  simp only [Finset.sum_filter]
  apply Fintype.sum_equiv e.toEquiv
  intro P
  have hmax : IsMax (e P) ↔ IsMax P := by
    simp only [e.isMax_apply]
  have hmu : (IncidenceAlgebra.mu ℤ) (⊥ : ConnectedWeightedPartition G) (e P) =
      (IncidenceAlgebra.mu ℤ) (⊥ : GDW4132.ConnectedWeightedPartition G) P := by
    rw [← e.map_bot]
    exact gdw_mu_orderIso e ⊥ P
  have hweight : totalBlockWeight (e P).val = GDW4132.totalBlockWeight P.val := rfl
  change (if IsMax P then
      Polynomial.C (((IncidenceAlgebra.mu ℤ) (⊥ : GDW4132.ConnectedWeightedPartition G) P : ℤ) : ℝ) *
        Polynomial.X ^ GDW4132.totalBlockWeight P.val else 0) =
    (if IsMax (e P) then
      Polynomial.C (((IncidenceAlgebra.mu ℤ) (⊥ : ConnectedWeightedPartition G) (e P) : ℤ) : ℝ) *
        Polynomial.X ^ totalBlockWeight (e P).val else 0)
  rw [hmax, hmu, hweight]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S0.Certificates.GonzalezDLeonWachsWeightedBondDifferenceRefutation.result
  intro V instFinite instEq G H hSub hComponents
  have hs := h V G H hSub hComponents
  rw [gdw_polynomial_eq G, gdw_polynomial_eq H] at hs
  exact hs
