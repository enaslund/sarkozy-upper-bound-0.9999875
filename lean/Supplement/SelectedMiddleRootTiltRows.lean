module

public import Supplement.SelectedMiddleRootTiltCentered
public import Sarkozy.L20Cap.AffineGram

/-! All rows of the base kernel have the same mass on the physical half support.
Only the remainder can contribute to the centered row estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt

open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.L20Cap
variable {p : ℕ} [Fact p.Prime]

private theorem score_move (α β : ZMod p) (hα : quadraticChar (ZMod p) α=1) (a b : ZMod p × ZMod p) :
    pairScore (affPair α β a) (affPair α β b) = pairScore a b := by
  unfold pairScore
  congr 1
  let e := (Equiv.mulLeft₀ α (ne_zero_of_chi hα)).trans (Equiv.addRight β)
  rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun s _ => by simp only [e,Equiv.trans_apply,Equiv.coe_addRight,Equiv.mulLeft₀_apply,
    affPair,psiP,chi_affine hα]

private noncomputable def law (p : ℕ) [Fact p.Prime] : FiniteLaw (PairT (ZMod p)) :=
  have : Nonempty (PairT (ZMod p)) := ⟨⟨(0,1),zero_ne_one⟩⟩
  L20Cap.pairLaw

private noncomputable def pairRow (u : ℚ) (a b : ZMod p) : ℝ :=
  (law p).expect fun y => (1+(u:ℝ)*pairScore (a,b) y.1)^2

private theorem pair_row_const (h3 : p%4=3) (u : ℚ) (a b : ZMod p) (hab : a≠b) :
    pairRow u a b = pairRow u (0:ZMod p) 1 := by
  refine pair_const (JointRows.PaleyGauss.chi_neg_one h3) ?_ ?_ hab zero_ne_one
  · intro α β hα y y'
    unfold pairRow law L20Cap.pairLaw
    simp only [FiniteLaw.expect_uniform]
    congr 1
    rw [← Equiv.sum_comp (affPairEquiv (ne_zero_of_chi hα) β)]
    refine sum_congr rfl fun t _ => ?_
    rw [show pairScore (α*y+β,α*y'+β) (affPairEquiv (ne_zero_of_chi hα) β t).1 = _ from
      score_move α β hα (y,y') t.1]
  · intro y y'
    apply (law p).expect_congr
    intro t
    rw [show pairScore (y',y) t.1 = pairScore (y,y') t.1 from score_swap_first (y,y') t.1]

/-- The base has a constant row on all nonzero-mass half configurations. -/
theorem base_row (h3 : p%4=3) (u : ℚ) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :
    ∃ m : ℝ, ∀ x, (L21.cut.halfLaw hn).weight x ≠ 0 → rowFun (L21.cut.halfLaw hn) (base u) x = m := by
  let _ : Nonempty (PairT (ZMod p)) := ⟨⟨(0,1),zero_ne_one⟩⟩
  let μ := L21.cut.halfLaw hn
  refine ⟨pairRow u (0:ZMod p) 1,?_⟩
  intro x hx
  have hne (j : Fin 3) : (labels j x).1 ≠ (labels j x).2 :=
    (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hx).ne
      ((by decide +kernel : ∀ k : Fin 3,slot k.val ≠ slot (k.val+3)) j)
  have hj (j : Fin 3) : μ.expect (fun y => (1+(u:ℝ)*score j x y)^2) = pairRow u (0:ZMod p) 1 := by
    let g (b : ZMod p × ZMod p) := (1+(u:ℝ)*pairScore (labels j x) b)^2
    calc _ = (∑ b ∈ distinctPairs (ZMod p),g b)/((distinctPairs (ZMod p)).card : ℝ) :=
           selected_pair_marginal h3 hn j g
         _ = pairRow u (labels j x).1 (labels j x).2 := by
           rw [← pairLaw_sum (F:=ZMod p) g,← card_PairT_eq]
           unfold pairRow law L20Cap.pairLaw
           rw [FiniteLaw.expect_uniform]
         _ = _ := pair_row_const h3 u _ _ (hne j)
  have e : base u x = fun y => (1/3:ℝ)*∑ j,(1+(u:ℝ)*score j x y)^2 := by
    funext y; simp only [base,PartV.individualWeight,score_eq]
  change μ.expect (base u x) = _
  rw [e,FiniteLaw.expect_const_mul,Peyre.expect_sum]
  simp only [hj,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

/-- The base contributes exactly zero to the centered physical row. -/
theorem base_centered_row (h3 : p%4=3) (u : ℚ) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (f : (L21.Half → ZMod p) → ℝ) (hf : (L21.cut.halfLaw hn).expect f = 0) :
    kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn) (base u) f (fun _ => 1) = 0 := by
  let μ := L21.cut.halfLaw hn
  obtain ⟨m,hm⟩ := base_row h3 u hn
  rw [kernelForm_one_right]
  calc _ = μ.expect (fun x => f x*m) := by
         apply sum_congr rfl; intro x _
         by_cases hx : μ.weight x=0
         · change μ.weight x * _ = μ.weight x*_; rw [hx,zero_mul,zero_mul]
         · change μ.weight x*(f x*rowFun μ (base u) x) = _
           rw [hm x hx]
       _ = 0 := by rw [FiniteLaw.expect_mul_const,hf,zero_mul]

end Sarkozy.RecordInduction.MiddleRoot.Tilt
