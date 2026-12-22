module

public import Supplement.PhysicalSelectedMiddleMatchingPairFrame
public import Supplement.PhysicalSelectedJointMeanOrientations
public import Sarkozy.NormBoundsPaper3.MatchBlock

/-! Read each of the three matching coordinates from the actual half
at the reserved cut. The normalized chart is the genuine emitted old arm. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingPair
open Finset Function Sarkozy.RecordExpansion Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.PartVRecords Sarkozy.SignedComponents Sarkozy.OpsFeature Sarkozy.Mixing Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.Labellings
  Sarkozy.NormBoundsPaper2 Sarkozy.NormBoundsPaper3 Sarkozy.MiddleComparison ChosenMiddle

abbrev Half (b : Blk) := reservedCut.Half → Label b
def place (b : Blk) (s : Fin 2) (x : Triple b) : Half b :=
  hfE s (coord b 0 x) (coord b 1 x) (coord b 2 x)

theorem readable : ∀ s : Fin 2, ∀ i : Fin 3, ∃ v : reservedCut.Half, Labellings.matching s v.1.1=i := by decide +kernel

noncomputable def read (b : Blk) (s : Fin 2) (i : Fin 3) (h : Half b) : Label b := h (readable s i).choose

theorem read_place (b : Blk) (s : Fin 2) (i : Fin 3) (x : Triple b) :
    read b s i (place b s x)=coord b i x := by
  simp only [read,place,hfE,(readable s i).choose_spec]
  fin_cases i <;> rfl

private noncomputable def associate (b : Blk) :
    (∀ k,(ZMod (primes b k) × ZMod (primes b k)) × ZMod (primes b k)) ≃ Triple b :=
  Equiv.piCongrRight fun _ => Equiv.prodAssoc _ _ _

private theorem associate_weight {p : ℕ} [Fact p.Prime] (x : (ZMod p × ZMod p)×ZMod p) :
    m3 p x = wE (x.1.1,x.1.2,x.2) := by
  unfold m3 NormBoundsPaper3.ind3 Inj3 wE
  rw [ZMod.card]
  by_cases h : x.1.1 ≠ x.1.2 ∧ x.2 ≠ x.1.1 ∧ x.2 ≠ x.1.2
  · have h' : x.1.1 ≠ x.1.2 ∧ x.1.1 ≠ x.2 ∧ x.1.2 ≠ x.2 := ⟨h.1,Ne.symm h.2.1,Ne.symm h.2.2⟩
    rw [ite_eq_left h,ite_eq_left h']
  · have h' : ¬(x.1.1 ≠ x.1.2 ∧ x.1.1 ≠ x.2 ∧ x.1.2 ≠ x.2) :=
      fun e=>h ⟨e.1,Ne.symm e.2.1,Ne.symm e.2.2⟩
    simp only [h,h',ite_false,zero_div]

noncomputable def halfWeight (w : Target.Weil) (b : Blk) (s : Fin 2) :=
  plusMarginal reservedCut (oldMatchingRow w b s)

noncomputable def halfE (w : Target.Weil) (b : Blk) (s : Fin 2) (f : Half b → ℝ) :=
  ∑ z,halfWeight w b s z * f z

theorem physical_square (w : Target.Weil) (b : Blk) (s : Fin 2) (f : Half b → ℝ) :
    halfE w b s (fun z=>f z^2) = E b (fun x=>f (place b s x)^2) := by
  have H := hsq_oldE (primes b) (blockNonempty w b) s f
  rw [show halfE w b s (fun z=>f z^2) = hsq reservedCut (plusMarginal reservedCut
    (oldMatchingRow w b s)) f by simp only [halfE,halfWeight,hsq,pow_two]]
  change hsq reservedCut (plusMarginal reservedCut (emit (lawE (primes b) (blockNonempty w b)) (midEmission (Labellings.matching s))).weight) f = _
  rw [H]
  simp only [ip, Matrix.mulVec_diagonal, dotProduct,E]
  apply Fintype.sum_equiv (associate b)
  intro x
  have h : prodW (fun k=>m3 (primes b k)) x = mEB (associate b x) :=
    prod_congr rfl (fun k _=>associate_weight (x k))
  rw [h]
  change f (place b s (associate b x)) * (mEB (associate b x) * f (place b s (associate b x))) = _
  ring

theorem physical_expectation (w : Target.Weil) (b : Blk) (s : Fin 2) (f : Half b → ℝ) :
    halfE w b s f = E b (fun x=>f (place b s x)) := by
  let G (z : Half b) := (f z+1)^2-(f z-1)^2
  have hG (z) : G z=4*f z := by dsimp [G];ring
  have h := congrArg₂ (·-·) (physical_square w b s (fun z=>f z+1)) (physical_square w b s (fun z=>f z-1))
  simp only [halfE,E,←sum_sub_distrib,←mul_sub] at h
  change (∑ z,halfWeight w b s z*G z)=(∑ x,mEB x*G (place b s x)) at h
  simp_rw [hG,show ∀ a v : ℝ,a*(4*v)=4*(a*v) by intros;ring,←mul_sum] at h
  exact mul_left_cancel₀ (by norm_num : (4:ℝ)≠0) h

/-- The oriented reserved diagonal used by the common-fibre price has
exactly the same matching triple norm in either chart. -/
theorem physical_oriented_diagonal (w : Target.Weil) (L : ℕ) (b : Blk) (i : Fin 33)
    (hs : blockSite b=.inl i) (s : Fin 2) (f : Half b → ℝ) :
    reservedCut.form (meanNativeDiagonal w L false s (.inl (.inr b))) f f =
      E b (fun x=>f (place b s x)^2) := by
  simp only [meanNativeDiagonal,hs,Bool.false_eq_true,ite_false,env,Comparison.form_diagonalLaw_self]
  exact physical_square w b s f

end Sarkozy.RecordInduction.Selected.Repair.MatchingPair
