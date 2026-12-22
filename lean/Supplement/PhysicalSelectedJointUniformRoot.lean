module

public import Supplement.PhysicalSelectedJointRootDensity
public import Supplement.SelectedMiddleL20PhysicalRange

/-! Transfer the Section 22 physical L20 chamber-row estimates to the
two actual slot-half marginals of the uniform-root middle pieces. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Function Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.MiddleComparison
  Sarkozy.RecordExpansion Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Variance.RootMarginal Sarkozy.Cuts
  Sarkozy.Recentering Sarkozy.BlockAdapter Sarkozy.RecordInduction.MiddleRoot.L20 Sarkozy.L20Cap
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityMoments Sarkozy.MainTarget Sarkozy.SignedComponents
  Sarkozy.RecordInduction.MiddleRoot.L20.Completions

def slotHalfAlignment (j : Fin 2) : Fin 6 := ![1,4] j
/-- Read the six chamber labels from the physical half-slot coordinates. -/
def uniformFoldRead (j : Fin 2) (v : (firstChamberCut (foldCutA j)).Half) : Half :=
  (recordHalfEquiv (Fin 2)).symm (midEmission (Labellings.fold (foldPat j)) v.val)

theorem alignedFoldRead : ∀ (j : Fin 2) (v : (firstChamberCut (foldCutA j)).Half),
    g6Vert (slotHalfAlignment j) (uniformFoldRead j v).val = midEmission id v.val := by decide +kernel

section Prime

variable {p : ℕ} [Fact p.Prime] (hR : (injLabellings (ZMod p) (recordGraph (Fin 2))).Nonempty)
  (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)

noncomputable def primeRootHalf (j : Fin 2) := (graphLaw (recordGraph (Fin 2)) hR).map
  (fun y (v : (firstChamberCut (foldCutA j)).Half) => y (midEmission id v.val))

noncomputable def primeFoldHalf (j : Fin 2) := (graphLaw (foldGraph (Fin 2)) hF).map
  (fun y (v : (firstChamberCut (foldCutA j)).Half) => y (midEmission (Labellings.fold (foldPat j)) v.val))

theorem physical_prime_root_read (j : Fin 2) (f : ((firstChamberCut (foldCutA j)).Half → ZMod p) → ℝ) :
    (primeRootHalf hR j).expect f = (graphLaw cut.G hR).expect (fun y => f (cut.halfL y ∘ uniformFoldRead j)) := by
  rw [primeRootHalf,FiniteLaw.expect_map]
  calc _ = (graphLaw cut.G hR).expect (fun y => f (cut.halfL (y ∘ g6Vert (slotHalfAlignment j)) ∘ uniformFoldRead j)) := by
         apply FiniteLaw.expect_congr
         intro y
         exact congrArg f (funext fun v => congrArg y (alignedFoldRead j v).symm)
       _ = _ := graphLaw_expect_comp _ hR (g6Vert (slotHalfAlignment j)) (recordGraph_g6 (Fin 2) (slotHalfAlignment j))
         (fun y => f (cut.halfL y ∘ uniformFoldRead j))

theorem physical_prime_fold_read (j : Fin 2) (f : ((firstChamberCut (foldCutA j)).Half → ZMod p) → ℝ) :
    (primeFoldHalf hF j).expect f = (cut.halfLaw hR).expect (fun y => f (y ∘ uniformFoldRead j)) := by
  rw [primeFoldHalf,FiniteLaw.expect_map,recordHalfLaw_expect (Fin 2) hR hF]
  apply FiniteLaw.expect_congr
  intro y
  apply congrArg f
  funext v
  simp only [Function.comp_apply,uniformFoldRead,Equiv.apply_symm_apply]

theorem physical_root_row_at [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (h3 : p%4=3)
    (h6 : 6 ≤ Fintype.card (ZMod p)) (x : Space p) :
    rowFun (cut.halfLaw hR) (fun u v => cut.cutK u v/cut.cutZ hR) (MiddleRoot.L20.physical x) =
      recOp (L20Cap.halfLaw h6) (cutT h6) (fun _ => 1) x := by
  unfold rowFun recOp
  rw [MiddleRoot.L20.expect hR h6]
  exact FiniteLaw.expect_congr _ fun y => by
    dsimp only [Function.comp_apply]
    rw [mul_one,normalized h3 hR h6]

/-- At every middle prime, both aligned uniform-root half measures are
dominated by their true fold half measures at the numerical range factor Rp. -/
theorem physical_prime_uniform_range (hp : 4096 ≤ p) (h3 : p%4=3) (w : Target.Weil) (j : Fin 2) (x) :
    (primeRootHalf hR j).weight x ≤ Rp (q p) (r p) * (primeFoldHalf hF j).weight x := by
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  let f (y : (firstChamberCut (foldCutA j)).Half → ZMod p) : ℝ := if y=x then 1 else 0
  have hf (y) : 0 ≤ f y := by dsimp [f]; split <;> norm_num
  have hr := Completions.row_range hp h3 h6 (weilBound_of_target w p (by omega))
  rw [weight_eq_expect,weight_eq_expect]
  change (primeRootHalf hR j).expect f ≤ Rp _ _*(primeFoldHalf hF j).expect f
  rw [physical_prime_root_read,physical_prime_fold_read hR hF,cut.expect_halfL hR (fun z => f (z ∘ uniformFoldRead j)),MiddleRoot.L20.expect hR h6,MiddleRoot.L20.expect hR h6,←FiniteLaw.expect_const_mul]
  apply FiniteLaw.expect_mono
  intro y
  dsimp only [Function.comp_apply]
  rw [physical_root_row_at hR h3 h6]
  exact (mul_le_mul_of_nonneg_left (hr.1 y).2 (hf _)).trans_eq (mul_comm ..)

end Prime

theorem tensor_chamber_read {I V T : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype T] [DecidableEq T] {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    (μ : ∀ i,FiniteLaw (V → X i)) (read : T → V) :
    (FiniteLaw.tensor μ).map (fun y => y ∘ read) = FiniteLaw.tensor (fun i => (μ i).map (fun y => y ∘ read)) := by
  apply PartVLaws.law_eq_of_expect
  intro f
  rw [FiniteLaw.expect_map,expect_tensor_map μ (fun _ y => y ∘ read) f,expect_tensor_eq]
  rfl

theorem uniformRootHalf_tensor {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime]
    (hn : MiddleNonempty pr) (j : Fin 2) :
    rootHalfLaw pr hn .uniform j = FiniteLaw.tensor (fun k => primeRootHalf (hn.L2 k) j) := tensor_chamber_read _ _

theorem uniformFoldHalf_tensor {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime]
    (hn : MiddleNonempty pr) (j : Fin 2) :
    foldHalfLaw pr hn j = FiniteLaw.tensor (fun k => primeFoldHalf (hn.F2 k) j) := tensor_chamber_read _ _

/-- The actual finite root-to-fold density maximum of an entire uniform-root
block is at most the product of the certified per-prime row-range factors. -/
theorem physical_uniform_block_range {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime]
    (hn : MiddleNonempty pr) (hp : ∀ k,4096 ≤ pr k) (h3 : ∀ k,pr k%4=3) (w : Target.Weil) (j : Fin 2) :
    rootFoldMaximum pr hn .uniform j ≤ ∏ k,Rp (q (pr k)) (r (pr k)) := by
  apply sup'_le
  intro x _
  have hR (k) : 0 ≤ Rp (q (pr k)) (r (pr k)) := by
    have hp0 : (0:ℝ)<pr k := by exact_mod_cast (Fact.out (p:=(pr k).Prime)).pos
    exact zero_le_one.trans (rootMarginal_Rp_ge_one (by unfold q; positivity) (by unfold r; positivity) (Completions.factors (hp k)))
  rw [uniformRootHalf_tensor,uniformFoldHalf_tensor,PartV.tensor_weight,PartV.tensor_weight]
  by_cases hz : (∏ k,(primeFoldHalf (hn.F2 k) j).weight (fun v => x v k))=0
  · rw [hz,div_zero]; exact prod_nonneg fun k _ => hR k
  · apply (div_le_iff₀ (lt_of_le_of_ne (prod_nonneg fun k _ => (primeFoldHalf (hn.F2 k) j).nonneg _) (Ne.symm hz))).mpr
    rw [←prod_mul_distrib]
    exact prod_le_prod₀ (fun k _ => (primeRootHalf (hn.L2 k) j).nonneg _)
      (fun k _ => physical_prime_uniform_range (hn.L2 k) (hn.F2 k) (hp k) (h3 k) w j _)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
