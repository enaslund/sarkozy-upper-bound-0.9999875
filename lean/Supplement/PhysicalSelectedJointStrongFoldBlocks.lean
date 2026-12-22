module

public import Supplement.PhysicalSelectedJointStrongFold
public import Sarkozy.Certificates.EdgeMoment
public import Sarkozy.EnvelopeInputs.CoupledMoments

/-! The strong two-layer fold moment on the native 36-slot half law and
its product over all the primes of an actual selected middle block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle.StrongFold

open Finset Function Sarkozy.DensityUpgrade Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.L20Cap
  Sarkozy.RecordInduction.MiddleRoot.L20 Sarkozy.Labellings Sarkozy.MiddleComparison Sarkozy.BlockAdapter
  Sarkozy.RecordExpansion Sarkozy.OpsVariance Sarkozy.TheoremC

private def idx (y : Fin 3 × Fin 2) : Fin 6 := Fin.ofNat 6 (2*y.1.val+y.2.val)
private def layout : Fin 6 → Fin 6 := ![0,1,4,5,2,3]
private theorem idx_coord : ∀ y : Fin 3 × Fin 2,coord (idx y)=y := by decide +kernel

private def readSlot (j : Fin 2) (v : (firstChamberCut (foldCutA j)).Half) : Fin 6 :=
  layout (idx (midEmission (Labellings.fold (foldPat j)) v.val))

private theorem multiplicity : ∀ j i,(univ.filter (fun v => readSlot j v=i)).card ≤ 6 := by decide +kernel

private theorem chart {F : Type} [Field F] [Fintype F] [DecidableEq F] (z : CoreT F × PairT F) (k : Fin 6) :
    labels z k=pack z (layout k) := by fin_cases k <;> rfl

private theorem read_chart {p : ℕ} [Fact p.Prime] (j : Fin 2) (z : CoreT (ZMod p) × PairT (ZMod p)) :
    MiddleRoot.L20.physical z ∘ uniformFoldRead j = pack z ∘ readSlot j := by
  funext v
  let u := midEmission (Labellings.fold (foldPat j)) v.val
  have hs : slot (idx u)=uniformFoldRead j v := by
    change (recordHalfEquiv (Fin 2)).symm (coord (idx u))=(recordHalfEquiv (Fin 2)).symm u
    rw [idx_coord]
  change labels z (slot.symm (uniformFoldRead j v))=pack z (layout (idx u))
  rw [←hs,Equiv.symm_apply_apply,chart]

/-- Both native prime fold halves have unit mixed L15 on all 36 slots. -/
theorem physical_fold_prime_strong {p : ℕ} [Fact p.Prime]
    (hR : (injLabellings (ZMod p) (recordGraph (Fin 2))).Nonempty)
    (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty) (hp : 2^18 ≤ p) (h3 : p%4=3) (j : Fin 2) :
    MixedLpBound (primeFoldHalf hF j) 15 1 := by
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have h := (EdgeGate.mixedLpBound_iff_conditioningUnitMixed (law h6) (5/2)).mpr
    (physical_field (JointRows.PaleyGauss.chi_neg_one h3) (by simpa only [ZMod.card] using hp))
  have hh := EnvelopeInputs.mixedLpBound_emit (law h6) (readSlot j) (by norm_num : (0:ℝ)<5/2) (multiplicity j) h
  norm_num only [Nat.cast_ofNat,show (6:ℝ)*(5/2)=15 by norm_num] at hh
  have he : primeFoldHalf hF j=(law h6).map (fun y => y ∘ readSlot j) := by
    apply PartVLaws.law_eq_of_expect; intro f
    rw [physical_prime_fold_read hR hF,MiddleRoot.L20.expect hR h6,FiniteLaw.expect_map,law,FiniteLaw.expect_map]
    exact FiniteLaw.expect_congr _ fun z => congrArg f (read_chart j z)
  rw [he]; exact hh

/-- The actual block fold half has the same unit mixed L15 bound under
either old fold. This supplies the factor two in the orbit restoration. -/
theorem physical_fold_block_strong {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime]
    (hn : MiddleNonempty pr) (hp : ∀ k,2^18 ≤ pr k) (h3 : ∀ k,pr k%4=3) (j : Fin 2) :
    MixedLpBound (foldHalfLaw pr hn j) 15 1 := by
  rw [uniformFoldHalf_tensor]
  have h := MixedLpBound.tensor (fun k => primeFoldHalf (hn.F2 k) j) (by norm_num : (0:ℝ)<15)
    (fun _ => 1) (fun _ => zero_le_one) (fun k => physical_fold_prime_strong (hn.L2 k) (hn.F2 k) (hp k) (h3 k) j)
  simpa only [prod_const_one] using h

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle.StrongFold
