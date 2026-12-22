module

public import Supplement.PhysicalSelectedJointNonrootPacket

/-! The unmodified middle root, including both positive tilts, has the weaker
unit mixed moment needed in each multisite reference expansion. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.TheoremC Sarkozy.RecordExpansion
  Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.MainAnchor Sarkozy.OpsVariance
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityMoments Sarkozy.DensityUpgrade Sarkozy.MainTarget

private abbrev W := ZMod 6 × Fin 2
private abbrev π : Slot → W := midEmission (fun x : ZMod 6 => x)
private abbrev u₀ : W := (0,0)
private abbrev u₁ : W := (1,0)

private theorem repeat₀ : 6 ≤ (univ.filter fun v : Slot => π v = u₀).card := by decide +kernel
private theorem repeat₁ : 6 ≤ (univ.filter fun v : Slot => π v = u₁).card := by decide +kernel

section Prime

variable (p : ℕ) [Fact p.Prime] (hn : (injLabellings (ZMod p) (recordGraph (Fin 2))).Nonempty)

private noncomputable def primeRoot : Root → FiniteLaw (W → ZMod p)
  | .uniform => graphLaw _ hn
  | .individual u => individualRoot p u hn
  | .coherent => coherentRoot p CoherentDictionary.dictionary39 (67/40) (by norm_num : (0:ℚ)<1/100) hn

private theorem primeRoot_separates (s : Root) (y : W → ZMod p) (hy : (primeRoot p hn s).weight y ≠ 0) :
    y u₀ ≠ y u₁ := by
  have hg : (graphLaw _ hn).weight y ≠ 0 := by
    cases s with
    | uniform => exact hy
    | individual u => exact (individualRoot_support p u hn y).mp hy
    | coherent => exact (coherentRoot_support p _ _ (by norm_num : (0:ℚ)<1/100) hn y).mp hy
  have hi := (mem_injLabellings_iff_feasible _ y).mp ((graphLaw_weight_ne_zero _ hn y).mp hg)
  exact fun e => (by decide : u₀ ≠ u₁) (hi.1 u₀ (mem_univ _) u₁ (mem_univ _) e)

private theorem primeRoot_affine (s : Root) (α : ZMod p) (hα : quadraticChar (ZMod p) α=1)
    (β : ZMod p) (f : (W → ZMod p) → ℝ) :
    (primeRoot p hn s).expect (fun y => f (fun v => α*y v+β)) = (primeRoot p hn s).expect f := by
  let μ := primeRoot p hn s
  let e : (W → ZMod p) ≃ (W → ZMod p) := Equiv.piCongrRight fun _ => affineMap α (ne_zero_of_quadraticChar_eq_one hα) β
  have hw (y) : μ.weight (e y) = μ.weight y := by
    cases s with
    | uniform => exact graphLaw_weight_affine' p _ hn hα β y
    | individual u => exact individualRoot_weight_affine p u hn hα β y
    | coherent => exact coherentRoot_weight_affine p _ _ (by norm_num : (0:ℚ)<1/100) hn hα β y
  calc ∑ y,μ.weight y*f (e y) = ∑ y,μ.weight (e y)*f (e y) := sum_congr rfl fun y _ => by rw [hw y]
       _ = _ := Fintype.sum_equiv e _ (fun y => μ.weight y*f y) fun _ => rfl

private theorem primeRoot_uniform (s : Root) (v : W) (f : ZMod p → ℝ) :
    (primeRoot p hn s).expect (fun y => f (y v)) = (FiniteLaw.uniform (ZMod p)).expect f := by
  cases s with
  | uniform => exact graphLaw_vertex_uniform _ hn v f
  | individual u => exact individualRoot_vertex_uniform p u hn v f
  | coherent => exact coherentRoot_vertex_uniform p _ _ (by norm_num : (0:ℚ)<1/100) hn v f

private theorem primeRoot_moment (hp : 64 ≤ p) (s : Root) :
    MixedLpBound (emit (primeRoot p hn s) π) 69 1 := by
  have h := emit_mixed_of_two_labels (by omega : p ≠ 2) (by exact_mod_cast hp) (primeRoot p hn s) π
    (by decide : u₀ ≠ u₁) (by decide : 0 < 6) repeat₀ repeat₁
    (pair_dist_of_support _ (primeRoot_separates p hn s))
    (pair_affine_of_expect _ (primeRoot_affine p hn s) u₀ u₁) (primeRoot_uniform p hn s)
  rw [card_slot] at h
  norm_num at h
  exact h

end Prime

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ j, Fact (pr j).Prime]
  (hn : MiddleNonempty pr)

/-- The genuine root on 72 slots has unit mixed L69 at all three selected root shapes. -/
theorem physical_root_moment (hp : ∀ j,64 ≤ pr j) (s : Root) :
    MixedLpBound (midComponent (middleBlockFieldLaws pr hn (s.law pr hn)) OpsVariance.rootIdx) 69 1 := by
  have h := mixedLpBound_emit_tensor (fun j => primeRoot (pr j) (hn.L2 j) s) π (by norm_num : (0:ℝ)<69)
    (fun j => primeRoot_moment (pr j) (hn.L2 j) (hp j) s)
  cases s <;> exact h

theorem physical_root_uniform (s : Root) :
    HasUniformMarginals (midComponent (middleBlockFieldLaws pr hn (s.law pr hn)) OpsVariance.rootIdx) := by
  intro v f
  rw [midComponent,expect_emit]
  cases s with
  | uniform => exact uniformRoot_vertex_uniform pr hn _ f
  | individual u => exact individualBlockRoot_vertex_uniform pr u hn.L2 _ f
  | coherent => exact coherentBlockRoot_vertex_uniform pr _ _ (by norm_num : (0:ℚ)<1/100) hn.L2 _ f

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
