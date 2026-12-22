module

public import Supplement.PhysicalSelectedJointUniformRoot

/-! The chamber chi-square bounds of Section 22 on the physical 36-slot
marginals of the uniform root, including their product across the primes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Function Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.MiddleComparison
  Sarkozy.RecordExpansion Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Variance.RootMarginal Sarkozy.Cuts
  Sarkozy.Recentering Sarkozy.BlockAdapter Sarkozy.RecordInduction.MiddleRoot.L20 Sarkozy.L20Cap
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityMoments Sarkozy.MainTarget Sarkozy.SignedComponents
  Sarkozy.RecordInduction.MiddleRoot.L20.Completions

theorem chiSq_map_injective {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ ν : FiniteLaw X) (e : X → Y) (he : Injective e) :
    chiSq (ν.map e).weight (μ.map e).weight = chiSq ν.weight μ.weight := by
  classical
  have at_e (lam : FiniteLaw X) (x : X) : (lam.map e).weight (e x)=lam.weight x := by
    change (∑ a, if e a=e x then lam.weight a else 0)=_
    simp [he.eq_iff]
  have away (lam : FiniteLaw X) {y : Y} (hy : y ∉ univ.image e) : (lam.map e).weight y=0 := by
    change (∑ a, if e a=y then lam.weight a else 0)=0
    exact sum_eq_zero fun a _ => ite_eq_right (fun h => hy (mem_image.mpr ⟨a,mem_univ a,h⟩))
  unfold chiSq
  rw [←sum_subset (subset_univ (univ.image e)) (fun y _ hy => by rw [away μ hy,div_zero]),sum_image he.injOn]
  simp only [at_e]

theorem chiSq_of_expect_density {X : Type} [Fintype X] (μ ν : FiniteLaw X) (ρ : X → ℝ)
    (h : ∀ f : X → ℝ, ν.expect f = μ.expect (fun x => f x * ρ x)) :
    chiSq ν.weight μ.weight = μ.expect (fun x => (ρ x-1)^2) := by
  classical
  have hw (x : X) : ν.weight x = μ.weight x * ρ x := by
    rw [weight_eq_expect,h]
    unfold FiniteLaw.expect
    simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  unfold chiSq FiniteLaw.expect
  refine sum_congr rfl fun x _ => ?_
  rw [hw]
  by_cases hz : μ.weight x=0
  · simp [hz]
  · field_simp

theorem uniformFoldRead_surjective : ∀ j : Fin 2, Surjective (uniformFoldRead j) := by
  unfold Surjective
  decide +kernel

/-- Section 22's minimum of the two chi-square caps holds for both actual
36-slot half marginals at every uniform-root prime. -/
theorem physical_prime_uniform_chiSq {p : ℕ} [Fact p.Prime]
    (hR : (injLabellings (ZMod p) (recordGraph (Fin 2))).Nonempty)
    (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (hp : 4096 ≤ p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) (j : Fin 2) :
    chiSq (primeRootHalf hR j).weight (primeFoldHalf hF j).weight ≤ chiBar (q p) (r p) := by
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  let read (x : Half → ZMod p) := x ∘ uniformFoldRead j
  let ν := (graphLaw cut.G hR).map cut.halfL
  let μ := cut.halfLaw hR
  let ρ := rowFun μ (fun x y => cut.cutK x y/cut.cutZ hR)
  have hν : primeRootHalf hR j=ν.map read := by
    apply PartVLaws.law_eq_of_expect; intro f
    rw [physical_prime_root_read,FiniteLaw.expect_map]
    exact (FiniteLaw.expect_map (graphLaw cut.G hR) cut.halfL (fun x => f (read x))).symm
  have hμ : primeFoldHalf hF j=μ.map read := by
    apply PartVLaws.law_eq_of_expect; intro f
    exact (physical_prime_fold_read hR hF j f).trans (FiniteLaw.expect_map _ read _).symm
  have he : Injective read := by
    intro x y he; funext z
    obtain ⟨v,rfl⟩ := uniformFoldRead_surjective j z
    exact congrFun he v
  have hd (f : (Half → ZMod p) → ℝ) : ν.expect f=μ.expect (fun x => f x*ρ x) :=
    (FiniteLaw.expect_map (graphLaw cut.G hR) cut.halfL f).trans (cut.expect_halfL hR f)
  rw [hν,hμ,chiSq_map_injective _ _ _ he,chiSq_of_expect_density μ ν ρ hd]
  have H := Completions.row_chiBar hp h3 h6 (weilBound_of_target w p (by omega)) ao
  rw [nrm_sq_expect] at H
  apply le_trans _ H
  rw [MiddleRoot.L20.expect hR h6]
  apply le_of_eq
  exact FiniteLaw.expect_congr _ fun x => by dsimp only [Function.comp_apply,ρ,μ]; rw [physical_root_row_at hR h3 h6]

theorem tensor_chiSq_le {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    {X : I → Type} [∀ k,Fintype (X k)] [∀ k,DecidableEq (X k)] (ν μ : ∀ k,FiniteLaw (T → X k))
    (i₀ : ∀ k,T → X k) (hac : ∀ k y,(μ k).weight y=0 → (ν k).weight y=0)
    (χ : I → ℝ) (hχ : ∀ k,chiSq (ν k).weight (μ k).weight ≤ χ k) :
    chiSq (FiniteLaw.tensor ν).weight (FiniteLaw.tensor μ).weight ≤ (∏ k,(1+χ k))-1 := by
  have H := prodLaw_chiSq_le univ (ν:=fun k => (ν k).weight) (lam:=fun k => (μ k).weight) i₀
    (fun k _ => (μ k).nonneg) (fun k _ => (ν k).total) (fun k _ => (μ k).total)
    (fun k _ => hac k) χ (fun k _ => hχ k)
  simp only [prodLaw,mem_univ,ite_true] at H
  apply le_trans _ H
  unfold chiSq
  simp only [PartV.tensor_weight]
  apply le_of_eq
  exact Fintype.sum_equiv (Equiv.piComm fun (_ : T) (k : I) => X k) _ _ (fun x => rfl)

/-- The chi-square cap tensorizes on the actual full uniform-root block,
even though the 36 slot-halves repeat the six chamber labels. -/
theorem physical_uniform_block_chiSq {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime]
    (hn : MiddleNonempty pr) (hp : ∀ k,4096 ≤ pr k) (h3 : ∀ k,pr k%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (j : Fin 2) :
    chiSq (rootHalfLaw pr hn .uniform j).weight (foldHalfLaw pr hn j).weight ≤
      (∏ k,(1+chiBar (q (pr k)) (r (pr k))))-1 := by
  let ν (k) := primeRootHalf (hn.L2 k) j
  let μ (k) := primeFoldHalf (hn.F2 k) j
  let i₀ (k : ι) (_ : (firstChamberCut (foldCutA j)).Half) : ZMod (pr k) := 0
  have hac (k) (y) (h :(μ k).weight y=0) : (ν k).weight y=0 := by
    apply le_antisymm _ ((ν k).nonneg _)
    have H := physical_prime_uniform_range (hn.L2 k) (hn.F2 k) (hp k) (h3 k) w j y
    change _≤_* (μ k).weight y at H; simpa only [h,mul_zero] using H
  rw [uniformRootHalf_tensor,uniformFoldHalf_tensor]
  exact tensor_chiSq_le ν μ i₀ hac _ (fun k => physical_prime_uniform_chiSq (hn.L2 k) (hn.F2 k)
    (hp k) (h3 k) w ao j)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
