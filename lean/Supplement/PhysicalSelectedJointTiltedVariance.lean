module

public import Supplement.PhysicalSelectedJointSpectralVariance
public import Supplement.PhysicalSelectedJointUniformVariance
public import Supplement.MiddleRootPrimeInputs

/-! The selected tilted chamber kernel controls the chi-square of the two
actual root half marginals against the old fold, including all repeated slots. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Function Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.Cuts
  Sarkozy.BlockAdapter Sarkozy.BlockInputs Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.RecordExpansion
  Sarkozy.Recentering Sarkozy.RecordInduction.MiddleRoot.L20 Sarkozy.RecordInduction.MiddleRoot

section Prime

variable {p : ℕ} [Fact p.Prime] (hR : (injLabellings (ZMod p) (recordGraph (Fin 2))).Nonempty)
  (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)

noncomputable def nativePrime (s : Root) :=
  reweight (graphLaw cut.G hR) (MiddleRoot.weight p s) (fun x => (weight_pos p s x).le)
    (expect_pos_of_pos _ (weight_pos p s))

noncomputable def nativePrimeHalf (s : Root) (j : Fin 2) := (nativePrime hR s).map
  (fun y (v : (firstChamberCut (foldCutA j)).Half) => y (midEmission id v.val))

private theorem rotate (s : Root) (k : Fin 6) (y : Vertex → ZMod p) :
    MiddleRoot.weight p s (y ∘ g6Vert k)=MiddleRoot.weight p s y := by
  cases s with
  | uniform => rfl
  | individual u => exact individualWeight_g6 p u k y
  | coherent => simp only [MiddleRoot.weight,coherentWeight,coherentScore_g6 p _ CoherentDictionary.dictionary39_invariant]

private theorem native_rotate (s : Root) (k : Fin 6) (f : (Vertex → ZMod p) → ℝ) :
    (nativePrime hR s).expect (fun y => f (y ∘ g6Vert k))=(nativePrime hR s).expect f := by
  simp only [nativePrime,reweight_expect]
  apply congrArg (· / _)
  calc _ = (graphLaw cut.G hR).expect (fun y => (fun z => MiddleRoot.weight p s z*f z) (y ∘ g6Vert k)) :=
             FiniteLaw.expect_congr _ fun y => congrArg (· * f (y ∘ g6Vert k)) (rotate s k y).symm
       _ = _ := graphLaw_expect_comp _ hR (g6Vert k) (recordGraph_g6 (Fin 2) k) (fun z => MiddleRoot.weight p s z*f z)

private theorem native_half_read (s : Root) (j : Fin 2) (f : ((firstChamberCut (foldCutA j)).Half → ZMod p) → ℝ) :
    (nativePrimeHalf hR s j).expect f = (nativePrime hR s).expect (fun y => f (cut.halfL y ∘ uniformFoldRead j)) := by
  rw [nativePrimeHalf,FiniteLaw.expect_map]
  calc _ = (nativePrime hR s).expect (fun y => f (cut.halfL (y ∘ g6Vert (slotHalfAlignment j)) ∘ uniformFoldRead j)) := by
         apply FiniteLaw.expect_congr; intro y
         exact congrArg f (funext fun v => congrArg y (alignedFoldRead j v).symm)
       _ = _ := native_rotate hR s (slotHalfAlignment j) (fun y => f (cut.halfL y ∘ uniformFoldRead j))

/-- At either physical fold cut the prime chi-square is bounded by the
spectral spread around the mean-one constant function. -/
theorem physical_prime_tilted_chiSq (s : Root) (j : Fin 2) {g B : ℝ} (hg : 0 ≤ g) (hB : 0 ≤ B)
    (hc : PrimeCap cut s g B p) :
    (∀ y,(primeFoldHalf hF j).weight y=0 → (nativePrimeHalf hR s j).weight y=0) ∧
    chiSq (nativePrimeHalf hR s j).weight (primeFoldHalf hF j).weight ≤ (1+g*(√(p:ℝ))⁻¹)*(B/p) := by
  let read (x : Half → ZMod p) := x ∘ uniformFoldRead j
  let ν := (nativePrime hR s).map cut.halfL
  let μ := cut.halfLaw hR
  let K := wKer cut hR (MiddleRoot.weight p s)
  let ρ := rowFun μ K
  have hν : nativePrimeHalf hR s j=ν.map read := by
    apply law_eq_of_expect; intro f
    rw [native_half_read,FiniteLaw.expect_map]
    exact (FiniteLaw.expect_map (nativePrime hR s) cut.halfL (fun x => f (read x))).symm
  have hμ : primeFoldHalf hF j=μ.map read := by
    apply law_eq_of_expect; intro f
    exact (physical_prime_fold_read hR hF j f).trans (FiniteLaw.expect_map _ read _).symm
  have he : Injective read := by
    intro x y he; funext z
    obtain ⟨v,rfl⟩ := uniformFoldRead_surjective j z
    exact congrFun he v
  have hd (f : (Half → ZMod p) → ℝ) : ν.expect f=μ.expect (fun x => f x*ρ x) := by
    rw [FiniteLaw.expect_map,nativePrime,reweight_expect]
    exact cut.expect_halfL_w hR _ f
  have hm : μ.expect ρ=1 := by simpa only [FiniteLaw.expect_const,one_mul] using (hd (fun _ => 1)).symm
  rw [hν,hμ,chiSq_map_injective _ _ _ he,chiSq_of_expect_density μ ν ρ hd]
  refine ⟨?_,rowVariance_of_spectral_interval μ K (fun x y => wKer_symm cut hR (chamber_flip p s) y x)
    hm (mul_nonneg hg (inv_nonneg.mpr (Real.sqrt_nonneg _))) (div_nonneg hB (Nat.cast_nonneg _)) (hc hR)⟩
  intro y; contrapose!; intro hy
  obtain ⟨x,hx,rfl⟩ := (map_weight_ne_zero ..).mp hy
  apply (map_weight_ne_zero ..).mpr
  refine ⟨x,fun h => hx ?_,rfl⟩
  classical
  rw [weight_eq_expect,hd]
  unfold FiniteLaw.expect
  simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,h,zero_mul]

end Prime

private theorem nativeRootHalf_tensor {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime]
    (hn : MiddleNonempty pr) (s : Root) (j : Fin 2) :
    rootHalfLaw pr hn s j = FiniteLaw.tensor (fun k => nativePrimeHalf (hn.L2 k) s j) := by
  rw [rootHalfLaw,law_eq_tensor]
  exact tensor_chamber_read _ _

/-- The block price from the actual tilted L20 spectra, without any table
entry for the root half density or the root half chi-square. -/
theorem physical_tilted_block_chiSq {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime]
    (hn : MiddleNonempty pr) (s : Root) (j : Fin 2) {g B : ℝ} (hg : 0 ≤ g) (hB : 0 ≤ B)
    (hc : ∀ k,PrimeCap cut s g B (pr k)) :
    chiSq (rootHalfLaw pr hn s j).weight (foldHalfLaw pr hn j).weight ≤
      (∏ k,(1+(1+g*(√(pr k:ℝ))⁻¹)*(B/pr k)))-1 := by
  let ν (k) := nativePrimeHalf (hn.L2 k) s j
  let μ (k) := primeFoldHalf (hn.F2 k) j
  let i₀ (k : ι) (_ : (firstChamberCut (foldCutA j)).Half) : ZMod (pr k) := 0
  have bound (k) := physical_prime_tilted_chiSq (hn.L2 k) (hn.F2 k) s j hg hB (hc k)
  rw [nativeRootHalf_tensor,uniformFoldHalf_tensor]
  exact tensor_chiSq_le ν μ i₀ (fun k => (bound k).1) _ (fun k => (bound k).2)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
