module

public import Supplement.SelectedUpperRootFrameGeometry
public import Sarkozy.F3Kernel.GraphWeights
public import Sarkozy.SpectralD.CollisionOperators

/-! The root single-coincidence weights on the original half graph.
Antisymmetry converts each merge count into the integrated coefficient
already checked by the finite production certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence

open Finset Sarkozy.Extraction Sarkozy.SpectralD Sarkozy.Labellings Sarkozy.F3Kernel

private theorem merge_eq {U : Type*} [Fintype U] [DecidableEq U] (e : Fin 36 ≃ U)
    (G : OrientedGraph U) (σ : U → U → ℤ) (ha : ∀ i j,σ j i = -σ i j)
    (a b : Fin 36 → Fin 36 → Bool)
    (hI : ∀ i j,a i j = true ↔ (e i,e j) ∈ G.E ∨ (e j,e i) ∈ G.E)
    (hN : ∀ i j,b i j = true ↔ σ (e i) (e j) ≠ 0) (i j : Fin 36) :
    rowsMg G σ (e j) (e i) = finiteCU a b i j := by
  let t := univ.filter (fun v => a i v = true ∧ b v j = true)
  have ht : t.map e.toEmbedding = (rowsAdj G (e i)).filter (fun v => e j ∈ rowsN σ v) := by
    ext v
    obtain ⟨v,rfl⟩ := e.surjective v
    simp only [t,Finset.mem_map_equiv,Equiv.symm_apply_apply,rowsAdj,rowsN,mem_filter,mem_univ,true_and,hI,hN]
    have hn : σ (e v) (e j) ≠ 0 ↔ σ (e j) (e v) ≠ 0 := by rw [ha (e v) (e j),neg_ne_zero]
    tauto
  exact (congrArg Finset.card ht).symm.trans (card_map ..)

private theorem linear_sum {U : Type*} [Fintype U] [DecidableEq U] (e : Fin 36 ≃ U)
    (G : OrientedGraph U) (σ : U → U → ℤ) (ha : ∀ i j,σ j i = -σ i j)
    (a b : Fin 36 → Fin 36 → Bool)
    (hI : ∀ i j,a i j = true ↔ (e i,e j) ∈ G.E ∨ (e j,e i) ∈ G.E)
    (hN : ∀ i j,b i j = true ↔ σ (e i) (e j) ≠ 0) {price : ℕ}
    (hrow : ∀ i, ∑ j,finiteM a b i j ≤ price) :
    ∑ i, ∑ j,collisionA G σ i j ≤ (∑ i,(2:ℝ)^(collisionR σ i))*price := by
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← e.apply_symm_apply i]
  generalize e.symm i = u
  rw [←e.sum_comp (fun j => collisionA G σ (e u) j)]
  have hterm (j : Fin 36) : collisionA G σ (e u) (e j) ≤ (2:ℝ)^(collisionR σ (e u))*(finiteM a b u j:ℝ) := by
    unfold collisionA finiteM
    rw [Nat.cast_pow,Nat.cast_ofNat,←pow_add,merge_eq e G σ ha a b hI hN]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    omega
  refine (sum_le_sum (fun j _ => hterm j)).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hrow u) (by positivity)

private theorem powers (c : Cut) :
    ∑ i : Site c,(2:ℝ)^((physical c).Nset i).card = (match c with | .chamber => 73728 | .layer => 36864) := by
  have h (i : Site c) : (2:ℝ)^((physical c).Nset i).card =
      (((2^((physical c).Nset i).card-1:ℕ):ℝ))+1 := by
    have hpos : 1 ≤ 2^((physical c).Nset i).card := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub hpos]
    push_cast
    ring
  simp_rw [h]
  rw [sum_add_distrib,←Nat.cast_sum,sum_const,card_univ,nsites c]
  cases c with
  | chamber => rw [show (∑ i : Site .chamber,(2^((physical .chamber).Nset i).card-1):ℕ)=73692 from Root.LL20_sum]; norm_num
  | layer => rw [show (∑ i : Site .layer,(2^((physical .layer).Nset i).card-1):ℕ)=36828 from Root.LL22_sum]; norm_num

theorem weight_sum (c : Cut) :
    ∑ i, ∑ j,collisionA (physical c).halfGraph (physical c).sgn i j ≤ 60000000 := by
  cases c with
  | chamber =>
    have h := linear_sum GraphData.equiv20 Root.LL20.halfGraph Root.LL20.sgn Root.LL20.sgn_antisymm
      GraphData.internal20 GraphData.cross20
      (fun i j => (GraphData.internal20_eq i j).trans (by simp only [graphAdj,GraphData.graph20,GraphData.mem_pullbackGraph]))
      GraphData.cross20_eq GraphData.weightM20_sum
    change _ ≤ (∑ i : Site .chamber,(2:ℝ)^((physical .chamber).Nset i).card)*810 at h
    rw [powers] at h
    exact h.trans (by norm_num)
  | layer =>
    have h := linear_sum GraphData.equiv22 Root.LL22.halfGraph Root.LL22.sgn Root.LL22.sgn_antisymm
      GraphData.internal22 GraphData.cross22
      (fun i j => (GraphData.internal22_eq i j).trans (by simp only [graphAdj,GraphData.graph22,GraphData.mem_pullbackGraph]))
      GraphData.cross22_eq GraphData.weightM22_sum
    change _ ≤ (∑ i : Site .layer,(2:ℝ)^((physical .layer).Nset i).card)*1528 at h
    rw [powers] at h
    exact h.trans (by norm_num)

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence
