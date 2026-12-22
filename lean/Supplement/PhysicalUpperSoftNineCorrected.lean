module

public import Supplement.PhysicalUpperSoftNineMarginals

/-! Place the translation-invariant, marginal-corrected two-half law back
on the physical two-layer field chart. All six queries are accepted. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft
open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.PartVLaws

variable {p : ℕ} [Fact p.Prime] {k : Fin 3} {φ : Pat (st k)}
variable {w : Target.Weil} {hp : 2^47≤p}
  {hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty}
  {hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty} {C : ℝ}

theorem CorrectedPair.raw_support (P : CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂) C)
    (z : HalfSpace p k × HalfSpace p k) (hz : P.pair.weight z≠0) : (rawPair hn φ w hp).weight z≠0 := by
  rintro he
  obtain ⟨x,y⟩ := z
  have h := P.change x y
  rw [he,sub_zero,mul_zero,abs_nonpos_iff] at h
  exact hz h

noncomputable def CorrectedPair.component (P : CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂) C) :
    PrimeLayerLaw p (st k) φ where
  law := P.pair.map merge
  feasible y hy := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    apply (rawComponent hn φ w hp).feasible
    exact (map_weight_ne_zero _ _ _).mpr ⟨z,P.raw_support z hz,rfl⟩
  queries y hy := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    apply (rawComponent hn φ w hp).queries
    exact (map_weight_ne_zero _ _ _).mpr ⟨z,P.raw_support z hz,rfl⟩
  translate c y := by
    apply map_weight_equivariant P.pair merge ((LE.shift c).prodCongr (LE.shift c)) (LE.shift c)
      (fun z => P.shift c z.1 z.2) _ y
    intro z
    funext v
    change (if v.2.2=0 then _+c else _+c)=(if v.2.2=0 then _ else _)+c
    split <;> rfl

omit [Fact p.Prime] in
private theorem read_merge (z : HalfSpace p k × HalfSpace p k) (l : Fin 2) :
    half (merge z) l = if l=0 then z.1 else z.2 := by
  funext ⟨a,b,j⟩
  fin_cases l <;> fin_cases j <;> rfl

/-- For both full half charts, pushforward of the corrected field law gives
exactly the complete marginal of the original two-layer graph law. -/
theorem CorrectedPair.component_marginals (P : CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂) C)
    (l : Fin 2) : P.component.law.map (fun y => half y l) = oldMarginal hn₂ := by
  apply law_eq_of_expect
  intro f
  rw [FiniteLaw.expect_map]
  change (P.pair.map merge).expect _ = _
  rw [FiniteLaw.expect_map]
  simp only [FiniteLaw.expect,Fintype.sum_prod_type,Function.comp_apply,read_merge]
  by_cases hl : l=0
  · simp only [hl,ite_true,←sum_mul,P.left]
  · simp only [hl,ite_false]
    rw [sum_comm]
    simp only [←sum_mul,P.right]

def swapLayers (k : Fin 3) : V k (Fin 2) ≃ V k (Fin 2) :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.swap 0 1))

theorem swap_graph : ∀ k,IsAutomorphism (G k (Fin 2)) (swapLayers k) := by
  intro k u v
  change (_,_) ∈ twoLayerEdges _ _ _ ↔ (_,_) ∈ twoLayerEdges _ _ _
  simp only [mem_twoLayerEdges]
  rfl

/-- Direct equality with each of the two old marginals on its own chart. -/
theorem CorrectedPair.preserves_half (P : CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂) C)
    (l : Fin 2) : P.component.law.map (fun y => half y l) = (graphLaw _ hn₂).map (fun y => half y l) := by
  rw [P.component_marginals]
  fin_cases l
  · rfl
  · apply law_eq_of_expect
    intro f
    rw [oldMarginal,FiniteLaw.expect_map,FiniteLaw.expect_map]
    have eq (x : V k (Fin 2) → ZMod p) : half (x ∘ swapLayers k) 0=half x 1 := by
      funext v
      simp [half,swapLayers]
    have h := graphLaw_expect_comp (G k (Fin 2)) hn₂ (swapLayers k) (swap_graph k) (fun z => f (half z 0))
    change (graphLaw _ hn₂).expect (fun y => f (half y 0)) = (graphLaw _ hn₂).expect (fun y => f (half y 1))
    simpa only [eq] using h.symm


end Sarkozy.RecordInduction.UpperRepair.Nine.Soft
