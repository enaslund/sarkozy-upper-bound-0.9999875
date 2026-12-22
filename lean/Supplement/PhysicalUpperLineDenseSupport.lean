module

public import Supplement.PhysicalUpperLineDenseOldLaw

/-! Exact support of the original half law and of both marginals of the raw
LE/EL repair components on the physical eighteen-site charts. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings
open Sarkozy.UpperComparison Sarkozy.F7Repair

variable {p : ℕ} [Fact p.Prime]

private theorem extend_original (f g : FType) (k : Fin 2) (hp : P3 ≤ p)
    (w : WeilBound (ZMod p)) {x : f.Obj × g.Obj × Fin 1 → ZMod p}
    (hx : x ∈ injLabellings (ZMod p) (fieldGraph f g (Fin 1))) :
    ∃ y ∈ injLabellings (ZMod p) (fieldGraph f g (Fin 2)), ∀ i j, y (i,j,k) = x (i,j,0) := by
  let lift : f.Obj × g.Obj × Fin 2 → ZMod p := fun u => x (u.1,u.2.1,0)
  have hf := (mem_injLabellings_iff_feasible _ _).mp hx
  have pins : Feasible (ZMod p) (fieldGraph f g (Fin 2)) (univ.filter fun u => u.2.2 = k) lift := by
    constructor
    · rintro ⟨i,j,a⟩ ha ⟨i',j',b⟩ hb eq
      have same := hf.1 (i,j,0) (mem_univ _) (i',j',0) (mem_univ _) eq
      simp only [Prod.mk.injEq] at same
      exact Prod.ext same.1 (Prod.ext same.2.1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    · rintro ⟨⟨i,j,a⟩,i',j',b⟩ he _ _
      apply hf.2 ((i,j,0),(i',j',0)) _ (mem_univ _) (mem_univ _)
      simpa only [fieldGraph, mem_twoLayerGraph, twoLayerEdge] using he
  have hn : Fintype.card (f.Obj × g.Obj × Fin 2) ≤ 72 := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
    have := Nat.mul_le_mul (card_obj_le f) (Nat.mul_le_mul_right 2 (card_obj_le g))
    exact this
  have threshold := threshold_twenty (q := (Fintype.card (ZMod p) : ℝ))
    (n := (Fintype.card (f.Obj × g.Obj × Fin 2) : ℝ))
    (by rw [ZMod.card]; exact_mod_cast (le_trans (by decide : 81*10^12 ≤ P3) hp))
    (Nat.cast_nonneg _) (by exact_mod_cast hn)
  obtain ⟨y,hy,agree⟩ := exists_extension w _ (fieldGraph_degree_two f g) threshold pins
  exact ⟨y,hy,fun i j => agree (i,j,k) (by simp)⟩

/-- The old two-layer law gives positive marginal weight to each feasible eighteen-site label. -/
theorem oldMarginal_pos_iff (s : Bool) (hp : P3 ≤ p) (w : WeilBound (ZMod p))
    (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty) (x : I → ZMod p) :
    0 < (oldMarginal hn₂).weight x ↔ x ∈ injLabellings (ZMod p) (halfGraph s) := by
  rw [lt_iff_le_and_ne]
  simp only [(oldMarginal hn₂).nonneg, true_and, ne_comm (a := (0:ℝ))]
  change ((graphLaw _ hn₂).map (chartHalf s 0)).weight x ≠ 0 ↔ _
  rw [map_weight_ne_zero]
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hl := layer_feasible _ _ 0 y ((graphLaw_weight_ne_zero ..).mp hy)
    exact (Cuts.inj_iso _ _ (halfChart s).symm (chart_edges s) _).mp hl
  · intro hx
    have hl := (Cuts.inj_iso _ _ (halfChart s) (half_edges s) x).mp hx
    obtain ⟨y,hy,agree⟩ := extend_original _ _ 0 hp w hl
    refine ⟨y,(graphLaw_weight_ne_zero ..).mpr hy,funext fun i => ?_⟩
    change y ((site s i).1,(site s i).2,0) = x i
    simpa only [← show (halfChart s i) = ((site s i).1,(site s i).2,0) from rfl,
      Equiv.symm_apply_apply] using agree (site s i).1 (site s i).2

variable (v : Fin 3) (a : Fin 4) (hp : P3 ≤ p) (hp3 : p%4=3)
  (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)

private theorem positive_pair_of_extension (y : Fin 2 → I → ZMod p)
    (hy : ∀ j, y j ∈ injLabellings (ZMod p) (halfGraph (isRL v)))
    (hc : 0 < Hdense (fun i j => (component v a i j : ℝ)) (y 0) (y 1)) :
    0 < (rawPair v a hp hp3 w hn).weight (y 0, y 1) := by
  have pos (j) : 0 < (halfLaw hn).weight (y j) :=
    lt_of_le_of_ne ((halfLaw hn).nonneg _) ((graphLaw_weight_ne_zero ..).mpr (hy j)).symm
  exact mul_pos (mul_pos (pos 0) (pos 1)) (div_pos hc (component_normalizer_pos v a hp hp3 w hn))

/-- Either raw marginal has exactly the full feasible support of the half chart. -/
theorem raw_marginal_support (x : I → ZMod p) :
    let ν := rawPair v a hp hp3 w hn
    (0 < mX ν x ↔ x ∈ injLabellings (ZMod p) (halfGraph (isRL v))) ∧
    (0 < mY ν x ↔ x ∈ injLabellings (ZMod p) (halfGraph (isRL v))) := by
  let ν := rawPair v a hp hp3 w hn
  by_cases hx : x ∈ injLabellings (ZMod p) (halfGraph (isRL v))
  · obtain ⟨u,h0,hu,cu⟩ := component_extension v a 0 hp hp3 w hx
    obtain ⟨z,h1,hz,cz⟩ := component_extension v a 1 hp hp3 w hx
    have left := positive_pair_of_extension v a hp hp3 w hn u hu cu
    have right := positive_pair_of_extension v a hp hp3 w hn z hz cz
    rw [h0] at left
    rw [h1] at right
    exact ⟨⟨fun _ => hx, fun _ => sum_pos' (fun y _ => ν.nonneg (x,y)) ⟨u 1,mem_univ _,left⟩⟩,
      ⟨fun _ => hx, fun _ => sum_pos' (fun y _ => ν.nonneg (y,x)) ⟨z 0,mem_univ _,right⟩⟩⟩
  · have zero : (halfLaw hn).weight x = 0 := not_not.mp fun ne => hx ((graphLaw_weight_ne_zero ..).mp ne)
    simp [mX,mY,rawPair,zero,hx]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
