module

public import Supplement.PhysicalSelectedJointStrongFoldCore

/-! The strong two-layer field moment used by the density-sensitive
restoration, with the excluded part of the actual fold calculated on its
native core and ordered-distinct middle pair. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle.StrongFold

open Finset Function Sarkozy.L20Cap Sarkozy.DensityUpgrade Sarkozy.PartV Sarkozy.Interpolation

private theorem residual {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}
    (A B : FiniteLaw (Fin d → X)) {t : ℝ} (ht : 0 < 1-t) (h : ∀ x,t*B.weight x ≤ A.weight x)
    (hu : conditioningUniformCoords A.weight)
    (he : ∀ v c,∑ x ∈ univ.filter (fun x : Fin d → X => x v=c),B.weight x =
      ∑ x ∈ univ.filter (fun x : Fin d → X => x v=c),A.weight x) :
    ∃ ρ : FiniteLaw (Fin d → X), conditioningUniformCoords ρ.weight ∧
      ∀ x,A.weight x=t*B.weight x+(1-t)*ρ.weight x := by
  let ρ : FiniteLaw (Fin d → X) := {
    weight x := (A.weight x-t*B.weight x)/(1-t)
    nonneg x := div_nonneg (sub_nonneg.mpr (h x)) ht.le
    total := by rw [←sum_div,sum_sub_distrib,←mul_sum,A.total,B.total,mul_one,div_self ht.ne'] }
  refine ⟨ρ,?_,?_⟩
  · intro v c
    change (∑ x ∈ univ.filter _,(A.weight x-t*B.weight x)/(1-t))=_
    rw [←sum_div,sum_sub_distrib,←mul_sum,he,hu]
    field_simp
  · intro x
    dsimp only [ρ]; field_simp; ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Nonempty (CoreT F)] [Nonempty (PairT F)]

private theorem good_weight (h6 : 6 ≤ Fintype.card F) (x : Fin 6 → F) :
    prob (base F) Avoid * (law h6).weight x ≤ ((base F).map pack).weight x := by
  let t := prob (base F) Avoid
  have ht : 0<t := hP_pos h6
  rw [law,map_weight_eq,map_weight_eq,mul_sum]
  apply sum_le_sum; intro z _
  change t*(if Avoid z then (base F).weight z/t else 0) ≤ (base F).weight z
  split_ifs
  · apply le_of_eq; field_simp
  · rw [mul_zero]; exact (base F).nonneg z

private theorem marginal (hm : quadraticChar F (-1) = -1) (h6 : 6 ≤ Fintype.card F) (k : Fin 6) (a : F) :
    ∑ x ∈ univ.filter (fun x : Fin 6 → F => x k=a),(law h6).weight x =
      ∑ x ∈ univ.filter (fun x : Fin 6 → F => x k=a),((base F).map pack).weight x := by
  let f (x : Fin 6 → F) : ℝ := if x k=a then 1 else 0
  have hmarg (μ : FiniteLaw (Fin 6 → F)) : ∑ x ∈ univ.filter (fun x => x k=a),μ.weight x=μ.expect f := by
    simp only [sum_filter,FiniteLaw.expect,f,mul_ite,mul_one,mul_zero]
  rw [hmarg,hmarg,law,FiniteLaw.expect_map,FiniteLaw.expect_map,base,FiniteLaw.expect_product]
  obtain ⟨i,rfl⟩ | ⟨i,rfl⟩ := Fin.addCases (m:=4) (n:=2)
    (motive:=fun k => (∃ i : Fin 4,k=Fin.castAdd 2 i) ∨ (∃ i : Fin 2,k=Fin.natAdd 4 i))
    (fun i => Or.inl ⟨i,rfl⟩) (fun i => Or.inr ⟨i,rfl⟩) k
  · change (L20Cap.halfLaw h6).expect (fun z => if pack z (Fin.castAdd 2 i)=a then 1 else 0) = _
    simp only [f,Function.comp_apply,pack,Fin.append_left,FiniteLaw.expect_const]
    exact halfLaw_core_marginal h6 (fun c => if c.val i=a then 1 else 0)
  · change (L20Cap.halfLaw h6).expect (fun z => if pack z (Fin.natAdd 4 i)=a then 1 else 0) = _
    simp only [f,Function.comp_apply,pack,Fin.append_right,FiniteLaw.expect_const]
    exact halfLaw_pair_marginal hm h6 (fun b => if ![b.val.1,b.val.2] i=a then 1 else 0)

/-- Unit mixed field L^(5/2) on the actual six-label two-layer fold. -/
theorem physical_field (hm : quadraticChar F (-1) = -1) (hp : 2^18 ≤ Fintype.card F) :
    conditioningUnitMixed (law ((by decide : 6≤2^18).trans hp)).weight (5/2) := by
  let p : ℝ := Fintype.card F
  have hp' : (2:ℝ)^18 ≤ p := by dsimp [p]; exact_mod_cast hp
  have h6 : 6 ≤ Fintype.card F := (by decide : 6≤2^18).trans hp
  let t := prob (base F) Avoid
  have hnum : t=(p-4)*(p-5)/(p*(p-1)) := hP_eq
  have hpos : 0<p*(p-1) := by nlinarith only [hp',sq_nonneg (p-1)]
  have hη : 0<1-t := by rw [hnum,lt_sub_iff_add_lt,zero_add,div_lt_one hpos]; nlinarith only [hp']
  have hη8 : 1-t≤8/p := by
    have hp0 : 0<p := lt_of_lt_of_le (by norm_num) hp'
    have h1 : 0<p-1 := by linarith only [hp']
    have he : 1-(p-4)*(p-5)/(p*(p-1))=(8*p-20)/(p*(p-1)) := by field_simp; ring
    rw [hnum,he,div_le_div_iff₀ hpos hp0]
    nlinarith only [hp0]
  have h01 := core_pair hm 0 1 (by decide) wPair_swap01
  have h23 := core_pair hm 2 3 (by decide) wPair_swap23
  have hpair := distinctPair_uniformCoords (Fintype.one_lt_card (α:=F))
  have hu0 := uniformCoords_prod (core F).weight (distinctPair F) (uniformCoords_of_pairs _ _ hpair h01 h23)
    hpair (core F).total (uniformCoords_sum_one hpair 0)
  have hu : conditioningUniformCoords ((base F).map pack).weight := by
    intro v c; simpa only [base_weight] using hu0 v c
  obtain ⟨ρ,hρ,hmix⟩ := residual ((base F).map pack) (law h6) hη (good_weight h6) hu (marginal hm h6)
  refine strongF_two_layer_distinct_proved (Fintype.one_lt_card (α:=F)) hp' le_rfl (core F).weight (core F).nonneg
    h01 h23 (law h6).weight ρ.weight (law h6).nonneg (law h6).total ρ.nonneg ρ.total hη.le hη8 (fun x => ?_) hρ
  rw [←base_weight,show 1-(1-t)=t by ring]
  exact hmix x

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle.StrongFold
