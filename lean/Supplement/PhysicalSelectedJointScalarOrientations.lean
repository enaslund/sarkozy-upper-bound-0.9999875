module

public import Supplement.PhysicalSelectedJointSeparatedAllocation

/-! Exact summation of the physical orientation prices in each coarse
assignment. A marked matching pair sees equally many aligned and split
orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.Allocation Sarkozy.ClassData

variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def meanOrientations (σ : J → MeanSupport.Coarse) :=
  open Classical in univ.filter (MeanOrientationFits σ)

private def meanOrientedSites (σ : J → MeanSupport.Coarse) := foldMask σ ∪ matchingMask σ

private theorem mem_arms (σ : J → MeanSupport.Coarse) (a : J) :
    a ∈ meanOrientedSites σ ↔ σ a=.fold ∨ σ a=.matching := by
  simp only [meanOrientedSites,foldMask,matchingMask,mem_union,mem_filter,mem_univ,true_and]

private theorem zero_off (σ : J → MeanSupport.Coarse) (a : J) (h : a ∉ meanOrientedSites σ) :
    σ a=.inactive ∨ σ a=.generic := by
  rw [mem_arms,not_or] at h
  cases e : σ a <;> simp_all

private noncomputable def activeOrientationEquiv (σ : J → MeanSupport.Coarse) :
    ↥(meanOrientations σ) ≃ (↥(meanOrientedSites σ) → Fin 2) := by
  classical
  let extend (u : ↥(meanOrientedSites σ) → Fin 2) (a : J) := if h : a∈meanOrientedSites σ then u ⟨a,h⟩ else 0
  have fits (u) : MeanOrientationFits σ (extend u) := by
    intro a h
    apply dite_eq_right
    intro ha
    have hs := (mem_arms σ a).mp ha
    rcases h with hi|hi <;> rcases hs with hf|hf <;> cases hi.symm.trans hf
  refine ⟨fun j a => j.val a.val,fun u => ⟨extend u,mem_filter.mpr ⟨mem_univ _,fits u⟩⟩,?_,?_⟩
  · intro j
    apply Subtype.ext
    funext a
    change (if h : a∈meanOrientedSites σ then j.val a else 0)=j.val a
    by_cases ha : a∈meanOrientedSites σ
    · exact dite_eq_left ha
    · rw [dite_eq_right ha]
      exact ((mem_filter.mp j.property).2 a (zero_off σ a ha)).symm
  · intro u
    funext a
    exact dite_eq_left a.property

theorem meanOrientations_card (σ : J → MeanSupport.Coarse) :
    (meanOrientations σ).card=2^((foldMask σ).card+(matchingMask σ).card) := by
  classical
  have hd : Disjoint (foldMask σ) (matchingMask σ) := by
    apply disjoint_left.mpr
    intro a hf hm
    cases (mem_filter.mp hf).2.symm.trans (mem_filter.mp hm).2
  have h := Fintype.card_congr (activeOrientationEquiv σ)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe (meanOrientedSites σ),Fintype.card_coe (meanOrientations σ),
    meanOrientedSites,card_union_of_disjoint hd] at h
  exact h

private def switchMeanOrientation (a : J) (j : J → Fin 2) (x : J) :=
  if x=a then Equiv.swap (0:Fin 2) 1 (j x) else j x

omit [Fintype J] in
private theorem switch_twice (a : J) (j : J → Fin 2) :
    switchMeanOrientation a (switchMeanOrientation a j)=j := by
  funext x
  by_cases h : x=a <;> simp [switchMeanOrientation,h]

private theorem switch_mem (σ : J → MeanSupport.Coarse) {a : J} (hm : σ a=.matching)
    (j : J → Fin 2) (hj : j∈meanOrientations σ) : switchMeanOrientation a j∈meanOrientations σ := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro x hx
  have h : x≠a := by
    rintro rfl
    rcases hx with he|he <;> cases hm.symm.trans he
  rw [switchMeanOrientation,ite_eq_right h]
  exact (mem_filter.mp hj).2 x hx

private theorem price_swap (a b : Fin 2) :
    (matchingWordCostQ (a==b):ℝ)+(matchingWordCostQ ((Equiv.swap 0 1 a)==b):ℝ)=(wQ 12:ℝ)+(wQ 13:ℝ) := by
  fin_cases a <;> fin_cases b <;> norm_num [matchingWordCostQ,Equiv.swap_apply_def,add_comm]

/-- Each actual marked matching pair gets the arithmetic mean of its
two physical class prices. This uses its own orientation reversal. -/
theorem mean_pair_orientation_sum (σ : J → MeanSupport.Coarse) (a b : matchingMask σ) (hne : a≠b) :
    (∑ j∈meanOrientations σ,(matchingWordCostQ (j a==j b):ℝ))=
      ((meanOrientations σ).card:ℝ)*(((wQ 12:ℝ)+(wQ 13:ℝ))/2) := by
  classical
  let W := meanOrientations σ
  let P (j : J → Fin 2) : ℝ := matchingWordCostQ (j a==j b)
  let flip := switchMeanOrientation a.val
  have hmem : ∀ j∈W,flip j∈W := switch_mem σ (mem_filter.mp a.property).2
  have hi : ∀ j,flip (flip j)=j := switch_twice a.val
  have e : (∑ j∈W,P j)=∑ j∈W,P (flip j) := by
    apply sum_bij (fun j _ => flip j) hmem
    · intro j _ k _ he
      exact (hi j).symm.trans ((congrArg flip he).trans (hi k))
    · intro k hk
      exact ⟨flip k,hmem k hk,hi k⟩
    · intro j _
      rw [hi]
  have hba : b.val≠a.val := fun h => hne (Subtype.ext h.symm)
  have hp (j : J → Fin 2) : P j+P (flip j)=(wQ 12:ℝ)+(wQ 13:ℝ) := by
    simpa only [P,flip,switchMeanOrientation,ite_eq_left rfl,ite_true,ite_eq_right hba] using price_swap (j a) (j b)
  have hs := sum_congr (s₁:=W) rfl (fun j _ => hp j)
  rw [sum_add_distrib,←e,sum_const,nsmul_eq_mul] at hs
  change (∑ j∈W,P j)=(W.card:ℝ)*_
  linarith only [hs]

/-- The charge on all marked matching pairs, after summing every compatible
orientation exactly once. -/
theorem matchingWordSum_orientations (σ : J → MeanSupport.Coarse) (z : matchingMask σ → ℝ) :
    (∑ j∈meanOrientations σ,matchingWordSum z (fun a => j a.val))=
      (meanOrientations σ).card*((((wQ 12:ℝ)+(wQ 13:ℝ))/2)*secondSum z) := by
  classical
  let W := meanOrientations σ
  let m := ((wQ 12:ℝ)+(wQ 13:ℝ))/2
  let c (j : J → Fin 2) (a b : matchingMask σ) : ℝ := matchingWordCostQ (j a==j b)
  change (∑ j∈W,(∑ a,∑ b∈univ.erase a,c j a b*(z a*z b))/2)=(W.card:ℝ)*(m*secondSum z)
  rw [←sum_div,sum_comm,secondSum_ordered]
  have row (a : matchingMask σ) : (∑ j∈W,∑ b∈univ.erase a,c j a b*(z a*z b))=
      ((W.card:ℝ)*m)*(∑ b∈univ.erase a,z a*z b) := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [←sum_mul]
    exact congrArg (fun t : ℝ => t*(z a*z b)) (mean_pair_orientation_sum σ a b (mem_erase.mp hb).1.symm)
  simp_rw [row]
  rw [←mul_sum]
  ring

end Sarkozy.RecordInduction.Selected.Repair
