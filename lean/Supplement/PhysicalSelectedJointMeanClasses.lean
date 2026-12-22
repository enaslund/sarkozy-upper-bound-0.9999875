module

public import Supplement.PhysicalSelectedJointMeanFibres

/-! Exact booking of the matching, odd-fold and even-fold word families
at each physically realized assignment of coarse letters. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MeanSupport

open Finset Function Sarkozy.TheoremC ChosenMiddle

variable {J : Type} [Fintype J] [DecidableEq J]

def coarseCount (f : J → Bool) (σ : J → Coarse) (c : Coarse) := (univ.filter fun a => f a && (σ a==c)).card

omit [DecidableEq J] in
private theorem letter_counts (f : J → Bool) (τ : J → MeanLetter) :
    count f τ (· == .fold)=coarseCount f (visible f τ) .fold ∧
    count f τ (fun t => t==.eadd || t==.hdiag || t==.matching)=coarseCount f (visible f τ) .matching := by
  constructor <;> apply congrArg Finset.card <;> apply filter_congr <;> intro a _ <;>
    cases h : f a <;> cases ht : τ a <;> simp [visible,coarse,h,ht]

omit [DecidableEq J] in
private theorem no_foreign (f : J → Bool) (τ : J → MeanLetter) (fit : Fits f (visible f τ)) :
    count f τ (· == .other)=0 := by
  change (univ.filter (fun a => f a && (τ a==.other))).card=0
  rw [card_eq_zero,filter_eq_empty_iff]
  intro a _ h
  obtain ⟨hf,ht⟩ := Bool.and_eq_true_iff.mp h
  have hτ : τ a=.other := beq_iff_eq.mp ht
  have hv : visible f τ a=.inactive := by simp [visible,coarse,hf,hτ]
  exact Bool.noConfusion (hf.symm.trans ((fit a).mp hv))

omit [DecidableEq J] in
private theorem qzero (f : J → Bool) (τ : J → MeanLetter) : count f τ (· == .matching)=0 ↔ noQ f τ := by
  simp [count,noQ,Finset.filter_eq_empty_iff]

omit [DecidableEq J] in
private theorem polarized_counts (f : J → Bool) (τ : J → MeanLetter) (h : polarized f τ) :
    count f τ (· == .fold)=0 ∧ noQ f τ := by
  constructor
  · unfold count
    rw [card_eq_zero,filter_eq_empty_iff]
    intro a _ hh
    obtain ⟨hf,ht⟩ := Bool.and_eq_true_iff.mp hh
    rcases h a hf with he|he <;> simp only [he] at ht <;> contradiction
  · intro a hf he
    rcases h a hf with h'|h' <;> rw [he] at h' <;> contradiction

omit [DecidableEq J] in
private theorem family_matching (f : J → Bool) (τ : J → MeanLetter) (σ : J → Coarse) (hv : visible f τ=σ)
    (hf : Fits f σ) (hk : coarseCount f σ .fold=0) (hn : 2≤coarseCount f σ .matching) :
    family f τ=.matching ↔ ¬noQ f τ := by
  classical
  subst σ
  obtain ⟨hK,hN⟩ := letter_counts f τ
  have h0 := no_foreign f τ hf
  by_cases hq : noQ f τ
  · have hq' := (qzero f τ).mpr hq
    by_cases h : polarized f τ <;> simp [family,h,h0,hq',hK,hk,hq]
  · have hq' : count f τ (· == .matching)≠0 := fun e => hq ((qzero f τ).mp e)
    have h : ¬polarized f τ := fun hp => hq ((polarized_counts f τ hp).2)
    simp [family,h,h0,hq',hK,hN,hk,hn,hq]

omit [DecidableEq J] in
private theorem family_odd (f : J → Bool) (τ : J → MeanLetter) (σ : J → Coarse) (hv : visible f τ=σ)
    (hf : Fits f σ) (hk : coarseCount f σ .fold=1 ∨ coarseCount f σ .fold=3 ∨ coarseCount f σ .fold=5)
    (hn : 1≤coarseCount f σ .matching) : family f τ=.odd := by
  classical
  subst σ
  obtain ⟨hK,hN⟩ := letter_counts f τ
  have h0 := no_foreign f τ hf
  have hp : ¬polarized f τ := fun h => by have := (polarized_counts f τ h).1;omega
  have hnz : coarseCount f (visible f τ) .fold≠0 := by omega
  simp [family,hp,h0,hK,hN,hnz,hk,hn]

omit [DecidableEq J] in
private theorem family_even (f : J → Bool) (τ : J → MeanLetter) (σ : J → Coarse) (hv : visible f τ=σ)
    (hf : Fits f σ) (hk : coarseCount f σ .fold=2 ∨ coarseCount f σ .fold=4 ∨ coarseCount f σ .fold=6) :
    family f τ=.even := by
  classical
  subst σ
  obtain ⟨hK,hN⟩ := letter_counts f τ
  have h0 := no_foreign f τ hf
  have hp : ¬polarized f τ := fun h => by have := (polarized_counts f τ h).1;omega
  rcases hk with h|h|h <;> simp [family,hp,h0,hK,h]

omit [DecidableEq J] [Fintype J] in
private theorem allowed_iff (f : J → Bool) (τ : J → MeanLetter) (σ : J → Coarse) (emptyQ : Bool) :
    (∀ a,room f σ emptyQ a (τ a)) ↔ visible f τ=σ ∧ (emptyQ=true → noQ f τ) := by
  constructor
  · intro h
    exact ⟨funext fun a => (h a).1,fun hq a => (h a).2 hq⟩
  · rintro ⟨he,hq⟩ a
    exact ⟨congrFun he a,fun h => hq h a⟩

variable {X : J → Type} [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]

noncomputable def assigned (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (f : J → Bool) (σ : J → Coarse) (F : (∀ a,X a) → ℝ) (c : Family) := open Classical in
  ∑ τ∈univ.filter (fun τ => visible f τ=σ ∧ family f τ=c),value μ p f τ F

theorem assigned_sum (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (f : J → Bool) (F : (∀ a,X a) → ℝ) (c : Family) : (∑ σ,assigned μ p f σ F c)=amount μ p f F c := by
  classical
  have eq (σ : J → Coarse) : univ.filter (fun τ => visible f τ=σ ∧ family f τ=c)=
      (univ.filter fun τ => family f τ=c).filter (fun τ => visible f τ=σ) := by ext τ;simp [and_comm]
  unfold assigned amount
  simp only [eq]
  exact sum_fiberwise_of_maps_to (s:=univ.filter fun τ => family f τ=c) (t:=(univ : Finset (J → Coarse))) (g:=visible f)
    (fun _ _ => mem_univ _) (fun τ => value μ p f τ F)

theorem matching_assigned (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (f : J → Bool) (σ : J → Coarse) (fit : Fits f σ) (hk : coarseCount f σ .fold=0) (hn : 2≤coarseCount f σ .matching)
    (F : (∀ a,X a) → ℝ) :
    assigned μ p f σ F .matching=fibreSum μ p f σ false F-fibreSum μ p f σ true F := by
  classical
  simp only [assigned,fibreSum,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro τ _
  simp only [allowed_iff,Bool.false_eq_true,false_implies,true_implies,and_true]
  by_cases hv : visible f τ=σ
  · have hh := family_matching f τ σ hv fit hk hn
    by_cases hq : noQ f τ <;> simp [hv,hh,hq]
  · simp [hv]

theorem full_assigned (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (f : J → Bool) (σ : J → Coarse) (fit : Fits f σ) (F : (∀ a,X a) → ℝ) (c : Family)
    (hc : (c=.odd ∧ (coarseCount f σ .fold=1 ∨ coarseCount f σ .fold=3 ∨ coarseCount f σ .fold=5) ∧
      1≤coarseCount f σ .matching) ∨ (c=.even ∧ (coarseCount f σ .fold=2 ∨ coarseCount f σ .fold=4 ∨ coarseCount f σ .fold=6))) :
    assigned μ p f σ F c=fibreSum μ p f σ false F := by
  classical
  simp only [assigned,fibreSum,sum_filter]
  apply sum_congr rfl
  intro τ _
  simp only [allowed_iff,Bool.false_eq_true,false_implies,and_true]
  by_cases hv : visible f τ=σ
  · have he : family f τ=c := by
      rcases hc with ⟨rfl,hk,hn⟩|⟨rfl,hk⟩
      · exact family_odd f τ σ hv fit hk hn
      · exact family_even f τ σ hv fit hk
    simp [hv,he]
  · simp [hv]

end Sarkozy.RecordInduction.Selected.Repair.MeanSupport
