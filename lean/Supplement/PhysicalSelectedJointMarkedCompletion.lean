module

public import Supplement.PhysicalSelectedJointRepeatedBlocks

/-! Completion of ordered marked matching positions. Each marked position
uses its own arm charge and is removed before the next mark is chosen. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function

variable {J : Type} [Fintype J] [DecidableEq J]

def removeMatching (a : J) (s : J → MeanSupport.Coarse) := Function.update s a .inactive

theorem remove_matching_sets (a : J) (s : J → MeanSupport.Coarse) (ha : s a=.matching) :
    foldMask (removeMatching a s)=foldMask s ∧ matchingMask (removeMatching a s)=(matchingMask s).erase a ∧
      genericMask (removeMatching a s)=genericMask s := by
  have mf (t : J → MeanSupport.Coarse) (b : J) : b∈foldMask t ↔ t b=.fold := by simp [foldMask]
  have mm (t : J → MeanSupport.Coarse) (b : J) : b∈matchingMask t ↔ t b=.matching := by simp [matchingMask]
  have mg (t : J → MeanSupport.Coarse) (b : J) : b∈genericMask t ↔ t b=.generic := by simp [genericMask]
  refine ⟨?_,?_,?_⟩ <;> ext b <;> simp only [mf,mm,mg,mem_erase,removeMatching]
  all_goals by_cases h : b=a
  all_goals first | (subst b; simp [ha]) | simp [h]

theorem remove_matching_degrees (a : J) (s : J → MeanSupport.Coarse) (ha : s a=.matching) :
    patternDegrees (removeMatching a s)=((patternDegrees s).1,(patternDegrees s).2.1-1,(patternDegrees s).2.2) := by
  obtain ⟨hf,hm,hg⟩ := remove_matching_sets a s ha
  have ha₀ : a∈matchingMask s := mem_filter.mpr ⟨mem_univ a,ha⟩
  simp only [patternDegrees,hf,hm,hg,card_erase_of_mem ha₀]

noncomputable def markedMonomial (x v g : J → ℝ) (r : ℕ) (s : J → MeanSupport.Coarse) : ℝ :=
  match r with
  | 0 => patternMonomial x v g s
  | r+1 => ∑ a∈matchingMask s,x a*markedMonomial x v g r (removeMatching a s)

omit [Fintype J] in
private theorem remove_inj {a : J} {s t : J → MeanSupport.Coarse} (hs : s a=.matching) (ht : t a=.matching)
    (he : removeMatching a s=removeMatching a t) : s=t := by
  funext b
  by_cases h : b=a
  · exact h ▸ hs.trans ht.symm
  · simpa only [removeMatching,Function.update_of_ne h] using congrFun he b

private theorem mark_sum (W : Finset (J → MeanSupport.Coarse)) (x : J → ℝ) (F : (J → MeanSupport.Coarse) → ℝ) :
    (∑ s∈W,∑ a∈matchingMask s,x a*F (removeMatching a s))=
      ∑ a,x a*∑ s∈W.filter (fun s => s a=.matching),F (removeMatching a s) := by
  simp only [matchingMask,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro s _
  split_ifs <;> simp

/-- The repeated-label cost of r ordered marks. Since invariant and arm
charges are separate resources, no maximal matching ratio enters. -/
theorem marked_degree_bound (x v g : J → ℝ) (hx : ∀ a,0≤x a) (hv : ∀ a,0≤v a) (hg : ∀ a,0≤g a)
    (r : ℕ) (W : Finset (J → MeanSupport.Coarse)) (k n j : ℕ)
    (degree : ∀ s∈W,patternDegrees s=(k,n,j)) :
    (∑ s∈W,markedMonomial x v g r s)≤(∑ a,x a)^r*completedPattern (∑ a,x a) (∑ a,v a) (∑ a,g a) (k,n-r,j) := by
  classical
  induction r generalizing W n with
  | zero =>
    simp only [pow_zero,one_mul,Nat.sub_zero,markedMonomial]
    have all : W.filter (fun s => patternDegrees s=(k,n,j))=W := filter_eq_self.mpr degree
    simpa only [all] using one_pattern_degree W x v g hx hv hg (k,n,j)
  | succ r ih =>
    simp only [markedMonomial,mark_sum]
    let X := ∑ a,x a
    let V := ∑ a,v a
    let G := ∑ a,g a
    let Z := X^r*completedPattern X V G (k,n-(r+1),j)
    have row (a : J) : (∑ s∈W.filter (fun s => s a=.matching),markedMonomial x v g r (removeMatching a s))≤Z := by
      let W₀ := W.filter fun s => s a=.matching
      have inj : Set.InjOn (removeMatching a) (W₀ : Set (J → MeanSupport.Coarse)) := fun _ hs _ ht =>
        remove_inj (mem_filter.mp hs).2 (mem_filter.mp ht).2
      have deg (t) (ht : t∈W₀.image (removeMatching a)) : patternDegrees t=(k,n-1,j) := by
        obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
        rw [remove_matching_degrees a s (mem_filter.mp hs).2,degree s (mem_filter.mp hs).1]
      have h := ih (W₀.image (removeMatching a)) (n-1) deg
      rw [sum_image inj] at h
      have e : n-1-r=n-(r+1) := by omega
      simpa only [e] using h
    have h := sum_le_sum (s:=(univ:Finset J)) fun a _ => mul_le_mul_of_nonneg_left (row a) (hx a)
    apply h.trans_eq
    rw [←sum_mul,pow_succ]
    dsimp only [Z,X,V,G]
    ring

/-- Marking a position replaces its invariant factor v by the site's
own arm factor x. The other sites retain their chosen prices. -/
theorem one_mark_factor (x v g z : J → ℝ) (hz : ∀ a,x a=v a*z a)
    (s : J → MeanSupport.Coarse) (a : J) (ha : a∈matchingMask s) :
    x a*patternMonomial x v g (removeMatching a s)=patternMonomial x v g s*z a := by
  obtain ⟨hf,hm,hg⟩ := remove_matching_sets a s (mem_filter.mp ha).2
  have he := prod_erase_mul (matchingMask s) v ha
  rw [patternMonomial,patternMonomial,hf,hm,hg,hz a,←he]
  ring

theorem marked_one_eq (x v g z : J → ℝ) (hz : ∀ a,x a=v a*z a) (s : J → MeanSupport.Coarse) :
    markedMonomial x v g 1 s=patternMonomial x v g s*(∑ a∈matchingMask s,z a) := by
  rw [markedMonomial,mul_sum]
  exact sum_congr rfl fun a ha => one_mark_factor x v g z hz s a ha

theorem marked_two_eq (x v g z : J → ℝ) (hz : ∀ a,x a=v a*z a) (s : J → MeanSupport.Coarse) :
    markedMonomial x v g 2 s=patternMonomial x v g s*(∑ a∈matchingMask s,∑ b∈(matchingMask s).erase a,z a*z b) := by
  rw [markedMonomial,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [marked_one_eq x v g z hz,←mul_assoc,one_mark_factor x v g z hz s a ha,
    (remove_matching_sets a s (mem_filter.mp ha).2).2.1,←mul_sum,mul_assoc]

end Sarkozy.RecordInduction.Selected.Repair
