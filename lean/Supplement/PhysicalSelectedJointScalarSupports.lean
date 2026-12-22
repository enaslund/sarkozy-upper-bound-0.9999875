module

public import Supplement.PhysicalSelectedJointSeparatedAllocation

/-! The scale's compatible middle words are in bijection with a single
fixed finite family of assignments to the actual middle blocks. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.BlockSpecPaper Sarkozy.MainTarget Sarkozy.PartVLaws ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

def coarseFlag {J : Type} (s : J → MeanSupport.Coarse) (a : J) := decide (s a≠.inactive)

def coarseSites {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) :=
  univ.filter fun a => s a≠.inactive

theorem mask_of_flag {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) :
    activeMask (coarseFlag s)=coarseSites s := by
  ext a
  simp [activeMask,coarseFlag,coarseSites]

theorem fitting_iff_flag {J : Type} (f : J → Bool) (s : J → MeanSupport.Coarse) :
    MeanSupport.Fits f s ↔ f=coarseFlag s := by
  constructor
  · intro h
    funext a
    have hs := h a
    cases e : f a <;> cases t : s a <;> simp_all [coarseFlag]
  · rintro rfl a
    simp [coarseFlag]

private theorem multi_of_two {J : Type} [Fintype J] [DecidableEq J] (f : J → Bool)
    (h : 2≤(activeMask f).card) : f∈multiSiteSupports J := by
  classical
  apply mem_sdiff.mpr
  constructor
  · apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    rintro rfl
    simp [activeMask] at h
  · intro hm
    obtain ⟨a,_,e⟩ := mem_image.mp hm
    rw [←e] at h
    have eq : activeMask (markSite a)={a} := by
      ext b
      simp [activeMask,markSite]
    rw [eq,card_singleton] at h
    omega

private theorem scope_iff {J : Type} [Fintype J] [DecidableEq J] (s : J → MeanSupport.Coarse) (p : Prop) :
    (coarseFlag s∈multiSiteSupports J ∧ p ∧ 2≤(coarseSites s).card) ↔ p ∧ 2≤(coarseSites s).card := by
  exact ⟨And.right,fun h => ⟨multi_of_two (coarseFlag s) (by rw [mask_of_flag];exact h.2),h⟩⟩

noncomputable def patternsWith {J : Type} [Fintype J] (p q : J → Prop) := open Classical in univ.filter fun j => p j ∧ q j

private theorem first_condition {J : Type} [Fintype J] (p q : J → Prop) :
    ∀ j∈patternsWith p q,p j := by
  classical
  intro j hj
  unfold patternsWith at hj
  exact (mem_filter.mp hj).2.1

private theorem group_mask_sum {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
    (S : Finset J) (scope : J → Prop) (tag : K → J) (F : J → K → ℝ) :
    (open Classical in ∑ f∈S,if scope f then ∑ s∈univ.filter (fun s => f=tag s),F f s else 0)=
      (open Classical in ∑ s∈univ.filter (fun s => tag s∈S ∧ scope (tag s)),F (tag s) s) := by
  classical
  let W := S.filter scope
  have e : (∑ f∈S,if scope f then ∑ s∈univ.filter (fun s => f=tag s),F f s else 0)=
      ∑ f∈W,∑ s,if f=tag s then F f s else 0 := by
    simp only [W,sum_filter]
  rw [e,sum_comm,sum_filter]
  apply sum_congr rfl
  intro s _
  rw [sum_ite_eq']
  simp only [W,mem_filter]

noncomputable def scaleMiddlePatterns (L : ℕ) :=
  patternsWith (fun s : ScaleAtom L → MeanSupport.Coarse => MiddleSupport (coarseSites s)) (fun s => 2≤(coarseSites s).card)

theorem physical_coarse_mask_sum (L : ℕ) (F : (ScaleAtom L → Bool) → (ScaleAtom L → MeanSupport.Coarse) → ℝ) :
    (open Classical in ∑ f∈multiSiteSupports (ScaleAtom L),if CommonMiddleMask f then
      ∑ s∈compatibleMeanChoices f,F f s else 0) = ∑ s∈scaleMiddlePatterns L,F (coarseFlag s) s := by
  classical
  have eq (f : ScaleAtom L → Bool) : compatibleMeanChoices f=univ.filter (fun s => f=coarseFlag s) := by
    ext s
    simp only [compatibleMeanChoices,mem_filter,mem_univ,true_and,fitting_iff_flag]
  simp_rw [eq]
  rw [group_mask_sum]
  apply sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [scaleMiddlePatterns,patternsWith,mem_filter,mem_univ,true_and,CommonMiddleMask,mask_of_flag,powersetCard_nonempty]
  exact scope_iff s (MiddleSupport (coarseSites s))

def blockInjection (L : ℕ) : Blk ↪ ScaleAtom L := ⟨fun b => .inl (.inr b),fun _ _ h => Sum.inr.inj (Sum.inl.inj h)⟩

def extendMiddle (L : ℕ) (s : Blk → MeanSupport.Coarse) : ScaleAtom L → MeanSupport.Coarse
  | .inl (.inr b) => s b
  | .inl (.inl _) | .inr _ => .inactive

def restrictMiddle {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse) (b : Blk) := s (blockInjection L b)

theorem colourSites_extend (L : ℕ) (s : Blk → MeanSupport.Coarse) (p : MeanSupport.Coarse → Prop)
    [DecidablePred p] (off : ¬p .inactive) :
    (univ.filter fun a => p (extendMiddle L s a))=(univ.filter fun b => p (s b)).map (blockInjection L) := by
  ext a
  constructor
  · intro ha
    have hp := (mem_filter.mp ha).2
    rcases a with (q|b)|t
    · exact (off hp).elim
    · exact mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
    · exact (off hp).elim
  · intro ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩

theorem coarseSites_extend (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    coarseSites (extendMiddle L s)=(coarseSites s).map (blockInjection L) :=
  colourSites_extend L s (fun c => c≠.inactive) (fun h => h rfl)

noncomputable def fixedMiddlePatterns := open Classical in
  univ.filter fun s : Blk → MeanSupport.Coarse =>
    (∀ b∈coarseSites s,∃ i : Fin 33,blockSite b=.inl i) ∧ 2≤(coarseSites s).card

private theorem extend_condition (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    MiddleSupport (coarseSites (extendMiddle L s)) ↔ ∀ b∈coarseSites s,∃ i : Fin 33,blockSite b=.inl i := by
  rw [coarseSites_extend]
  constructor
  · intro h b hb
    obtain ⟨b',i,e,hs⟩ := h (blockInjection L b) (mem_map.mpr ⟨b,hb,rfl⟩)
    have e' : blockInjection L b=blockInjection L b' := e
    cases (blockInjection L).injective e'
    exact ⟨i,hs⟩
  · intro h a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    obtain ⟨i,hs⟩ := h b hb
    exact ⟨b,i,rfl,hs⟩

theorem mem_extend_patterns (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    extendMiddle L s∈scaleMiddlePatterns L ↔ s∈fixedMiddlePatterns := by
  classical
  simp only [scaleMiddlePatterns,patternsWith,fixedMiddlePatterns,mem_filter,mem_univ,true_and]
  rw [extend_condition,coarseSites_extend,card_map]

private theorem extend_restrict {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse) (h : MiddleSupport (coarseSites s)) :
    extendMiddle L (restrictMiddle s)=s := by
  funext a
  by_cases hm : a∈coarseSites s
  · obtain ⟨b,i,rfl,_⟩ := h a hm
    rfl
  · have hs : s a=.inactive := by simpa only [coarseSites,mem_filter,mem_univ,true_and,not_not] using hm
    rcases a with (q|b)|t
    · exact hs.symm
    · rfl
    · exact hs.symm

private theorem scope_of_pattern (L : ℕ) :
    ∀ s∈scaleMiddlePatterns L,MiddleSupport (coarseSites s) :=
  first_condition (fun s : ScaleAtom L → MeanSupport.Coarse => MiddleSupport (coarseSites s)) (fun s => 2≤(coarseSites s).card)

attribute [local irreducible] fixedMiddlePatterns scaleMiddlePatterns

/-- Every compatible assignment has a unique restriction to the physical
middle blocks. The fixed index set is independent of the density scale. -/
theorem scaleMiddlePatterns_sum (L : ℕ) (F : (ScaleAtom L → MeanSupport.Coarse) → ℝ) :
    (∑ s∈scaleMiddlePatterns L,F s)=∑ u∈fixedMiddlePatterns,F (extendMiddle L u) := by
  classical
  symm
  apply sum_bij (fun u _ => extendMiddle L u) (fun u hu => (mem_extend_patterns L u).mpr hu)
  · intro u _ v _ h
    exact congrArg restrictMiddle h
  · intro s hs
    have h := extend_restrict s (scope_of_pattern L s hs)
    exact ⟨restrictMiddle s,(mem_extend_patterns L _).mp (by rw [h];exact hs),h⟩
  · intro _ _
    rfl

end Sarkozy.RecordInduction.Selected.Repair
