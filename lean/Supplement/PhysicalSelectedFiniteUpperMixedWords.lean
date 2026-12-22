module

public import Sarkozy.OpsVariance.Restoration
public import Supplement.PhysicalSelectedFiniteUpperGram
public import Supplement.PhysicalSelectedFiniteUpperParity
public import Supplement.PhysicalSelectedJointMeanSupport

/-! Split the retained positive upper credit first by exact upper record and
orientation, then by disjoint middle supports. The middle increment includes
the reserved Gram terms after changing the exterior from Ñ₀ to μ. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordInduction.Production
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.BracketEnergy Sarkozy.OpsVariance

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 blocks paperTail

/-- Selected middle blocks consist of the fixed block coordinates outside the upper set. -/
noncomputable def middleSites (L : ℕ) := blockSites L \ sites L

attribute [local irreducible] sites blockSites marked masks words
attribute [local irreducible] middleSites

/-- External factors for a specified upper word: its actual weighted CP4
diagonal on changes, μ on middle blocks, and Ñ₀ at every other atom. -/
noncomputable def outside (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (a : ScaleAtom L) : AtomLaw L a :=
  entryFactor (if a ∈ middleSites L then (productionData H).R.law paperTail L a else (productionData H).GB.N₀ L a)
    (letter H .left L a) (ω a)

theorem outside_positive (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (a : ScaleAtom L) :
    reservedCut.Positive (outside H L ω a) := by
  cases hw : ω a with
  | none =>
    simp only [outside,hw,entryFactor]
    split
    · exact (productionData H).law_positive (Or.inr (Or.inr rfl)) L a
    · exact N₀_positive (D:=productionData H) L a
  | some k =>
    simp only [outside,hw,entryFactor,letter]
    split
    · exact (EnvelopesPaper.positive_of_nonneg_diagonal ((productionData H).CL.D_prob L a k.1 k.2).1
        ((productionData H).CL.D_diag L a k.1 k.2)).smul ((productionData H).CL.πt_nonneg L a k.1 k.2)
    · exact Variance.positive_zero _

private noncomputable def evaluate {X : Type} [Fintype X] (F : X → ℝ) : SlotMeasure X →ₗ[ℝ] ℝ where
  toFun K := diagonalIntegral K F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evaluate_apply {X : Type} [Fintype X] (F : X → ℝ) (K : SlotMeasure X) :
    evaluate F K = diagonalIntegral K F := rfl

private theorem masked_eval {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)] (s : Finset J) (N Q : ∀ a,SlotMeasure (X a))
    (F : (∀ a,X a) → ℝ) :
    evaluate F (tensorLaw (fun a => N a + if a ∈ s then Q a else 0)) =
      ∑ f ∈ masks s,supportEnergy N Q F f := by
  classical
  rw [masked_tensor_sum]
  simp only [masks,supportEnergy,evaluate_apply]

private theorem positive_expansion {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)] (s u : Finset J) (N Q : ∀ a,SlotMeasure (X a))
    (F : (∀ a,X a) → ℝ) :
    (∑ f ∈ marked s u,supportEnergy N Q F f) =
      evaluate F (tensorLaw fun a => N a + if a ∈ s then Q a else 0) -
        evaluate F (tensorLaw fun a => N a + if a ∈ s \ u then Q a else 0) := by
  rw [marked_expansion]
  simp only [supportEnergy,evaluate_apply]

private theorem upper_changes (left : Bool) (L : ℕ) (a : ScaleAtom L) :
    (if a ∈ sites L then retainedMeanIncrement H left L a else 0) =
      ∑ t,(letter H .left L a t .sym+letter H .left L a t .skew) := by
  by_cases ha : a ∈ sites L
  · obtain ⟨u,_,rfl⟩ := mem_map.mp (show a∈univ.map (upperAtom L) by simpa only [sites] using ha)
    have hs : jointSite (upperAtom L u) = some false := by
      change some (blockSite u.2.val).isLeft = some false
      rw [site u]
      rfl
    simp only [ha,ite_true,letter,retainedMeanIncrement,hs,Option.elim_some,Bool.false_eq_true,ite_false]
    cases left
    · exact (matching_upper_eq H L u).2
    · exact (matching_upper_eq H L u).1
  · simp only [ha,ite_false,letter,add_zero,sum_const_zero]

section Product
variable {J : Type} [Fintype J] [DecidableEq J] {X T : J → Type}
  [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)] [∀ a,Fintype (T a)] [∀ a,DecidableEq (T a)]

/-- Rearrange the positive product, first by its exact upper word and next
by the other marked positions. Only distinct indices occur at either step. -/
private theorem mixed_product (s u : Finset J) (hu : u ⊆ s) (N Q μ K : ∀ a,SlotMeasure (X a))
    (k : ∀ a,T a → ChangeType → SlotMeasure (X a)) (F : (∀ a,X a) → ℝ)
    (letters : ∀ a, (if a∈u then Q a else 0) = ∑ t,(k a t .sym+k a t .skew))
    (off : ∀ a, a∉u → ∀ t e,k a t e=0)
    (change : ∀ a,N a+Q a=μ a+K a) (W : Finset (Choice T))
    (memW : ∀ ω,ω∈W ↔ ω≠Choice.empty ∧ ω.support ⊆ u)
    (m : Finset J) (memM : ∀ a,a∈m ↔ a∈s ∧ a∉u)
    (ext : Choice T → ∀ a, SlotMeasure (X a))
    (hext : ∀ ω a, ext ω a = entryFactor (if a∈m then μ a else N a) (k a) (ω a)) :
    (∑ f∈marked s u,supportEnergy N Q F f) =
      ∑ ω∈W, ∑ f∈masks m, supportEnergy (ext ω) K F f := by
  classical
  have hW : W=(univ.erase Choice.empty).filter fun ω => ω.support ⊆ u := by
    ext ω
    simp only [memW,mem_filter,mem_erase,mem_univ,and_true]
  have hm : m=s\u := by ext a; rw [memM,mem_sdiff]
  subst m
  let A (a) := N a + if a∈s then Q a else 0
  let C (a) := N a + if a∈s\u then Q a else 0
  have site (a) : A a=C a+∑ t,(k a t .sym+k a t .skew) := by
    rw [←letters]
    by_cases h : a∈u
    · simp [A,C,h,hu h]
    · simp [A,C,h]
  have main := positive_expansion s u N Q F
  change _ = evaluate F (tensorLaw A) - evaluate F (tensorLaw C) at main
  rw [main,←map_sub,tensorLaw_sub_eq_sum site,map_sum,filter_ne',hW,sum_filter]
  apply sum_congr rfl
  intro ω _
  by_cases h : ω.support ⊆ u
  · rw [ite_eq_left h]
    have z (a) : entryFactor (C a) (k a) (ω a) = ext ω a + if a∈s\u then K a else 0 := by
      by_cases ha : a∈s\u
      · have hn : ω a=none := by
          cases he : ω a with
          | none => rfl
          | some q => exact False.elim ((mem_sdiff.mp ha).2 (h (mem_filter.mpr ⟨mem_univ _,by simp [he]⟩)))
        simpa only [C,hext,ha,ite_true,hn,entryFactor] using change a
      · cases he : ω a <;> simp only [C,hext,ha,ite_false,he,entryFactor,add_zero]
    unfold choiceLaw
    rw [funext z]
    exact masked_eval (s\u) (ext ω) K F
  · obtain ⟨a,ha,hx⟩ := not_subset.mp h
    rw [ite_eq_right h]
    have v : choiceLaw C k ω=0 := by
      apply tensorLaw_eq_zero_of_factor _ a
      have hm := (mem_filter.mp ha).2
      cases he : ω a with
      | none => simp [he] at hm
      | some q => exact off a hx q.1 q.2
    rw [v,map_zero]
end Product

private theorem support_eq_sum (left : Bool) (L : ℕ) (B : Finset ℤ) :
    retainedUpper H true left L B =
      ∑ f∈marked (blockSites L) (sites L),supportEnergy ((productionData H).GB.N₀ L)
        (retainedMeanIncrement H left L) (Fₗ L B) f := by
  unfold retainedUpper
  apply sum_congr rfl
  intro f _
  simp only [retainedWord,ite_true,supportEnergy]

private theorem physical_product (left : Bool) (L : ℕ) (B : Finset ℤ) :
    (∑ f ∈ marked (blockSites L) (sites L),supportEnergy ((productionData H).GB.N₀ L)
      (retainedMeanIncrement H left L) (Fₗ L B) f) =
      ∑ ω ∈ words H L, ∑ f ∈ masks (middleSites L),
        supportEnergy (outside H L ω) (retainedSiteIncrement H left L) (Fₗ L B) f :=
  mixed_product (J:=ScaleAtom L) (T:=(productionData H).CL.T L) (X:=BlockFrame.BlockLabel paperM0 blocks paperTail L)
    (blockSites L) (sites L) (sites_subset_blocks L) ((productionData H).GB.N₀ L) (retainedMeanIncrement H left L)
    ((productionData H).R.law paperTail L) (retainedSiteIncrement H left L) (letter H .left L) (Fₗ L B)
    (upper_changes H left L) (fun a h t e => by simp only [letter,ite_eq_right h])
    (fun a => by unfold retainedSiteIncrement;abel) (words H L)
    (fun ω => by simp only [words,mem_filter,mem_erase,mem_univ,and_true]) (middleSites L)
    (fun a => by simp only [middleSites,mem_sdiff]) (outside H L) (fun _ _ => rfl)

/-- The retained positive upper credit on either physical side has the same
nonempty upper words and orientations as the signed comparison. The inner
sum contains all middle supports, with the reserved Gram terms in their increments. -/
theorem retainedUpper_mixed_words (left : Bool) (L : ℕ) (B : Finset ℤ) :
    retainedUpper H true left L B =
      ∑ ω ∈ words H L, ∑ f ∈ masks (middleSites L),
        supportEnergy (outside H L ω) (retainedSiteIncrement H left L) (Fₗ L B) f :=
  (support_eq_sum H left L B).trans (physical_product H left L B)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
