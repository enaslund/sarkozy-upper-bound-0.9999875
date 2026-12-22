module

public import Supplement.PhysicalSelectedFiniteUpperWordCredit

/-! Expand the signed finite-upper difference with every outside site in its
actual comparison law. Reflection removes the words of odd *total* skew
degree, after all exterior choices have been made. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.BracketEnergy

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

section Mask
variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {X : J → Type*} [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]
  {T : J → Type*} [∀ a,Fintype (T a)]

theorem tensor_difference_on (s : Finset J) (lam ν : ∀ a,((V→X a)→ℝ)→ₗ[ℝ]ℝ)
    (ζ : ∀ a,T a→ChangeType→((V→X a)→ℝ)→ₗ[ℝ]ℝ)
    (change : ∀a,ν a=lam a+∑t,(ζ a t .sym+ζ a t .skew)) :
    tensorLaw ν-tensorLaw (fun a=>if a∈s then lam a else ν a)=
      ∑ω∈univ.filter (fun ω:Choice T=>¬Disjoint ω.support s),choiceLaw lam ζ ω := by
  classical
  let ext (a : J) (t : T a) (e : ChangeType) := if a∈s then 0 else ζ a t e
  have hext (a : J) : (if a∈s then lam a else ν a)=lam a+∑t,(ext a t .sym+ext a t .skew) := by
    by_cases h : a∈s
    · simp only [ext,h,ite_true,add_zero,sum_const_zero]
    · simpa only [ext,h,ite_false] using change a
  rw [tensorLaw_eq_sum_choices change,tensorLaw_eq_sum_choices hext,←sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro ω _
  by_cases h : Disjoint ω.support s
  · rw [ite_eq_right (not_not.mpr h),sub_eq_zero]
    unfold choiceLaw
    apply congrArg tensorLaw
    funext a
    cases ha : ω a with
    | none => rfl
    | some t =>
      have hs : a∈ω.support := mem_filter.mpr ⟨mem_univ _,by simp only [ha,Option.isSome_some]⟩
      simp only [entryFactor,ext,ite_eq_right (disjoint_left.mp h hs)]
  · obtain ⟨a,hs,ha⟩:=not_disjoint_iff.mp h
    have zero : choiceLaw lam ext ω=0 := by
      apply tensorLaw_eq_zero_of_factor _ a
      have m := (mem_filter.mp hs).2
      cases eq : ω a with
      | none => simp [eq] at m
      | some t => simp only [entryFactor,ext,ite_eq_left ha]
    rw [ite_eq_left h,zero,sub_zero]

private theorem prune_odd {Y : Type*} (D : Finset Y) (k : Y → ℕ) (e : Y → ℝ) (vanish : ∀x,Odd (k x) → e x=0) :
    (∑x∈D,e x)=∑x∈D.filter (fun x=>Even (k x)),e x := by
  symm;apply sum_subset (filter_subset ..);intro x hx no
  exact vanish x (Nat.not_even_iff_odd.mp (fun h=>no (mem_filter.mpr ⟨hx,h⟩)))

end Mask

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail

/-- Complete CP4 choices supported somewhere in the finite upper range and
having even total skew degree, with unrestricted exterior selections. -/
noncomputable def upperSelections (L : ℕ) : Finset (Choice ((D).CL.T L)) := open Classical in
  (univ.filter (fun ω:Choice ((D).CL.T L)=>¬Disjoint ω.support (sites L))).filter fun ω=>Even ω.skewCount

set_option linter.constructorNameAsVariable false in
theorem changedEnergy_selections (L : ℕ) (B : Finset ℤ) :
    changedEnergy H .comparison L B=
      ∑ω∈upperSelections H L,term ((D).FS.lam L) ((D).CL.ζ L) (Fₗ L B) ω := by
  classical
  unfold changedEnergy
  change diagonalIntegral (tensorLaw ((D).CL.ν L)-tensorLaw (fun a=>if a∈sites L then (D).FS.lam L a else (D).CL.ν L a)) _=_
  rw [tensor_difference_on (sites L) _ _ _ ((D).nu_eq L),diagonalIntegral_sum]
  exact prune_odd _ Choice.skewCount _ (term_eq_zero_of_odd reservedCut ((D).GB.lam_sym L)
    (fun b t=>isSymmetricAt_symPart reservedCut ((D).CL.Δ L b t))
    (fun b t=>isSkewAt_skewPart reservedCut ((D).CL.Δ L b t)) (Fₗ L B))

/-- The unweighted induction still concerns the genuine selected diagonals
for all chosen letters. The other atoms carry their first-stage Gram laws. -/
noncomputable def upperSelectionEnvelope (L : ℕ) (B : Finset ℤ) (ω : Choice ((D).CL.T L)) : ℝ :=
  monomial ((D).CL.πt L) ω * diagonalIntegral (envelopeLaw ((D).GB.N L) ((D).CL.D L) ω) (Fₗ L B)

theorem signed_selection_cost (L : ℕ) (B : Finset ℤ) :
    -63*changedEnergy H .comparison L B ≤ 63*∑ω∈upperSelections H L,upperSelectionEnvelope H L B ω := by
  rw [changedEnergy_selections,mul_comm (-63:ℝ),sum_mul,mul_sum]
  apply sum_le_sum
  intro ω _
  have h := (abs_le.mp (abs_term_le_envelope (c:=reservedCut) (fun a=>(D).GB.bracket L a)
    (fun a t e=>(D).CL.bracket L a t e) (Fₗ L B) ω)).1
  change -upperSelectionEnvelope H L B ω≤term ((D).FS.lam L) ((D).CL.ζ L) (Fₗ L B) ω at h
  linarith only [h]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
