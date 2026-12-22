module

public import Supplement.SelectedUpperELObservedAdjoint
public import Supplement.SelectedUpperELPhysicalMatrix
public import Supplement.SelectedUpperObservedBlocks

/-! The physical observed principal blocks of EL22. The six-site observation
has zero visible block and the twelve-site merge has norm at most 2.188902. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.EL.Observed

open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed
open scoped Matrix ComplexConjugate BigOperators

noncomputable def sites (merge : Bool) : Finset Site := univ.filter fun i =>
  if merge then i.val.1.val < 2 else i.val.1.val = 0
def price (merge : Bool) : ℚ := if merge then 2188902/1000000 else 0
abbrev RefIndex := Half ⊕ {S // S ∈ UpperReference.Observed.supports}
abbrev MergeIndex := MHalf ⊕ {S // S ∈ UpperReference.Observed.supports.filter (fun t => t ⊆ mergeObs)}
def embedMerge : MergeIndex → RefIndex
  | .inl j => .inl (mergeEmb j)
  | .inr S => .inr ⟨S.val,(mem_filter.mp S.2).1⟩
def referenceVisible (merge : Bool) : RefIndex → Prop
  | .inl j => j ∈ (if merge then mergeObs else constObs)
  | .inr S => S.val ⊆ (if merge then mergeObs else constObs)
instance (b : Bool) (a : RefIndex) : Decidable (referenceVisible b a) := by
  cases a <;> unfold referenceVisible <;> infer_instance

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem visible_chart (b : Bool) : ∀ i : Frame.Index, Visible (sites b) i ↔ referenceVisible b (Frame.chart i) := by
  cases b <;> decide +kernel

theorem merge_range : ∀ i : RefIndex, referenceVisible true i ↔ ∃ a,embedMerge a = i := by decide +kernel
theorem merge_inj : Function.Injective embedMerge := by
  change ∀ a b, embedMerge a = embedMerge b → a=b
  decide +kernel

private theorem zero_entry (a b : RefIndex) (ha : referenceVisible false a) (hb : referenceVisible false b) :
    Matrix.fromBlocks (Complex.I • toC Dfull) starBfull starBfullᴴ 0 a b = 0 := by
  rcases a with i|S <;> rcases b with j|T
  · change Complex.I*(crossD i j:ℂ)=0
    rw [const_principal_D_zero i ha j hb]
    simp
  · change (starB i T.val:ℂ)=0
    rw [const_principal_B_zero i ha T.val (mem_filter.mpr ⟨T.2,hb⟩)]
    simp
  · change conj (starB j S.val:ℂ)=0
    rw [const_principal_B_zero j hb S.val (mem_filter.mpr ⟨S.2,ha⟩)]
    simp
  · rfl

variable {p : ℕ} [Fact p.Prime]
noncomputable abbrev M0 (p : ℕ) [Fact p.Prime] := starM0 (Frame.left p) (Frame.right p) Frame.pairs
noncomputable abbrev M1 (p : ℕ) [Fact p.Prime] := starM1 (Frame.sign p) Frame.pairs

theorem visible_norm (b : Bool) (hp3 : p%4=3) :
    NormLe (matI (ObservedBlocks.principal (Visible (sites b)) (M0 p))
      (ObservedBlocks.principal (Visible (sites b)) (M1 p))) (price b:ℝ) := by
  cases b
  · intro y x
    have hzero (i j : Frame.Index) : matI (ObservedBlocks.principal (Visible (sites false)) (M0 p))
        (ObservedBlocks.principal (Visible (sites false)) (M1 p)) i j = 0 := by
      by_cases h : Visible (sites false) i ∧ Visible (sites false) j
      · simp only [matI,ObservedBlocks.principal,ite_eq_left h]
        exact (Frame.entries p hp3 i j).trans (zero_entry _ _ ((visible_chart false i).mp h.1) ((visible_chart false j).mp h.2))
      · simp [matI,ObservedBlocks.principal,h]
    simp [bform,hzero,price]
  · let e := Frame.chart.symm ∘ embedMerge
    have hinj : Function.Injective e := Frame.chart.symm.injective.comp merge_inj
    have hIm : univ.image e = univ.filter (Visible (sites true)) := by
      ext i
      simp only [mem_image,mem_filter,mem_univ,true_and,visible_chart,merge_range]
      exact exists_congr fun j => Frame.chart.symm_apply_eq
    change NormLe _ _
    refine ObservedBlocks.principal_norm_of_chart _ e hinj hIm (M0 p) (M1 p)
      (Matrix.fromBlocks (Complex.I • Dc) starBmerge starBmergeᴴ 0) (by norm_num [price]) ?_ ?_
    · intro i j
      rw [Frame.entries p hp3]
      simp only [e,Function.comp_apply,Equiv.apply_symm_apply]
      rcases i with i|i <;> rcases j with j|j <;> rfl
    · simpa only [price,Bool.true_eq,ite_true,Rat.cast_div,Rat.cast_ofNat] using merge_normLe Complex.I (Or.inl rfl)

end Sarkozy.RecordInduction.UpperPrime.EL.Observed
