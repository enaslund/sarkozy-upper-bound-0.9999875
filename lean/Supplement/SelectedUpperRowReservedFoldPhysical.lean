module

public import Supplement.SelectedUpperRowReservedFoldCovariance

/-! Transfer the five-edge and joint signed tests of the two pinned pair
laws to the manuscript's reserved fold row, with its physical matching norm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV
open Sarkozy.PartVLaws Sarkozy.BlockRows Sarkozy.UpperRecords Sarkozy.Labellings Sarkozy.TailCorr
variable {p : ℕ} [Fact p.Prime]

noncomputable def pair (P : FiniteLaw (Fin 3→X p)) (b : X p) :=
  (condLaw P b).map ((chart p).prodCongr (chart p))

open Classical in
def FlatOn (P : FiniteLaw (Y p×Y p)) (S : Y p→Y p→Prop) : Prop :=
  ∃ c : ℝ,∀ z,P.weight z=if S z.1 z.2 then c else 0

open Classical in
theorem pairs_flat (n : TailNonempty p) (b : X p) (he : (nuOf (E n)).weight b≠0)
    (hf : (nuOf (F n)).weight b≠0) :
    FlatOn (pair (E n) b) (Admissible (chart p b)) ∧ FlatOn (pair (F n) b) (FoldAdmissible (chart p b)) := by
  constructor
  · refine ⟨(1/((injLabellings (ZMod p) G).card:ℝ))/(nuOf (E n)).weight b,?_⟩
    rintro ⟨x,y⟩
    unfold pair
    rw [map_equiv_weight]
    change (condLaw (E n) b).weight ((chart p).symm x,(chart p).symm y)=_
    rw [condLaw_weight _ he,row_weight,(chart p).apply_symm_apply,(chart p).apply_symm_apply]
    split <;> first | rfl | exact zero_div _
  · refine ⟨(1/((injLabellings (ZMod p) GF).card:ℝ))/(nuOf (F n)).weight b,?_⟩
    rintro ⟨x,y⟩
    unfold pair
    rw [map_equiv_weight]
    change (condLaw (F n) b).weight ((chart p).symm x,(chart p).symm y)=_
    rw [condLaw_weight _ hf,fold_weight,(chart p).apply_symm_apply,(chart p).apply_symm_apply]
    split <;> first | rfl | exact zero_div _

def PinnedForms (p : ℕ) [Fact p.Prime] (cf cj : ℝ) : Prop :=
  ∀ t : Y p,Function.Injective t → ∀ PE PF : FiniteLaw (Y p×Y p),
    FlatOn PE (Admissible t) → FlatOn PF (FoldAdmissible t) → ∀ f g : Y p→ℝ,
    |cov PF f g|≤cf*nrm (Thin.left PE) f*nrm (Thin.left PE) g ∧
    -cj*(nrm (Thin.left PE) f^2+nrm (Thin.left PE) g^2) ≤ cov PE f f+cov PE g g+2*cov PF f g

theorem physical_forms (k : Fin 310) (hp : (bandOf k).1≤p) (w : WeilBound (ZMod p))
    (h20 : (2:ℝ)^20≤p) (n : TailNonempty p) (b : X p) (he : (nuOf (E n)).weight b≠0) {cf cj : ℝ}
    (H : PinnedForms p cf cj) :
    FormBound (nubOf (E n) b) (foldCov (nubOf (E n) b) (foldUnit (E n) (F n) b)) cf ∧
    JointBlockLower (nubOf (E n) b) (matchCov (kernelOf (E n) (E n) b))
      (foldCov (nubOf (E n) b) (foldUnit (E n) (F n) b)) cj := by
  let hyp := (tail_upperDatumHyp p w h20 n).one0 .F
  have hs : GamSupported (E n) (F n) := hyp.supp
  have hx : ∀ σ : Equiv.Perm (Fin 3),∀ ω,(E n).weight (ω ∘ σ)=(E n).weight ω := hyp.exch
  have pos := (RowCounts.Reserved.reserved_fold_middle k p hp w h20 n b he).1
  change Real.exp _ ≤ midDens (E n) (F n) b at pos
  rw [midDens_eq_ratio _ _ hs he] at pos
  have hf : (nuOf (F n)).weight b≠0 := fun h=>by rw [h,zero_div] at pos;exact (Real.exp_pos _).not_ge pos
  obtain ⟨pe,pf⟩ := pairs_flat n b he hf
  have h (f g : X p→ℝ) := H _ (middle_inj n b he) _ _ pe pf (f ∘ (chart p).symm) (g ∘ (chart p).symm)
  constructor
  · intro f g
    have q := (h f g).1
    rw [fold_cov_eq _ _ hs he hf]
    simpa only [pair,cov_map,norm_left_map _ _ hx he] using q
  · intro f g
    have q := (h f g).2
    rw [fold_cov_eq _ _ hs he hf,match_cov_eq _ hx he,match_cov_eq _ hx he]
    simpa only [pair,cov_map,norm_left_map _ _ hx he,add_right_comm] using q

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
