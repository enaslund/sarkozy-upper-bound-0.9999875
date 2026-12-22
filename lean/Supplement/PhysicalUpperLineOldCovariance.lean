module

public import Supplement.PhysicalUpperLineOldExchange
public import Supplement.PhysicalUpperLineOldDensity
public import Supplement.PhysicalUpperLinePolarization

/-! Use the proved twelve-site EL22 covariance and half-density comparison
on the two emitted halves of the old RL representative. The graph transpose
then supplies the old LR estimate at the same radius. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords

open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper Sarkozy.ComparisonLawPaper
open Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper
open Sarkozy.F7Repair Sarkozy.BlockAdapter Sarkozy.SpectralC Sarkozy.Recentering Sarkozy.Extraction EmittedTensor
open Nine.Soft.Stars.Insertion
open UpperPrime

private def elSlot (j : reservedCut.Half) : EL.Site :=
  ⟨((LinePattern.coordinate true (representative true) j).1,(LinePattern.coordinate true (representative true) j).2,0),
    (mem_upHalf _ _ _).mpr rfl⟩

private theorem elSlot_visible : ∀ j,elSlot j ∈ EL.Observed.sites true := by decide +kernel

private def pullEL {p : ℕ} (f : Output p → ℝ) (x : EL.Site → ZMod p) := f (x ∘ elSlot)

private theorem pull_visible {p : ℕ} (f : Output p → ℝ) :
    EL.Observed.Observable (EL.Observed.sites true) (fun x => (pullEL f x:ℂ)) := by
  intro x y h
  exact congrArg (fun z => (f z:ℂ)) (funext fun j => (h _ (elSlot_visible j)).symm)

variable {ι : Type} (pr : ι → ℕ) [∀ i,Fact (pr i).Prime] (hn : UpperNonempty pr) (i : ι)

private noncomputable abbrev oldRL := pair (representative true) pr (old pr hn) i

private theorem rl_form (f g : Output (pr i) → ℝ) :
    form (oldRL pr hn i) f g = EL.D.cutForm (hn.two .E .L i) (pullEL f) (pullEL g) := by
  apply Eq.symm
  apply ((Sarkozy.Spectral.cutOp_form EL.D _ _ _).2).trans
  change _=((graphLaw _ _).map _).expect _
  rw [FiniteLaw.expect_map]
  apply (graphLaw EL.D.G _).expect_congr
  intro y
  apply congrArg₂ (·*·)
  · rfl
  · apply congrArg g
    funext j
    change y (_,_,(1:Fin 2)-0)=y (_,_,1)
    rw [sub_zero]
    rfl

private theorem rl_marginal (f : Output (pr i) → ℝ) :
    EL.D.cutForm (hn.two .E .L i) (pullEL f) (fun _ => 1) = (marginal (representative true) pr hn i).expect f := by
  apply (rl_form pr hn i f (fun _ => 1)).symm.trans
  change (oldRL pr hn i).expect (fun z => f z.1*1)=_
  simp only [mul_one]
  exact expect_fst ..

private theorem rl_symmetric (f g : Output (pr i) → ℝ) : form (oldRL pr hn i) f g=form (oldRL pr hn i) g f :=
  (rl_form pr hn i f g).trans ((EL.D.cutForm_symm _ _ _).trans (rl_form pr hn i g f).symm)

private theorem rl_both (f : Output (pr i) → ℝ) :
    (oldRL pr hn i).expect (fun z => f z.1)=(marginal (representative true) pr hn i).expect f ∧
    (oldRL pr hn i).expect (fun z => f z.2)=(marginal (representative true) pr hn i).expect f := by
  have h := rl_symmetric pr hn i (fun _ => 1) f
  change (oldRL pr hn i).expect (fun z => 1*f z.2)=(oldRL pr hn i).expect (fun z => f z.1*1) at h
  simp only [one_mul,mul_one] at h
  exact ⟨expect_fst ..,h.trans (expect_fst ..)⟩

variable (hp : 2^47 ≤ pr i) (h3 : pr i % 4 = 3) (w : WeilBound (ZMod (pr i))) (four : FourCycleBound (pr i))

set_option maxHeartbeats 600000 in
include hp h3 w four in
private theorem rl_diagonal (f : Output (pr i) → ℝ) (hf : (marginal (representative true) pr hn i).expect f=0) :
    |form (oldRL pr hn i) f f| ≤ ((223/50)*rp (pr i))*nrm (marginal (representative true) pr hn i) f^2 := by
  have cov := (EL.Observed.lower_and_covariance true hp h3 w four (hn.two .E .L i) (pullEL f) (pull_visible f)).2
  rw [rl_marginal pr hn i,hf,zero_pow (by decide),sub_zero] at cov
  have norm := EL.Observed.half_square hp w (hn.two .E .L i) (pullEL f)
  have eq := ((Sarkozy.Spectral.cutOp_form EL.D (hn.two .E .L i) (pullEL (fun x => f x^2)) (fun _ => 1)).2).symm.trans
    (rl_marginal pr hn i (fun x => f x^2))
  simp only [mul_one] at eq
  change (graphLaw _ _).expect (fun y => pullEL f (EL.D.halfL y)^2)=_ at eq
  rw [eq,LineEdge.square_expect] at norm
  rw [rl_form pr hn i]
  norm_num only [EL.Observed.cap,ite_true,Rat.cast_div,Rat.cast_ofNat] at cov
  apply cov.trans
  have co : 0 ≤ (223/100:ℝ)*rp (pr i) := mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left norm co]

include hp h3 w four in
/-- The RL prime matrix on the actual old marginal has centered radius
`(223/50)/sqrt(p)`. This includes points of zero marginal mass. -/
theorem rl_centered (f g : Output (pr i) → ℝ) (hf : (marginal (representative true) pr hn i).expect f=0)
    (hg : (marginal (representative true) pr hn i).expect g=0) :
    |f ⬝ᵥ (Nine.Strict.matrixOf (pair (representative true) pr (old pr hn) i) *ᵥ g)| ≤
      (223/50*rp (pr i))*nrm (marginal (representative true) pr hn i) f*nrm (marginal (representative true) pr hn i) g := by
  rw [Nine.Strict.matrix_form]
  exact LineEdge.bilinear_of_diagonal _ _ (rl_both pr hn i) (rl_symmetric pr hn i) (rl_diagonal pr hn i hp h3 w four) f g hf hg

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
