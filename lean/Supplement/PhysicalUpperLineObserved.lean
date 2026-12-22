module

public import Supplement.PhysicalUpperLineConstant
public import Supplement.PhysicalUpperLineOldDensity
public import Supplement.PhysicalUpperLinePolarization
public import Sarkozy.BlockInputs.Exchange

/-! The old LC covariance on the same observed six labels and the same
true half law as its strict-edge replacement. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineConstant
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Cuts Sarkozy.SpectralC
open Sarkozy.BlockInputs Sarkozy.F7Repair Sarkozy.Extraction Nine.Soft.Stars.Insertion
abbrev Y (p : ℕ) := ZMod 6 → ZMod p
def obs {p : ℕ} (k : Fin 2) (z : X p) : Y p := fun j => z (j,0,k)

variable {p : ℕ} [Fact p.Prime] (hn : (injLabellings (ZMod p) G).Nonempty)
variable (he : (injLabellings (ZMod p) UpperPrime.EL.D.G).Nonempty)

noncomputable abbrev marginal := (graphLaw G hn).map (obs 0)
noncomputable abbrev orig := (graphLaw G hn).map (fun z => (obs 0 z,obs 1 z))
noncomputable abbrev repl (h3 : p%4=3) := (pairLaw hn h3).map (fun z => (obs 0 z.1,obs 0 z.2))

def pullObs (f : Y p → ℝ) := fun x : UpperPrime.EL.Site → ZMod p => f (x ∘ obsCL)

theorem old_form (f g : Y p → ℝ) :
    form (orig hn) f g=UpperPrime.EL.D.cutForm he (pullObs f) (pullObs g) := by
  change ((graphLaw G hn).map _).expect _=_
  rw [FiniteLaw.expect_map]
  apply Eq.symm
  apply ((Sarkozy.Spectral.cutOp_form _ he _ _).2).trans
  exact graphLaw_iso G UpperPrime.EL.D.G (coordSwap3 _ _) (coordSwap_transport .L .E).edges hn he _

theorem old_marg (f : Y p → ℝ) :
    UpperPrime.EL.D.cutForm he (pullObs f) (fun _ => 1)=(marginal hn).expect f := by
  have e := (old_form hn he f (fun _ => 1)).symm
  apply e.trans
  change ((graphLaw G hn).map _).expect _=((graphLaw G hn).map _).expect _
  simp only [FiniteLaw.expect_map,mul_one];rfl

include he in
theorem old_symm (f g : Y p → ℝ) : form (orig hn) f g=form (orig hn) g f := by
  exact (old_form hn he f g).trans ((UpperPrime.EL.D.cutForm_symm he _ _).trans (old_form hn he g f).symm)

include he in
theorem old_both (f : Y p → ℝ) :
    (orig hn).expect (fun z => f z.1)=(marginal hn).expect f ∧
      (orig hn).expect (fun z => f z.2)=(marginal hn).expect f := by
  have h := old_symm hn he (fun _ => 1) f
  change (orig hn).expect (fun z => 1*f z.2)=(orig hn).expect (fun z => f z.1*1) at h
  simp only [one_mul,mul_one] at h
  have left : (orig hn).expect (fun z => f z.1)=(marginal hn).expect f := by
    simp only [orig,marginal,FiniteLaw.expect_map];rfl
  exact ⟨left,h.trans left⟩

theorem new_both (h3 : p%4=3) (f : Y p → ℝ) :
    (repl hn h3).expect (fun z => f z.1)=(marginal hn).expect f ∧
      (repl hn h3).expect (fun z => f z.2)=(marginal hn).expect f := by
  have h := LineEdge.marginals (graphLaw G hn) (· s) (· t) (uniform hn s) (uniform hn t) (by omega : p≠2)
  have l : margX (pairLaw hn h3)=graphLaw G hn := law_ext fun x => (h x).1
  have r : margY (pairLaw hn h3)=graphLaw G hn := law_ext fun x => (h x).2
  simp only [repl,marginal,FiniteLaw.expect_map]
  exact ⟨(expect_fst (pairLaw hn h3) (f ∘ obs 0)).trans (congrArg (fun M => FiniteLaw.expect M (f ∘ obs 0)) l),
    (expect_snd (pairLaw hn h3) (f ∘ obs 0)).trans (congrArg (fun M => FiniteLaw.expect M (f ∘ obs 0)) r)⟩

include he in
theorem old_diagonal (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : FourCycleBound p)
    (f : Y p → ℝ) (hf : (marginal hn).expect f=0) :
    |form (orig hn) f f|≤(2/25*rp p)*nrm (marginal hn) f^2 := by
  have visible : UpperPrime.EL.Observed.Observable (UpperPrime.EL.Observed.sites false) (fun x => (pullObs f x:ℂ)) := by
    intro x y hxy
    exact congrArg (fun z => (f z:ℂ)) (funext fun j => (hxy _ (show obsCL j ∈ UpperPrime.EL.Observed.sites false from
      (by decide +kernel : ∀ j,obsCL j∈UpperPrime.EL.Observed.sites false) j)).symm)
  have bound := (UpperPrime.EL.Observed.lower_and_covariance false hp h3 w four he (pullObs f) visible).2
  rw [old_marg hn he,hf,zero_pow (by decide),sub_zero] at bound
  have norm := UpperPrime.EL.Observed.half_square hp w he (pullObs f)
  have e := ((Sarkozy.Spectral.cutOp_form _ he (pullObs (fun x => f x^2)) (fun _ => 1)).2).symm.trans (old_marg hn he (fun x => f x^2))
  simp only [mul_one] at e
  change (graphLaw _ he).expect (fun y => pullObs f (UpperPrime.EL.D.halfL y)^2)=_ at e
  rw [e,LineEdge.square_expect] at norm
  rw [old_form hn he]
  apply bound.trans
  have z := mul_le_mul_of_nonneg_left norm (show 0≤(1/25:ℝ)*rp p from mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  norm_num [UpperPrime.EL.Observed.cap] at *
  linarith only [z]

include he in
theorem old_centered (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : FourCycleBound p)
    (f g : Y p → ℝ) (hf : (marginal hn).expect f=0) (hg : (marginal hn).expect g=0) :
    |form (orig hn) f g|≤(2/25*rp p)*nrm (marginal hn) f*nrm (marginal hn) g :=
  LineEdge.bilinear_of_diagonal _ _ (old_both hn he) (old_symm hn he) (old_diagonal hn he hp h3 w four) f g hf hg

end Sarkozy.RecordInduction.UpperRepair.LineConstant
