module

public import Supplement.PhysicalUpperLineObservedDensity

/-! The original CL and LC laws on their six observed labels are the
same after exchanging the two graph coordinates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.F7Repair Sarkozy.Cuts Sarkozy.SpectralC
open Sarkozy.BlockInputs Sarkozy.Recentering Sarkozy.Extraction Nine.Soft.Stars.Insertion
abbrev state : PType × PType := (.C,.L)
abbrev X (p : ℕ) := V→ZMod p
def obs {p : ℕ} (k : Fin 2) (x : X p) : Y p := fun j=>x (0,j,k)
def project {p : ℕ} (x : X p) := (obs 0 x,obs 1 x)
variable {p : ℕ} [Fact p.Prime] (hn : (injLabellings (ZMod p) G).Nonempty)
variable (he : (injLabellings (ZMod p) LineConstant.G).Nonempty)
noncomputable abbrev orig := (graphLaw G hn).map project

theorem original_exchange : orig hn=LineConstant.orig he := by
  apply law_eq_of_expect
  intro f
  simp only [orig,LineConstant.orig,FiniteLaw.expect_map]
  symm
  exact graphLaw_iso G LineConstant.G (coordSwap3 _ _) (coordSwap_transport .E .L).edges hn he _

theorem marginal_exchange : marginal hn=LineConstant.marginal he := by
  apply law_eq_of_expect
  intro f
  simp only [marginal,LineConstant.marginal,FiniteLaw.expect_map]
  symm
  exact graphLaw_iso G LineConstant.G (coordSwap3 _ _) (coordSwap_transport .E .L).edges hn he _

include he in
theorem old_both (f : Y p→ℝ) : (orig hn).expect (fun z=>f z.1)=(marginal hn).expect f ∧
    (orig hn).expect (fun z=>f z.2)=(marginal hn).expect f := by
  rw [original_exchange hn he,marginal_exchange hn he]
  exact LineConstant.old_both he hn f

include he in
theorem old_centered (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : FourCycleBound p)
    (f g : Y p→ℝ) (hf : (marginal hn).expect f=0) (hg : (marginal hn).expect g=0) :
    |form (orig hn) f g|≤(2/25*rp p)*nrm (marginal hn) f*nrm (marginal hn) g := by
  rw [marginal_exchange hn he] at hf hg ⊢
  rw [original_exchange hn he]
  exact LineConstant.old_centered he hn hp h3 w four f g hf hg

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
