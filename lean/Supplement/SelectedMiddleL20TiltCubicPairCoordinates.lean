module

public import Supplement.SelectedMiddleL20TiltCubicAffine
public import Supplement.SelectedMiddleL20TiltActiveCoordinates

/-! Three concrete Fourier coordinates support the entire pair perturbation.
This calculation works with the physical core and private vectors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots
open scoped ComplexConjugate

def ac : Both := .inl ⟨.inr ⟨{0,1},by decide⟩,by decide⟩
def ca : Both := .inl ⟨.inr ⟨{4,5},by decide⟩,by decide⟩
def bb : Both := .inr ⟨.inr ⟨{2,3},by decide⟩,by decide⟩

def matchEntry (i j : Both) : ℤ := (if i=ac ∧ j=ca then 1 else 0)+
    (if i=ca ∧ j=ac then 1 else 0)+(if i=bb ∧ j=bb then 1 else 0)

private theorem selector (T : Finset (Fin 6)) (i : Both) :
    eS T (index i)=((match index i with | .inl _ => 0 | .inr S => eSZ T S.val : ℤ):ℂ) := by
  cases e : index i with
  | inl k => simp [eS,mkVec]
  | inr S => rfl

theorem pair_entry (i j : Both) : pairC (index i) (index j)=(matchEntry i j:ℂ) := by
  let select (T : Finset (Fin 6)) (a : Both) : ℤ :=
    match index a with | .inl _ => 0 | .inr S => eSZ T S.val
  have ha : ∀ a : Both, select {0,1} a=(if a=ac then 1 else 0) := by decide +kernel
  have hc : ∀ a : Both, select {4,5} a=(if a=ca then 1 else 0) := by decide +kernel
  have hb : ∀ a : Both, select {2,3} a=(if a=bb then 1 else 0) := by decide +kernel
  have es (T : Finset (Fin 6)) (a : Both) : eS T (index a)=(select T a:ℂ) := selector T a
  have product (x y : Both) : ((if i=x ∧ j=y then 1 else 0 : ℤ):ℂ)=
      ((if i=x then 1 else 0 : ℤ):ℂ)*conj ((if j=y then 1 else 0 : ℤ):ℂ) := by
    by_cases hi : i=x <;> by_cases hj : j=y <;> simp [hi,hj]
  simp only [pairC,vE_eq_eS,es,ha,hc,hb,matchEntry,Int.cast_add,product]

variable {p : ℕ} [Fact p.Prime]

noncomputable def pairPart (u : Both→ZMod p→ℂ) :=
  (ip (u ac) (u ca)+ip (u ca) (u ac)+ip (u bb) (u bb))/3

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
