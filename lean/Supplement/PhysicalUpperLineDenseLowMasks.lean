module

public import Supplement.PhysicalUpperLineDenseLowLEMask
public import Supplement.PhysicalUpperLineDenseLowELMask
public import Supplement.PhysicalUpperLineDenseLowTreeSound

/-! Identification of the audited supermasks with the physical eighteen-site
charts and transport of each tree receipt to every coefficient matrix it covers. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
open Sarkozy.Recentering Sarkozy.Cuts WeakExtraction

def mask : Bool→Finset Edge
  | false=>LE.mask
  | true=>EL.mask

def half : Bool→Finset Edge
  | false=>LE.half
  | true=>EL.half

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem graph_eq (s : Bool) : (halfGraph s).E=half s := by
  ext ⟨i,j⟩
  revert i j
  cases s <;> decide +kernel

theorem shape (s : Bool) : Shape (mask s) := by cases s <;> decide +kernel
theorem loops (s : Bool) : ∀ e∈mask s,e.1≠e.2 := by cases s <;> decide +kernel
theorem subset : ∀ v a,occupied (component v a)⊆mask (isRL v) := by decide +kernel

private theorem root_family (M : Finset Edge) : family M ∅ ∅=nonstars M := by
  ext S
  simp [family,cls,nonstars]

private theorem sum_nonstar (D : Insertion.Coeff) (M : Finset Edge) (hD : occupied D⊆M)
    {p : ℕ} [Fact p.Prime] (x y : I→ZMod p) :
    (∑ S∈family M ∅ ∅, expTerm (fun i j=>(D i j:ℝ)) S x y)=nonstar D x y := by
  rw [root_family]
  unfold nonstar
  apply (sum_subset _ _).symm
  · exact fun S hS=>mem_nonstars.mpr ⟨(mem_nonstars.mp hS).1.trans hD,(mem_nonstars.mp hS).2⟩
  · intro S hSM hh
    obtain ⟨e,he,hn⟩ := not_subset.mp (show ¬S⊆occupied D from fun hs => hh (mem_nonstars.mpr ⟨hs,(mem_nonstars.mp hSM).2⟩))
    have zero : D e.1 e.2=0 := by simpa [occupied] using hn
    exact prod_eq_zero he (by simp [zero])

theorem softened_of_tree (v : Fin 3) (a : Fin 4) {p : ℕ} [Fact p.Prime] (hp : 2^47≤p)
    (w : WeilBound (ZMod p)) (h4 : FourCycleBound p) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
    (t : Tree) (ok : t.check (half (isRL v)) (mask (isRL v)) ∅ ∅=true)
    (f g : (I→ZMod p)→ℝ) :
    |High.form (halfLaw hn) (nonstar (component v a)) f g|≤
      (21/20*(t.price:ℝ)/p)*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  let k:=isRL v
  have c := Tree.sound hn hp w h4 (component v a) (Insertion.External.component_unit v a) (mask k)
    (shape k) (loops k) t ∅ ∅ ⟨empty_subset _,empty_subset _,disjoint_empty_left _⟩
    (by rw [graph_eq]; exact ok) f g
  change |High.form _ _ _ _|≤_
  rw [High.form_nested,←kernelForm_apply]
  have eq : (fun x y : I→ZMod p=>∑ S∈family (mask k) ∅ ∅,expTerm (fun i j=>(component v a i j:ℝ)) S x y)=nonstar (component v a) :=
    funext fun x=>funext (sum_nonstar (component v a) (mask k) (subset v a) x)
  rw [eq] at c
  exact c
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest
