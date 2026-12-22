module

public import Sarkozy.SpectralD.RootCuts
public import Sarkozy.SecondOrder.GraphPinned

/-! The ten unpinned neighbours of a right LL22 root. Removing the root
lowers each of their available degrees by exactly one. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.SpectralD.Root
set_option maxRecDepth 4096

variable {W : Type*} [Fintype W] [DecidableEq W]

def furtherNeighbours (G : OrientedGraph W) (L : Finset W) (k : W) : Finset W :=
  ((univ.erase k) \ L).filter (fun v => (k,v)∈G.E ∨ (v,k)∈G.E)

theorem further_card (i : LL22.cut.Half) :
    (furtherNeighbours LL22.G LL22.cut.half (LL22.cut.flip i.val)).card=10 := by
  have e (k : Slot) (L : Finset Slot) : furtherNeighbours LL22.G L k =
      ((univ.erase k) \ L).filter (fun v => edgeB k v=true ∨ edgeB v k=true) := by
    ext v
    simp only [furtherNeighbours,mem_filter,LL22_G,mem_root]
  rw [e]
  exact (by decide +kernel : ∀ a : reservedCut.Half,(((univ.erase (reservedCut.flip a.val)) \ reservedCut.half).filter
    (fun v => edgeB (reservedCut.flip a.val) v=true ∨ edgeB v (reservedCut.flip a.val)=true)).card=10) i

theorem full_degree (j : Slot) : nbrCount LL22.G (univ.erase j) j=20 := by
  rw [SecondOrder.nbrCount_erase_self]
  apply Eq.trans _ (root_degree j)
  apply congrArg Finset.card
  ext u
  simp only [SecondOrder.graphNbrs,mem_filter,true_and,mem_univ,LL22_G,mem_root,or_comm]

theorem further_degrees (i : LL22.cut.Half) (j : Slot)
    (hj : j∈furtherNeighbours LL22.G LL22.cut.half (LL22.cut.flip i.val)) :
    nbrCount LL22.G ((univ.erase (LL22.cut.flip i.val)).erase j) j=19 ∧
      nbrCount LL22.G (univ.erase j) j=20 := by
  let k := LL22.cut.flip i.val
  have h : j∈furtherNeighbours LL22.G LL22.cut.half k := hj
  simp only [furtherNeighbours,mem_filter,mem_sdiff,mem_erase,mem_univ,and_true] at h
  have adj : (k,j)∈LL22.G.E ∨ (j,k)∈LL22.G.E := h.2
  have hk : k≠j := Ne.symm h.1.1
  let A := (univ.erase j).filter (fun u => (u,j)∈LL22.G.E ∨ (j,u)∈LL22.G.E)
  have hkA : k∈A := mem_filter.mpr ⟨mem_erase.mpr ⟨hk,mem_univ _⟩,adj⟩
  have cardA : A.card=20 := by
    classical
    apply Eq.trans _ (full_degree j)
    unfold nbrCount
    apply congrArg Finset.card
    ext u;simp only [A,mem_filter]
  have eq : (((univ.erase k).erase j).filter (fun u => (u,j)∈LL22.G.E ∨ (j,u)∈LL22.G.E))=A.erase k := by
    ext u;simp only [A,mem_filter,mem_erase,mem_univ,and_true];tauto
  constructor
  · classical
    unfold nbrCount
    apply Eq.trans _ (show (A.erase k).card=19 by rw [card_erase_of_mem hkA,cardA])
    apply congrArg Finset.card
    apply Eq.trans _ eq
    ext u;simp only [mem_filter,k]
  · exact full_degree j

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
