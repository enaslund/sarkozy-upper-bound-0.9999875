module

public import Supplement.SelectedUpperRowOrdinaryLayerRemainders
public import Sarkozy.ExtractionK.PinnedExtraction

/-! Every compressed nonstar class in a physical twelve-site row is determined by
its first edge, a second disjoint edge and its two connectors, or by its two first arms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset Sarkozy.Extraction Sarkozy.ExtractionK
abbrev Edge := I×I
abbrev Branch := (Edge×(Bool×Bool)) ⊕ (I×I)
abbrev Code := Edge×Branch
abbrev Data := Finset Edge×Finset Edge

def rank (e : Edge) : ℕ := 12*e.2.val+e.1.val
theorem rank_inj : Function.Injective rank := by decide +kernel

def bits (e f : Edge) (m : Bool×Bool) : Finset Edge :=
  (if m.1 then {(e.1,f.2)} else ∅) ∪ (if m.2 then {(f.1,e.2)} else ∅)

def pairOK (X : Finset Edge) (e f : Edge) (m : Bool×Bool) : Prop :=
  PairDisj e f ∧ rank e<rank f ∧ (m.1=true → (e.1,f.2)∈X ∧ rank e≤rank (e.1,f.2)) ∧
  (m.2=true → (f.1,e.2)∈X ∧ rank e≤rank (f.1,e.2))
instance (X : Finset Edge) (e f : Edge) (m : Bool×Bool) : Decidable (pairOK X e f m) := by unfold pairOK;infer_instance

def armsOK (X : Finset Edge) (e : Edge) (kj : I×I) : Prop :=
  (e.1,kj.1)∈rowArms X e ∧ (kj.2,e.2)∈colArms X e ∧ rank e≤rank (e.1,kj.1) ∧ rank e≤rank (kj.2,e.2)
instance (X : Finset Edge) (e : Edge) (kj : I×I) : Decidable (armsOK X e kj) := by unfold armsOK;infer_instance

def children (X : Finset Edge) (e : Edge) : Finset Branch :=
  disjSum ((X×ˢ(univ:Finset (Bool×Bool))).filter fun q=>pairOK X e q.1 q.2)
    (univ.filter (armsOK X e))
def codes (X : Finset Edge) : Finset Code :=
  X.biUnion fun e=>(children X e).image (e,·)

theorem mem_codes {X : Finset Edge} {e : Edge} {b : Branch} : (e,b)∈codes X ↔ e∈X ∧ b∈children X e := by
  simp [codes]

def cert (X : Finset Edge) : Code→Data
  | (e,.inl (f,m)) => datumA rank X (bits e f m) e f
  | (e,.inr (k,j)) => datumB rank X e (e.1,k) (j,e.2)

def wit : Code→Fin 2→Edge
  | (e,.inl (f,_)) => ![e,f]
  | (e,.inr (k,j)) => ![(e.1,k),(j,e.2)]

theorem witness (X : Finset Edge) {c : Code} (hc : c∈codes X) :
    IsWitness X (cert X c).1 (cert X c).2 (wit c) := by
  rcases c with ⟨e,⟨f,m⟩|⟨k,j⟩⟩
  · have h := (mem_filter.mp (inl_mem_disjSum.mp (mem_codes.mp hc).2)).2
    exact isWitness_datumA rank X _ h.1
  · have h := (mem_filter.mp (inr_mem_disjSum.mp (mem_codes.mp hc).2)).2
    exact isWitness_datumB rank X h.1 h.2.1

theorem bit_data (X S : Finset Edge) (e f : Edge) (hd : PairDisj e f) :
    datumA rank X S e f=cert X (e,.inl (f,decide ((e.1,f.2)∈S),decide ((f.1,e.2)∈S))) := by
  let B := bits e f (decide ((e.1,f.2)∈S),decide ((f.1,e.2)∈S))
  have eq {g : Edge} (h : g∈con X e f) : g∈S ↔ g∈B := by
    have diff : (e.1,f.2)≠(f.1,e.2) := fun q=>hd.1 (Prod.mk.inj q).1
    rcases (mem_filter.mp h).2 with rfl|rfl <;>
      by_cases h1 : (e.1,f.2)∈S <;> by_cases h2 : (f.1,e.2)∈S <;> simp [B,bits,h1,h2,diff,Ne.symm diff]
  have a : S∩con X e f=B∩con X e f := by ext g;by_cases h : g∈con X e f <;> simp [h];exact eq h
  have b : con X e f\S=con X e f\B := by ext g;by_cases h : g∈con X e f <;> simp [h];exact not_congr (eq h)
  change datumA rank X S e f=datumA rank X B e f
  simp only [datumA,a,b]

theorem covers (X : Finset Edge) {d : Data} (hd : d∈compressedPartition rank X) :
    ∃c∈codes X,cert X c=d := by
  obtain ⟨S,hS,rfl⟩:=mem_image.mp hd
  obtain ⟨sub,ns⟩:=mem_nonstars.mp hS
  obtain ⟨e,he,h|h⟩:=compressedDatum_spec rank X ns
  · obtain ⟨f,hf,eq⟩:=h
    have ff := mem_filter.mp hf.1
    let m : Bool×Bool := (decide ((e.1,f.2)∈S),decide ((f.1,e.2)∈S))
    refine ⟨(e,.inl (f,m)),mem_codes.mpr ⟨sub he.1,inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨sub ff.1,mem_univ _⟩,?_⟩)⟩,?_⟩
    · refine ⟨ff.2,lt_of_le_of_ne (he.2 f ff.1) (fun eq=>ff.2.1 (congrArg Prod.fst (rank_inj eq))),?_,?_⟩
      · intro hm;have hh : (e.1,f.2)∈S := of_decide_eq_true hm
        exact ⟨sub hh,he.2 _ hh⟩
      · intro hm;have hh : (f.1,e.2)∈S := of_decide_eq_true hm
        exact ⟨sub hh,he.2 _ hh⟩
    · exact (eq.trans (bit_data X S e f ff.2)).symm
  · obtain ⟨_,g,h,hg,hh,eq⟩:=h
    have g' := mem_filter.mp hg.1
    have h' := mem_filter.mp hh.1
    have gEq : (e.1,g.2)=g := Prod.ext g'.2.2.symm rfl
    have hEq : (h.1,e.2)=h := Prod.ext rfl h'.2.2.symm
    refine ⟨(e,.inr (g.2,h.1)),mem_codes.mpr ⟨sub he.1,inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩,?_⟩
    · unfold armsOK
      simp only [gEq,hEq]
      exact ⟨mem_filter.mpr ⟨sub g'.1,g'.2⟩,mem_filter.mpr ⟨sub h'.1,h'.2⟩,he.2 _ g'.1,he.2 _ h'.1⟩
    · simpa only [cert,gEq,hEq] using eq.symm

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
