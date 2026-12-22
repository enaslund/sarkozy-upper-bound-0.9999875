module

public import Supplement.SelectedUpperRowReservedFoldConditional
public import Supplement.SelectedUpperRowCycleRestriction

/-! Common reference law for the five-edge folded path and its two-edge
matching. The three raw coordinate laws are uniform on the allowed source,
free and sink sets. The reference law conditions on internal distinctness. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.JointRows Sarkozy.Labellings Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

def Fsign : Fin 3→Fin 3→ℤ := ![![0,1,1],![1,0,1],![0,1,0]]
def Esign : Fin 3→Fin 3→ℤ := ![![0,0,1],![0,0,0],![-1,0,0]]
def sign (folded : Bool) := if folded then Fsign else Esign

theorem signs : ∀ (s : Bool) (i j : Fin 3), sign s i j=0 ∨ sign s i j=1 ∨ sign s i j= -1 := by decide +kernel

def allowed (b : Y p) : Fin 3→Finset (ZMod p) := ![source b,freeSet b,sink b]
def support (b : Y p) := univ.filter (fun x : Y p => Function.Injective x ∧ ∀ i,x i∈allowed b i)

theorem support_iff (b x : Y p) : x∈support b ↔ FoldProduct.rowOK b x ∧ Function.Injective x := by
  simp only [support,mem_filter,mem_univ,true_and,FoldProduct.rowOK]
  constructor
  · rintro ⟨I,h⟩; exact ⟨⟨h 0,h 1,h 2⟩,I⟩
  · rintro ⟨⟨A,B,C⟩,I⟩; exact ⟨I,fun i=>by fin_cases i <;> assumption⟩

theorem allowed_nonempty (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (i : Fin 3) :
    (allowed b i).Nonempty := by
  obtain ⟨⟨u,v⟩,h⟩ := pairs_nonempty hp h3 W b
  obtain ⟨U,V⟩ := mem_product.mp (mem_filter.mp h).1
  fin_cases i
  · exact ⟨u,U⟩
  · exact free_nonempty hp b
  · exact ⟨v,V⟩

noncomputable def coord (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (i : Fin 3) :=
  Coll.unifOn (allowed b i) (allowed_nonempty hp h3 W b i)

theorem support_nonempty (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) : (support b).Nonempty := by
  obtain ⟨⟨u,v⟩,h⟩ := pairs_nonempty hp h3 W b
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp h).1
  have huv := edge_ne (mem_filter.mp h).2
  let S := (freeSet b) \ {u,v}
  have hc : 0<S.card := by
    have h3' := card_middle b
    have h2 : ({u,v} : Finset (ZMod p)).card≤2 := (card_insert_le ..).trans (by simp)
    have H := le_card_sdiff ({u,v} : Finset (ZMod p)) (freeSet b)
    have hfree : (freeSet b).card=p-(M b).card := by rw [freeSet,card_compl,ZMod.card]
    dsimp only [S]; omega
  obtain ⟨t,ht⟩ := card_pos.mp hc
  obtain ⟨hfree,hd⟩ := mem_sdiff.mp ht
  simp only [mem_insert,mem_singleton,not_or] at hd
  refine ⟨![u,t,v],(support_iff ..).mpr ⟨⟨hu,hfree,hv⟩,?_⟩⟩
  intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | exact (huv e).elim | exact (huv e.symm).elim | exact (hd.1 e).elim | exact (hd.1 e.symm).elim | exact (hd.2 e).elim | exact (hd.2 e.symm).elim

noncomputable def ref (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) :=
  Coll.unifOn (support b) (support_nonempty hp h3 W b)

theorem ref_weight (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) :
    (ref hp h3 W b).weight x=if x∈support b then ((support b).card:ℝ)⁻¹ else 0 := rfl

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
