module

public import Supplement.SelectedUpperRowReservedFoldGeometry
public import Supplement.SelectedUpperRowDoubleStar

/-! Exact two-pin extension bounds for the conditional Paley edges of the reserved EF row. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
open Finset Sarkozy.Labellings Sarkozy.JointRows
variable {p : ℕ} [Fact p.Prime]

abbrev M (b : Y p) := univ.image b
def source (b : Y p) := univ.filter (fun x => x∉M b ∧ quadraticChar (ZMod p) (b 2-x)=1)
def sink (b : Y p) := univ.filter (fun y => y∉M b ∧ quadraticChar (ZMod p) (y-b 0)=1)
def edge (x y : ZMod p) := quadraticChar (ZMod p) (y-x)=1
instance (x y : ZMod p) : Decidable (edge x y) := inferInstanceAs (Decidable (_=1))
def forward (b : Y p) (x : ZMod p) := (sink b).filter (edge x)
def backward (b : Y p) (y : ZMod p) := (source b).filter (fun x=>edge x y)
def freeSet (b : Y p) := (M b)ᶜ

omit [Fact p.Prime] in
theorem card_middle (b : Y p) : (M b).card≤3 := card_image_le.trans (by decide : (univ : Finset (Fin 3)).card≤3)

theorem chi_rev (h3 : p%4=3) (a b : ZMod p) :
    quadraticChar (ZMod p) (b-a) = -quadraticChar (ZMod p) (a-b) := by
  have hh : PaleyGauss.chiR p (b-a) = -PaleyGauss.chiR p (a-b) := by
    convert PaleyGauss.chiR_neg h3 (a-b) using 1; congr 1; abel
  unfold PaleyGauss.chiR at hh
  exact_mod_cast hh

theorem edge_ne {x y : ZMod p} (h : edge x y) : x≠y := by
  rintro rfl
  simp [edge] at h

private theorem two_count (W : WeilBound (ZMod p)) (a b : ZMod p) (hab : a≠b)
    (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (L : Finset (ZMod p))
    (ha : a∈L) (hb : b∈L) (hL : L.card≤4) :
    let S := admissible ![a,b] ![s,t] L
    (p:ℝ)/4-5 ≤ S.card ∧ (S.card:ℝ) ≤ p/4+1 := by
  intro S
  have hβ : Function.Injective (![a,b] : Fin 2→ZMod p) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have h := extension_bounds W ![a,b] hβ ![s,t] (fun i=>by fin_cases i <;> assumption)
    L (fun i=>by fin_cases i <;> assumption)
  norm_num [gradedA,gradedB,ZMod.card] at h
  change (p:ℝ)/4-5≤(admissible ![a,b] ![s,t] L).card ∧ ((admissible ![a,b] ![s,t] L).card:ℝ)≤p/4+1
  have hL' : (L.card:ℝ)≤4 := by exact_mod_cast hL
  constructor <;> linarith

theorem forward_card (W : WeilBound (ZMod p)) (b : Y p) (x : ZMod p) (hx : x∈source b) :
    (p:ℝ)/4-5≤(forward b x).card ∧ ((forward b x).card:ℝ)≤p/4+1 := by
  have hnot := (mem_filter.mp hx).2.1
  have hb : b 0∈M b := mem_image_of_mem _ (mem_univ _)
  have hxb : x≠b 0 := fun h=>hnot (h ▸ hb)
  have heq : forward b x = admissible ![x,b 0] ![1,1] (insert x (M b)) := by
    ext y
    simp only [forward,sink,admissible,mem_filter,mem_univ,true_and,mem_insert,not_or,Fin.forall_fin_succ,
      Matrix.cons_val_zero,Fin.forall_fin_zero,and_true]
    constructor
    · rintro ⟨⟨hy,hp⟩,hc⟩
      exact ⟨⟨(edge_ne hc).symm,hy⟩,hc,hp⟩
    · rintro ⟨⟨_,hy⟩,hc,hp⟩
      exact ⟨⟨hy,hp⟩,hc⟩
  rw [heq]
  exact two_count W _ _ hxb _ _ (Or.inl rfl) (Or.inl rfl) _ (mem_insert_self ..)
    (mem_insert_of_mem hb) ((card_insert_le ..).trans (by linarith [card_middle b] ))

theorem backward_card (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (y : ZMod p) (hy : y∈sink b) :
    (p:ℝ)/4-5≤(backward b y).card ∧ ((backward b y).card:ℝ)≤p/4+1 := by
  have hnot := (mem_filter.mp hy).2.1
  have hb : b 2∈M b := mem_image_of_mem _ (mem_univ _)
  have hyb : y≠b 2 := fun h=>hnot (h ▸ hb)
  have heq : backward b y = admissible ![y,b 2] ![-1,-1] (insert y (M b)) := by
    ext x
    simp only [backward,source,admissible,mem_filter,mem_univ,true_and,mem_insert,not_or,Fin.forall_fin_succ,
      Matrix.cons_val_zero,Fin.forall_fin_zero,and_true]
    change ((x∉M b ∧ quadraticChar (ZMod p) (b 2-x)=1) ∧ quadraticChar (ZMod p) (y-x)=1) ↔
      (x≠y ∧ x∉M b) ∧ quadraticChar (ZMod p) (x-y)= -1 ∧ quadraticChar (ZMod p) (x-b 2)= -1
    rw [chi_rev h3 x y,chi_rev h3 x (b 2)]
    constructor
    · rintro ⟨⟨hx,hp⟩,hc⟩
      refine ⟨⟨fun e => ?_,hx⟩,by omega,by omega⟩
      subst x; simp at hc
    · rintro ⟨⟨_,hx⟩,hc,hp⟩
      exact ⟨⟨hx,by omega⟩,by omega⟩
  rw [heq]
  exact two_count W _ _ hyb _ _ (Or.inr rfl) (Or.inr rfl) _ (mem_insert_self ..)
    (mem_insert_of_mem hb) ((card_insert_le ..).trans (by linarith [card_middle b]))

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
