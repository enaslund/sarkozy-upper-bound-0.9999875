module

public import Supplement.SelectedUpperRowReservedFoldCounts
public import Supplement.SelectedUpperRowThinPair

/-! The one pinned strict-edge law and the free spectator law. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
open Finset Sarkozy.Labellings Sarkozy.JointRows
variable {p : ℕ} [Fact p.Prime]

def pairs (b : Y p) := ((source b) ×ˢ (sink b)).filter (fun z=>edge z.1 z.2)

theorem pairs_nonempty (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) :
    (pairs b).Nonempty := by
  have C := extension_bounds W (fun _ : Fin 1=>b 2) (fun i j _=>Subsingleton.elim i j)
    (fun _=> (-1:ℤ)) (fun _=>Or.inr rfl) (M b) (fun _=>mem_image_of_mem _ (mem_univ _))
  norm_num [gradedA,gradedB,ZMod.card] at C
  have sub : admissible (fun _ : Fin 1=>b 2) (fun _=>(-1:ℤ)) (M b) ⊆ source b := by
    intro x hx
    simp only [admissible,mem_filter,mem_univ,true_and] at hx
    refine mem_filter.mpr ⟨mem_univ _,hx.1,?_⟩
    rw [chi_rev h3 x (b 2),hx.2 0]
    norm_num
  have hP : (10:ℝ)^14≤p := by exact_mod_cast hp
  have hM : ((M b).card:ℝ)≤3 := by exact_mod_cast card_middle b
  have hsrc : (source b).Nonempty := by
    apply card_pos.mp
    have h := card_le_card sub
    have h' : (0:ℝ)<(admissible (fun _ : Fin 1=>b 2) (fun _=>(-1:ℤ)) (M b)).card := by linarith [C.2]
    exact (Nat.cast_pos.mp h').trans_le h
  obtain ⟨x,hx⟩ := hsrc
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp (show (0:ℝ)<(forward b x).card by linarith [(forward_card W b x hx).1]))
  have hy' := mem_filter.mp hy
  exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy'.1⟩,hy'.2⟩⟩

theorem free_nonempty (hp : 10^14≤p) (b : Y p) : (freeSet b).Nonempty := by
  apply card_pos.mp
  rw [freeSet,card_compl,ZMod.card]
  have h := card_middle b
  omega

noncomputable def pairLaw (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) :=
  Coll.unifOn (pairs b) (pairs_nonempty hp h3 W b)
noncomputable def freeLaw (hp : 10^14≤p) (b : Y p) :=
  Coll.unifOn (freeSet b) (free_nonempty hp b)

theorem pair_weight (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (x y : ZMod p) :
    (pairLaw hp h3 W b).weight (x,y)=if x∈source b ∧ y∈sink b ∧ edge x y then ((pairs b).card:ℝ)⁻¹ else 0 := by
  simp [pairLaw,Coll.unifOn,pairs,and_assoc]

theorem pair_left (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (x : ZMod p) :
    (Thin.left (pairLaw hp h3 W b)).weight x=
      if x∈source b then ((forward b x).card:ℝ)*((pairs b).card:ℝ)⁻¹ else 0 := by
  rw [Thin.left_weight]
  simp only [pair_weight]
  by_cases hx : x∈source b
  · simp only [hx,true_and,ite_true,←mem_filter,←Finset.sum_filter,sum_const,nsmul_eq_mul]
    have e : (univ.filter (fun y=>y∈(sink b).filter (edge x)))=forward b x := by ext; simp [forward]
    rw [e]
  · simp [hx]

theorem pair_right (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (y : ZMod p) :
    (Thin.right (pairLaw hp h3 W b)).weight y=
      if y∈sink b then ((backward b y).card:ℝ)*((pairs b).card:ℝ)⁻¹ else 0 := by
  rw [Thin.right_weight]
  simp only [pair_weight]
  by_cases hy : y∈sink b
  · simp only [hy,true_and,ite_true,←Finset.sum_filter,sum_const,nsmul_eq_mul]
    have e : (univ.filter (fun x=>x∈source b ∧ edge x y))=backward b y := by ext; simp [backward]
    rw [e]
  · simp [hy]

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
