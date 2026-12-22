module

public import Supplement.SelectedMiddleL20PinMarginal
public import Supplement.SelectedMiddleL20OddAtoms

/-! Only twenty same-type equalities contribute to the chamber collision.
Two simultaneous equalities on two injective halves must have distinct
source and target slots, leaving 138 unordered compatible pairs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected
open Finset Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.L20Cap
abbrev Pin := Fin 6×Fin 6
def privateSlot (i : Fin 6) := decide (i=2 ∨ i=3)
def pins : Finset Pin := univ.filter fun a => privateSlot a.1=privateSlot a.2
def ordered : Finset (Pin×Pin) := pins.offDiag.filter fun z => z.1.1≠z.2.1 ∧ z.1.2≠z.2.2
theorem sizes : pins.card=20 ∧ ordered.card=276 := by decide +kernel

variable {F : Type*} [DecidableEq F]

def hits (x y : Fin 6→F) := pins.filter fun a => x a.1=y a.2
noncomputable def excess (x y : Fin 6→F) : ℝ :=
  if (hits x y).Nonempty then ((hits x y).card:ℝ)-1 else 0
noncomputable def pairCount (x y : Fin 6→F) : ℝ :=
  ∑ z∈ordered,if x z.1.1=y z.1.2 ∧ x z.2.1=y z.2.2 then 1 else 0

theorem excess_nonneg (x y : Fin 6→F) : 0≤ excess x y := by
  unfold excess; split_ifs with h
  · have hn : 1≤ (hits x y).card := card_pos.mpr h
    exact sub_nonneg.mpr (by exact_mod_cast hn)
  · rfl

theorem pairCount_nonneg (x y : Fin 6→F) : 0≤ pairCount x y :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem excess_le (x y : Fin 6→F) (hx : Function.Injective x) (hy : Function.Injective y) :
    2*excess x y ≤ pairCount x y := by
  have hpair : (hits x y).offDiag = ordered.filter (fun z => x z.1.1=y z.1.2 ∧ x z.2.1=y z.2.2) := by
    ext ⟨⟨i,j⟩,k,l⟩
    simp only [hits,ordered,mem_filter,mem_offDiag,ne_eq,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hp,h⟩,⟨hq,h'⟩,hne⟩
      exact ⟨⟨⟨hp,hq,hne⟩,⟨fun he => hne ⟨he,hy (h.symm.trans ((congrArg x he).trans h'))⟩,
        fun he => hne ⟨hx (h.trans ((congrArg y he).trans h'.symm)),he⟩⟩⟩,h,h'⟩
    · rintro ⟨⟨⟨hp,hq,hne⟩,_⟩,h,h'⟩
      exact ⟨⟨hp,h⟩,⟨hq,h'⟩,hne⟩
  have e : ((hits x y).offDiag.card:ℝ)=pairCount x y := by
    rw [hpair,card_filter]; simp [pairCount]
  rw [←e,Completions.Odd.card_offDiag_real]
  unfold excess
  split_ifs with h
  · have hn : 1≤ (hits x y).card := card_pos.mpr h
    rcases eq_or_lt_of_le hn with hc|hc
    · norm_num [←hc]
    · have hc' : (2:ℝ)≤ (hits x y).card := by exact_mod_cast hc
      nlinarith only [mul_nonneg (by linarith : (0:ℝ)≤ (hits x y).card-1) (by linarith : (0:ℝ)≤ (hits x y).card-2)]
  · rw [not_nonempty_iff_eq_empty.mp h]; norm_num

variable [Field F] [Fintype F]

private theorem two (hm : quadraticChar F (-1)= -1) (G : OrientedGraph (Fin 6)) (hn : (injLabellings F G).Nonempty)
    (i j : Fin 6) (hij : i≠j) (a b : F) :
    (graphLaw G hn).expect (fun x => if x i=a ∧ x j=b then 1 else 0)≤ 2/((Fintype.card F:ℝ)*(Fintype.card F-1)) := by
  simpa only [pairMass,Prod.mk.injEq] using graph_pair_bound hm G hn hij a b

theorem pairs_row (hm : quadraticChar F (-1)= -1) (G : OrientedGraph (Fin 6)) (hn : (injLabellings F G).Nonempty)
    (x : Fin 6→F) : (graphLaw G hn).expect (pairCount x)≤ 276*(2/((Fintype.card F:ℝ)*(Fintype.card F-1))) := by
  unfold pairCount; rw [FiniteLaw.expect_sum]
  calc _ ≤ ∑ _z∈ordered,(2/((Fintype.card F:ℝ)*(Fintype.card F-1))) :=
           sum_le_sum fun z hz => by
             simpa only [eq_comm] using two hm G hn z.1.2 z.2.2 (mem_filter.mp hz).2.2 (x z.1.1) (x z.2.1)
       _ = _ := by rw [sum_const,nsmul_eq_mul,sizes.2]; norm_num

theorem pairs_column (hm : quadraticChar F (-1)= -1) (G : OrientedGraph (Fin 6)) (hn : (injLabellings F G).Nonempty)
    (y : Fin 6→F) : (graphLaw G hn).expect (fun x => pairCount x y)≤ 276*(2/((Fintype.card F:ℝ)*(Fintype.card F-1))) := by
  unfold pairCount; rw [FiniteLaw.expect_sum]
  calc _ ≤ ∑ _z∈ordered,(2/((Fintype.card F:ℝ)*(Fintype.card F-1))) :=
           sum_le_sum fun z hz => two hm G hn z.1.1 z.2.1 (mem_filter.mp hz).2.1 (y z.1.2) (y z.2.2)
       _ = _ := by rw [sum_const,nsmul_eq_mul,sizes.2]; norm_num

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected
