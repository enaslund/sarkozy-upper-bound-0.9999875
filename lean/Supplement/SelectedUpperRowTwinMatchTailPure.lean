module

public import Supplement.SelectedUpperRowTwinMatchTailPins

/-! The matching cross matrix has two nonzero entries per active row.
Only the two supports formed by opposite twins can contribute higher stars.
The singleton operator price is 2 and both higher Gram prices are 2. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchTail
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]

abbrev D (i j : Fin 6) : ℝ := (matchSign i j:ℝ)
def J : Finset (Finset (Fin 6)) := {{0,1},{4,5}}

private theorem support : J⊆sets2 (Fin 6) := by decide +kernel
private theorem omitted : ∀ T∈sets2 (Fin 6), T∉J → ∀ i,
    (∃ j∈T,matchSign i j=0) ∧ (∃ j∈T,matchSign j i=0) := by decide +kernel

theorem star_kernel (h3 : p%4=3) (x y : Flat p) :
    Coll.starKer matchSign x y=starKernel D J x y := by
  rw [starKer_eq_starKernel h3 matchSign (signs false) x y]
  unfold starKernel
  have rows (i : Fin 6) : (∑ T∈sets2 (Fin 6),∏j∈T,(D i j*chiR p (y j-x i)))=
       ∑ T∈J,∏j∈T,(D i j*chiR p (y j-x i)) := by
    symm
    apply sum_subset support
    intro T ht hn
    obtain ⟨j,hj,z⟩ := (omitted T ht hn i).1
    exact prod_eq_zero hj (by simp [D,z])
  have cols (j : Fin 6) : (∑ T∈sets2 (Fin 6),∏i∈T,(D i j*chiR p (y j-x i)))=
       ∑ T∈J,∏i∈T,(D i j*chiR p (y j-x i)) := by
    symm
    apply sum_subset support
    intro T ht hn
    obtain ⟨i,hi,z⟩ := (omitted T ht hn j).2
    exact prod_eq_zero hi (by simp [D,z])
  change (∑i,∑j,D i j*chiR p (y j-x i))+
    (∑i,∑T∈sets2 (Fin 6),∏j∈T,(D i j*chiR p (y j-x i)))+
    (∑j,∑T∈sets2 (Fin 6),∏i∈T,(D i j*chiR p (y j-x i)))=_
  simp_rw [rows,cols]

def ds (i j : Fin 6) := |matchSign i j|
def as (i : Fin 6) (T : Finset (Fin 6)) := |∏ j∈T,matchSign i j|
def bs (j : Fin 6) (T : Finset (Fin 6)) := |∏ i∈T,matchSign i j|

set_option maxHeartbeats 0 in
private theorem sums : (∀i,∑j,ds i j≤2) ∧ (∀j,∑i,ds i j≤2) ∧
    (∀i,∑k,∑T∈J,as i T*as k T≤2) ∧ (∀i,∑k,∑T∈J,bs i T*bs k T≤2) := by decide +kernel

theorem scalar (h3 : p%4=3) (u v : Fin 6→ZMod p→ℝ) (U V : Finset (Fin 6)→ZMod p→ℝ) :
    |mForm D J (rowParityCoef (p:=p) D) J (coefB D) u U v V| ≤ (273205081/10^8)*
      Real.sqrt (vectorNrm univ u^2+vectorNrm J U^2)*Real.sqrt (vectorNrm univ v^2+vectorNrm J V^2) := by
  have dd (i j : Fin 6) : |D i j|=(ds i j:ℝ) := by simp only [ds,D,Int.cast_abs]
  have aa (i : Fin 6) (T : Finset (Fin 6)) : |rowParityCoef (p:=p) D i T|=(as i T:ℝ) := by
    simp only [as,D,rowParityCoef,abs_mul,abs_pow,PaleyGauss.chiR,chi_neg_one h3,Int.cast_neg,Int.cast_one,
      abs_neg,abs_one,one_pow,one_mul,Int.cast_abs,Int.cast_prod]
  have bb (i : Fin 6) (T : Finset (Fin 6)) : |coefB D i T|=(bs i T:ℝ) := by
    simp only [bs,D,coefB,Int.cast_abs,Int.cast_prod]
  have op : Influence.OpBound univ univ (fun i j=>|D i j|) 2 := by
    have H := Influence.opBound_schur (R:=univ) (C:=univ) (A:=fun i j=>|D i j|) (fun _ _=>abs_nonneg _)
      (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤2)
      (fun i _=>by simp only [dd];exact_mod_cast sums.1 i) (fun j _=>by simp only [dd];exact_mod_cast sums.2.1 j)
    rwa [show √((2:ℝ)*2)=2 by norm_num] at H
  have H := mForm_bound_odd (by omega : p≠2) D J (rowParityCoef (p:=p) D) J (coefB D)
    (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤2) op (fun i=>by simp only [aa];exact_mod_cast sums.2.2.1 i)
    (fun j=>by simp only [bb];exact_mod_cast sums.2.2.2 j) u U v V
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold Star.eStar
  rw [Real.sq_sqrt (by norm_num)]
  have z : √((2:ℝ)^2+4*2)≤346410162/10^8 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  linarith only [z]

theorem pure (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (f g : Flat p→ℝ) (hf : (blockLaw (sites hp W hb)).expect f=0) (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let ν := sites hp W hb
    |bform ν ν (pureKernel ν ν D J (rowParityCoef (p:=p) D) J (coefB D)) f g|≤
      (1092820325/10^8)*(√(p:ℝ))⁻¹*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  intro ν
  let r := (√(p:ℝ))⁻¹
  have hκ : 0<κ := by norm_num [κ]
  have hr : 0≤r := by positivity
  have hd := density hp W hb
  have N (f : Flat p→ℝ) (hf : (blockLaw ν).expect f=0) :
      √(vectorNrm univ (featU ν κ f)^2+vectorNrm J (featW ν κ f)^2)≤nrm (blockLaw ν) f := by
    apply Real.sqrt_le_sqrt
    simp only [vectorNrm_sq]
    exact featStar_norm_le_odd (by omega : p≠2) ν hκ hd J (fun _ h=>mem_sets2.mp (support h)) hf
  have h := scalar h3 (featU ν κ f) (featU ν κ g) (featW ν κ f) (featW ν κ g)
  have m := mul_le_mul (mul_le_mul_of_nonneg_left (N f hf) (by norm_num : (0:ℝ)≤273205081/10^8))
    (N g hg) (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (FiveType.nrm_nonneg _ _))
  rw [pure_block_identity ν ν D J (rowParityCoef (p:=p) D) J (coefB D) hκ f g hf hg,abs_mul,
    abs_of_nonneg (mul_nonneg hκ.le hr)]
  have H := mul_le_mul_of_nonneg_left (h.trans m) (mul_nonneg hκ.le hr)
  have nn := mul_nonneg hr (mul_nonneg (FiveType.nrm_nonneg (blockLaw ν) f) (FiveType.nrm_nonneg (blockLaw ν) g))
  dsimp only [κ] at H
  change _≤1092820325/10^8*r*nrm (blockLaw ν) f*nrm (blockLaw ν) g
  linarith only [H,nn]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchTail
