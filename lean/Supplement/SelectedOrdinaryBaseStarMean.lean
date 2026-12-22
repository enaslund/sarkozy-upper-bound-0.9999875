module

public import Supplement.SelectedOrdinaryBaseCharacters
public import Supplement.SelectedUpperRowOrdinaryLayerWeights
public import Sarkozy.JointRows.StarGramCount

/-! Only exact star supports contained in the physical neighbourhood carry a
nonzero coefficient. Their weighted powerset has mass three to its degree. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.Labellings Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]

theorem row_mean (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (A : I→Finset I→ℝ) (N : I→Finset I) (D : ℕ) (degree : ∀i,(N i).card≤D)
    (unit : ∀i T,|A i T|≤1) (supported : ∀i T,A i T≠0 → T⊆N i)
    (f g : Flat p→ℝ) (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let ν := sites hp W hb
    |bform ν ν (fun x y=>∑i,∑T∈J,A i T*((∏j∈T,(mchi (ν j) (x i)+phi (ν j) (x i) (y j)))-
        ∏j∈T,phi (ν j) (x i) (y j))) f g|≤
    12*3^D*κ*(√(p:ℝ))⁻¹*(46*(√(p:ℝ))⁻¹)*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  intro ν
  let β := 46*(√(p:ℝ))⁻¹
  have pos : 0≤β := by dsimp [β];positivity
  have le : β≤1 := by dsimp only [β];linarith only [rate hp]
  let C := κ*(√(p:ℝ))⁻¹*β*nrm (blockLaw ν) f*nrm (blockLaw ν) g
  have nn : 0≤C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num [κ,c]) (by positivity)) pos) (FiveType.nrm_nonneg ..)) (FiveType.nrm_nonneg ..)
  simp only [bform_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑_i:I,(3:ℝ)^D*C := by
      apply sum_le_sum;intro i _
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _≤∑T∈J,if T⊆N i then (2:ℝ)^T.card*C else 0 := by
          apply sum_le_sum;intro T _
          by_cases sub : T⊆N i
          · rw [ite_eq_left sub]
            have h := rowMean_term_bound (by omega : p≠2) ν ν i T (unit i T) (by norm_num [κ,c] : 0≤κ) pos le
              (density hp W hb i) (fun j _=>density hp W hb j) (fun j _=>mean_on_sites hp W hb i j) f g hg
            exact h.trans_eq (by dsimp only [C];ring)
          · have zero : A i T=0 := by_contra fun h=>sub (supported i T h)
            simp [zero,sub,bform]
        _≤∑T∈(N i).powerset,(2:ℝ)^T.card*C := by
          rw [←sum_filter]
          exact sum_le_sum_of_subset_of_nonneg (fun T h=>mem_powerset.mpr (mem_filter.mp h).2)
            (fun T _ _=>mul_nonneg (by positivity) nn)
        _≤(3:ℝ)^D*C := by
          rw [←sum_mul]
          apply mul_le_mul_of_nonneg_right _ nn
          have h := prod_one_add (f:=fun _ : I=>(2:ℝ)) (N i)
          simp only [prod_const,show (1:ℝ)+2=3 by norm_num] at h
          rw [←h]
          exact pow_le_pow_right₀ (by norm_num) (degree i)
    _=_ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];dsimp only [C,β];ring

def degree (d : Bool) : ℕ := if d then 6 else 4

theorem mean_kernel (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (d : Bool) (f g : Flat p→ℝ) (hf : (blockLaw (sites hp W hb)).expect f=0) (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let ν := sites hp W hb
    |bform ν ν (meanKernelPrime ν (coeff d) J) f g|≤
      24*3^(degree d)*κ*(√(p:ℝ))⁻¹*(46*(√(p:ℝ))⁻¹)*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  intro ν
  have unit (i j : I) : |coeff d i j|≤1 := by
    unfold coeff;rcases signs d i j with h|h|h <;> rw [h] <;> norm_num
  have rx (i j : I) (n : j∉pinNX (matrix d) i) : coeff d i j=0 := by
    simpa [pinNX,coeff] using n
  have cy (i j : I) (n : i∉pinNY (matrix d) j) : coeff d i j=0 := by
    simpa [pinNY,coeff] using n
  have hr := row_mean hp W hb (rowParityCoef (p:=p) (coeff d)) (pinNX (matrix d)) (degree d) (by cases d <;> decide +kernel)
    (abs_rowParityCoef_le_one (coeff d) unit) (fun i T nz=>prod_support _ _ (rx i) T (mul_ne_zero_iff.mp nz).2) f g hg
  have hc := row_mean hp W hb (coefB (coeff d)) (pinNY (matrix d)) (degree d) (by cases d <;> decide +kernel)
    (abs_coefB_le_one (coeff d) unit) (fun j T nz=>prod_support _ _ (fun i=>cy i j) T nz) g f hf
  unfold meanKernelPrime
  rw [bform_add]
  apply (abs_add_le _ _).trans
  nth_rw 2 [bform_swap]
  exact (add_le_add hr hc).trans_eq (by ring)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
