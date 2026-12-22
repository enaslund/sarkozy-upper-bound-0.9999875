module

public import Supplement.SelectedUpperRowDoubleClasses

/-! Uniform pinned vertex factors for each of the ordinary six-by-six classes. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes

open Finset Sarkozy.FiveType Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Extraction

variable {p : ℕ} [Fact p.Prime]

theorem transposed : pinNX sign=pinNY sign := by decide +kernel

omit [Fact p.Prime] in
theorem tiny (hp : 10^14≤p) {z : ℕ} (hz : z≤6) {d : ℕ} (hd : d≤4) : ePin p 6 z d ≤ 1/100000 := by
  have hr := RowFoldE.inv_sqrt_le hp
  have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))) hr 2
  have he := ePin_mono (p:ℝ) 6 z hd
  apply he.trans
  have hz' : (z:ℝ)≤6 := by exact_mod_cast hz
  have h := mul_le_mul_of_nonneg_right (show (12:ℝ)+z≤18 by linarith)
    (sq_nonneg ((√(p:ℝ))⁻¹))
  unfold ePin
  norm_num only [Nat.cast_ofNat]
  nlinarith only [h,hr2,hr]

theorem pe_price (hp : 10^14≤p) {z : ℕ} (hz : z≤6) {d : ℕ} (hd : d≤4) :
    peF p 6 z 0 0 d ≤ 10001/10000 := by
  have hpos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 := tiny hp hz (show 0≤4 by decide)
  have h4 := tiny hp hz hd
  have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))) (RowFoldE.inv_sqrt_le hp) 2
  have h := peF_le hpos (h0.trans_lt (by norm_num)) 0 d
  apply h.trans
  rw [div_le_iff₀ (by linarith)]
  simp only [zero_add,Nat.cast_ofNat]
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd
  nlinarith only [h0,h4,hr2,mul_le_mul_of_nonneg_left ht
    (show 0≤(√(p:ℝ))⁻¹^2*6 by positivity)]

theorem root_price (t : ℕ) : √((2:ℝ)^t) ≤ (2:ℝ)^(t/2)*
    ((if t%2=0 then (1000:ℝ) else 1415)/1000) := by
  let k := t/2
  have he : t=2*k+t%2 := by dsimp only [k]; omega
  conv_lhs => rw [he,pow_add,pow_mul,←pow_mul,(by omega : 2*k=k*2),pow_mul,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  by_cases h : t%2=0
  · simp [h,k]
  · have h1 : t%2=1 := by omega
    simp only [h1,one_ne_zero,↓reduceIte,pow_one,k]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg (2:ℝ)]

theorem correction (hp : 10^14≤p) {z : ℕ} (hz : z≤6) (R : Record)
    (hV : (witV R.w).card=2) (hW : (witW R.w).card=2) :
    let V := witV R.w
    let W := witW R.w
    √(peFactor p 6 z 0 (zeroPins p) (free R) V W (univ \ V) (univ \ W)) /
      (1-ePin p 6 z 0)^2 ≤ 1001/1000 := by
  intro V W
  have hpos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he := tiny hp hz (show 0≤4 by decide)
  have hfree (e : Edge) (h : e∈free R) : sign e.1 e.2≠0 := (mem_filter.mp (mem_sdiff.mp h).1).2
  have hx (i) : (intH (free R) i).card≤4 :=
    (pe_intH_card_le hfree i).trans (by rw [transposed]; exact (degree i).le)
  have hy (j) : (peColH (free R) j).card≤4 := (pe_colH_card_le hfree j).trans (degree j).le
  have prodBound (s : Finset (Fin 6)) (hs : s.card=4) (d : Fin 6→ℕ) (hd : ∀ i,d i≤4) :
      (∏ i∈s, peF p 6 z 0 0 (d i)) ≤ (10001/10000:ℝ)^4 := by
    calc
      _ ≤ ∏ _i∈s, (10001/10000:ℝ) := prod_le_prod₀
        (fun i _ => peF_nonneg hpos (he.trans_lt (by norm_num)) _ _)
        (fun i _ => pe_price hp hz (hd i))
      _ = _ := by rw [prod_const,hs]
  have hv : (univ \ V).card=4 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hV]
  have hw : (univ \ W).card=4 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hW]
  have hcomp (A : Finset (Fin 6)) : A∪(univ \ A)=univ := by ext x; simp
  have hfac : peFactor p 6 z 0 (zeroPins p) (free R) V W (univ \ V) (univ \ W) ≤
      ((10001/10000:ℝ)^4)^2 := by
    rw [peFactor,hcomp,hcomp]
    simp only [sdiff_self,bot_eq_empty,prod_empty,one_mul,pin_count,mul_one,sq]
    exact mul_le_mul (prodBound _ hw _ hy) (prodBound _ hv _ hx)
      (prod_nonneg fun i _ => peF_nonneg hpos (he.trans_lt (by norm_num)) _ _) (by positivity)
  have hr := (Real.sqrt_le_sqrt hfac).trans_eq (Real.sqrt_sq (by positivity))
  have hden := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1-1/100000)
    (by linarith : 1-1/100000≤1-ePin p 6 z 0) 2
  rw [div_le_iff₀ (by linarith : (0:ℝ)<(1-ePin p 6 z 0)^2)]
  linarith

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
