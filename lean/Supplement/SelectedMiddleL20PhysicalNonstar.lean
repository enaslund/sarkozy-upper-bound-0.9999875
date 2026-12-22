module

public import Supplement.SelectedMiddleL20CylinderPartition
public import Supplement.SelectedMiddleL20ExtractionFactors
public import Supplement.SelectedMiddleL20NonstarChart
public import Sarkozy.DLK.Basic

/-! Full two-sided nonstar norm of the physical six-label chamber cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Cylinder
open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.L20Cap Sarkozy.SpectralD

variable {p : ℕ} [Fact p.Prime]

private theorem class_bound (hp : 2^24≤p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) G6).Nonempty) (i : Row) (f g : (V→ZMod p)→ℝ) :
    |(graphLaw G6 hne).expect (fun x => f x*(graphLaw G6 hne).expect
      (fun y => (∑ S ∈ family i,∏ e ∈ S,chiPair D20Z e x y)*g y))| ≤
      ((integerPrice (data i):ℝ)*8)*(Real.sqrt p)⁻¹^2*
        Real.sqrt ((graphLaw G6 hne).expect (fun x => f x^2))*Real.sqrt ((graphLaw G6 hne).expect (fun y => g y^2)) := by
  have H := extraction_compressed_class_two (by omega) h4 hW G6 D20Z (by decide +kernel)
    D20Z_antisymm hne (by simp : Fintype.card V≤6) (ehat:=1/1000)
    (fun j => by simpa only [ZMod.card,Nat.cast_ofNat] using ExtractionFactors.error hp j) (by norm_num)
    ExtractionFactors.degree Ex16 (P (data i)) (A (data i)) (fun _ he => (mem_filter.mp he).2)
    (valid i) (W (data i)) (witness i) (X (data i)) (Y (data i)) (cover i) f g
  simp only [ZMod.card] at H
  apply H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hfac : (2:ℝ)^twoCycleCount (witnessIdx (P (data i)) (W (data i)))≤2 :=
    (pow_le_pow_right₀ (by norm_num) (cmp_twoCycleCount_le_one _)).trans_eq (pow_one _)
  have hfee : Real.sqrt ((2:ℝ)^(data i).e) ≤ integerPrice (data i) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast price_sq i⟩
  have he := ExtractionFactors.cost_exp hp (occupancy i)
  have hL := ExtractionFactors.lambda hp
  rw [←exposure i] at hfee
  have htR := mul_le_mul (mul_le_mul ((mul_le_mul_of_nonneg_right hfac (sq_nonneg ((Real.sqrt (p:ℝ))⁻¹)))) hfee
        (Real.sqrt_nonneg _) (by positivity)) hL.2 hL.1 (by positivity)
  apply (mul_le_mul htR he (Real.exp_pos _).le (by positivity)).trans_eq
  ring

theorem chart (hp : 2^24≤p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) G6).Nonempty) (f g : (V→ZMod p)→ℝ) :
    |(graphLaw G6 hne).expect (fun x => f x*(graphLaw G6 hne).expect
      (fun y => Kns x y*g y))|≤12472/(p:ℝ)*
        Real.sqrt ((graphLaw G6 hne).expect (fun x => f x^2))*Real.sqrt ((graphLaw G6 hne).expect (fun y => g y^2)) := by
  let μ := graphLaw G6 hne
  let N := (Real.sqrt (p:ℝ))⁻¹^2*Real.sqrt (μ.expect (fun x => f x^2))*Real.sqrt (μ.expect (fun y => g y^2))
  have split (x y : V→ZMod p) : Kns x y=∑ i : Row,∑ S∈family i,∏ e∈S,chiPair D20Z e x y := by
    simp only [Kns,one_mul,←exhaustive,sum_biUnion disjoint_classes]
  simp_rw [split,sum_mul,cmp_expect_sum,mul_sum]
  rw [cmp_expect_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ i : Row, (integerPrice (data i):ℝ)*(8*N) := by
           apply sum_le_sum; intro i _
           have H := class_bound hp hW h4 hne i f g
           simp_rw [sum_mul,cmp_expect_sum,mul_sum] at H
           apply H.trans_eq; dsimp only [N,μ]; ring
       _ = 1559*(8*N) := by rw [←sum_mul]; congr 1; exact_mod_cast price_sum
       _ = _ := by dsimp only [N,μ]; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]; ring

/-- The complete raw nonstar Hilbert operator is at most 12,472/p on every
selected middle chamber prime, using Weil and the four-cycle literature estimate. -/
theorem selected (hp : 2^24≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle)
    (hn : (injLabellings (ZMod p) cut.G).Nonempty) (v : EuclideanSpace ℝ (Half→ZMod p)) :
    ‖Cx.nsOp cut hn v‖≤12472/(p:ℝ)*‖v‖ := by
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  exact selected_nonstar_of_chart (by positivity) (injLabellings_G6_nonempty h6)
    (chart hp (weilBound_of_target w p (by omega)) (DLK.fourCycleBound four (by omega)) _) hn v

end Sarkozy.RecordInduction.MiddleRoot.L20.Cylinder
