module

public import Supplement.SelectedMiddleCoherentLayerTriangles
public import Sarkozy.PositiveRoots.CoherentDiagonalMaps

/-! On the independent triple cube an injective row of the soft triangle has
mass exactly (1+1/p)^3. The injectivity-restricted triangle therefore has
square row mass at most 65 on the selected range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel Sarkozy.Labellings Sarkozy.Cuts

variable {p : ℕ} [Fact p.Prime]

theorem triangle_column_mean (h3 : p%4=3) (x : Triple p) (hx : Function.Injective x) (j : Fin 3) :
    (fieldLaw p).expect (triangleColumn x j)=1+(p:ℝ)⁻¹ := by
  let a := x (before j)
  let b := x (after j)
  have ne : a ≠ b := hx.ne ((by decide +kernel : ∀ i : Fin 3, before i≠after i) j)
  have ch : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have neg := Sarkozy.JointRows.PaleyGauss.chi_neg_one h3
  have h (t : ZMod p) : triangleColumn x j t=1+chi (t-a)-chi (t-b)-chi (t-a)*chi (t-b) := by
    change (1+chi (t-a))*(1+chi (b-t))=_
    rw [show chi (b-t)= -chi (t-b) from chi_sub_comm neg b t]
    ring
  have hp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp_rw [fieldLaw,FiniteLaw.expect_uniform,h,sum_sub_distrib,sum_add_distrib,
    sum_chi_shift ch,sum_chi_mul_chi ch,ite_eq_right ne]
  simp [ZMod.card,div_eq_mul_inv]
  field_simp

theorem triangle_row_mean (h3 : p%4=3) (x : Triple p) (hx : Function.Injective x) :
    (FiniteLaw.uniform (Triple p)).expect (triangleKernel x)=(1+(p:ℝ)⁻¹)^3 := by
  unfold triangleKernel
  rw [Sarkozy.Functional.expect_uniform_pi_prod]
  change (∏ j, (fieldLaw p).expect (triangleColumn x j))=_
  simp only [triangle_column_mean h3 x hx,prod_const,card_univ,Fintype.card_fin]

noncomputable def injectiveTriangle (x y : Triple p) : ℝ :=
  if Function.Injective x ∧ Function.Injective y then triangleKernel x y else 0

theorem injectiveTriangle_symmetric (x y : Triple p) : injectiveTriangle x y=injectiveTriangle y x := by
  unfold injectiveTriangle
  rw [triangle_symmetric y x]
  congr 1; exact propext and_comm

theorem triangle_row_square (h3 : p%4=3) (hp : 2^45≤p) (x : Triple p) :
    (FiniteLaw.uniform (Triple p)).expect (fun y=>injectiveTriangle x y ^ 2) ≤ 65 := by
  classical
  let μ := FiniteLaw.uniform (Triple p)
  by_cases hx : Function.Injective x
  · have point (y : Triple p) : injectiveTriangle x y ^ 2 ≤ 64*triangleKernel x y := by
      have b := triangle_range x y
      unfold injectiveTriangle
      split
      · rw [sq];exact mul_le_mul_of_nonneg_right b.2 b.1
      · nlinarith only [b.1]
    have bd := μ.expect_mono point
    rw [FiniteLaw.expect_const_mul,triangle_row_mean h3 x hx] at bd
    have hq := (prime_radius hp).2.2.1
    have u : 0≤1+(p:ℝ)⁻¹ := by positivity
    refine bd.trans ?_
    calc _ ≤ 64*(1+(Q:ℝ))^3 := by gcongr
         _ ≤ _ := by norm_num [Q]
  · simp [injectiveTriangle,hx,FiniteLaw.expect_const]

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
