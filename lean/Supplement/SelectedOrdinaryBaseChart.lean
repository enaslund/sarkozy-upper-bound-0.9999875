module

public import Supplement.SelectedOrdinaryBaseReference
public import Supplement.SelectedOrdinaryBaseMatchChange
public import Supplement.SelectedOrdinaryJointChartError

/-! A single chart estimate keeps the actual matching and folded normalization
separate. Its low-prime errors include all compressed classes and the strict
cross-injection correction, with both functions still measured on the strict law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.ExtractionK
open PinnedSites (expectation)
open ReservedFold (cov)
open Sarkozy.PartVLaws
open OrdinaryLayer.Joint (sk)
variable {p : ℕ} [Fact p.Prime]

abbrev chartFloor := 180000000000000
omit [Fact p.Prime] in
theorem small_of_chart (h : chartFloor≤p) : 10^14≤p := (by decide : 10^14≤chartFloor).trans h
omit [Fact p.Prime] in
theorem rate_selected (h : chartFloor≤p) : (√(p:ℝ))⁻¹≤3/40000000 := by
  have le : (40000000/3:ℝ)≤√(p:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg p)).mpr (by
    have n : (180000000000000:ℝ)≤p := by exact_mod_cast h
    linarith only [n])
  rw [←one_div,div_le_div_iff₀ (by linarith only [le] : 0<√(p:ℝ)) (by norm_num : (0:ℝ)<40000000)]
  linarith only [le]

def Replayed (d : Bool) : Prop := ∑e∈Compressed.physical d,Compressed.groupSum d e≤codePrice d
def Centered (μ : FiniteLaw (Flat p)) (d : Bool) : Prop :=
  nrm μ (cen μ (kone μ (Coll.rawKer (matrix d))))≤1000*(√(p:ℝ))⁻¹ ∧
  nrm μ (cen μ (kone' μ (Coll.rawKer (matrix d))))≤1000*(√(p:ℝ))⁻¹

noncomputable abbrev chartPrice (d : Bool) : ℝ := if d then 48/10 else 11/10
theorem error_price (d : Bool) {r : ℝ} (r0 : 0≤r) (r1 : r≤3/40000000) :
    RowsA.cconst (100000*r) (strictPrice d*r) (((13/5)*(codePrice d:ℝ)+589824)*r^2) (1000*r)≤chartPrice d*r := by
  have hD : 397/400≤1-100000*r := by linarith only [r1]
  have z : 0<1-100000*r := (by norm_num : (0:ℝ)<397/400).trans_le hD
  have r2 := mul_le_mul_of_nonneg_right r1 r0
  have lin : (100000*r*(strictPrice d*r)+((13/5)*(codePrice d:ℝ)+589824)*r^2)/(1-100000*r)≤(chartPrice d-1/10)*r := by
    rw [div_le_iff₀ z]
    cases d <;> norm_num only [strictPrice,codePrice,chartPrice,Bool.false_eq_true,ite_false,ite_true,Nat.cast_ofNat] <;>
      nlinarith only [r2,r0]
  have sq : (1000*r)^2/(1-100000*r)^2≤1/10*r := by
    rw [div_le_iff₀ (sq_pos_of_pos z)]
    have lo := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤397/400) hD 2) r0
    nlinarith only [r2,lo,r0]
  unfold RowsA.cconst
  linarith only [lin,sq]

theorem chart_error (lo : chartFloor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (h4 : Sarkozy.Extraction.FourCycleBound p) (d : Bool) (tbl : Replayed d) (D : Centered (law (small_of_chart lo) W hb) d)
    (f g : Flat p→ℝ) :
    let μ := law (small_of_chart lo) W hb
    let r := (√(p:ℝ))⁻¹
    |kf μ (RowsA.chartKernel μ (Coll.rawKer (matrix d))) f g-kf μ (sk p d) (cen μ f) (cen μ g)|≤
       chartPrice d*r*nrm μ f*nrm μ g := by
  intro μ r
  have hp := small_of_chart lo
  have hr := rate_selected lo
  have ns := Compressed.nonstar_of_total d hp W h4 _ (cap b) _ (pin_signs hb) (pin_mem b) (fun i=>(pin_degree hb i).le) μ (fun _=>rfl) _ tbl
  have coll := collision_matrix d hp W _ (cap b) _ (pin_signs hb) (pin_mem b) (fun i=>(pin_degree hb i).le) μ (fun _=>rfl)
  let K := Coll.rawKer (F:=ZMod p) (matrix d)
  have mass : |RowsA.mass μ K-1|≤100000*r := by
    rw [RowsA.mass,kf_one_one,←μ.expect_const 1,←FiniteLaw.expect_sub]
    apply (Cuts.abs_expect_le_nrm μ _).trans
    exact nrm_le_of_abs_le μ _ (by positivity) (fun x hx=>point hp W hb (by by_contra n;exact hx (ite_eq_right n)) d)
  have v := RowsA.row_error_bound μ K (sk p d) (Coll.nsKer (matrix d)) (pinKer (matrix d))
    (fun x y _ _=>Coll.rawKer_expansion (matrix d) x y) mass (by dsimp only [r];linarith only [hr])
    (show 0 ≤ strictPrice d*r by cases d <;> norm_num only [strictPrice,Bool.false_eq_true,ite_false,ite_true] <;> positivity)
    (strict_star hp h3 W hb d (OrdinaryLayer.scalar h3 d)) ns coll
    (N:=((13/5)*(codePrice d:ℝ)+589824)*r^2) (by dsimp only [r];ring_nf;rfl) D.1 D.2 f g
  exact v.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (error_price d (by positivity) hr)
    (FiveType.nrm_nonneg _ _)) (FiveType.nrm_nonneg _ _))

theorem cov_error (lo : chartFloor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (h4 : Sarkozy.Extraction.FourCycleBound p) (d : Bool) (tbl : Replayed d) (D : Centered (law (small_of_chart lo) W hb) d)
    (P : FiniteLaw (Flat p×Flat p)) (H : FlatPair P b (matrix d)) (f g : Flat p→ℝ) :
    let μ := law (small_of_chart lo) W hb
    let r := (√(p:ℝ))⁻¹
    |cov P f g-kf μ (sk p d) (cen μ f) (cen μ g)|≤chartPrice d*r*nrm μ f*nrm μ g := by
  intro μ r
  obtain ⟨q,q0,h⟩:=scaled (small_of_chart lo) W hb (matrix d) (signs d) P H
  obtain ⟨_,eq⟩:=expectation q0 h
  have form:=chart_error lo h3 W hb h4 d tbl D f g
  change |kf μ (RowsA.chartKernel μ (Coll.rawKer (matrix d))) f g - kf μ (sk p d) (cen μ f) (cen μ g)|≤_ at form
  rw [chart_form,dens1_moment,dens2_moment,eq,eq,eq] at form
  simpa only [ReservedFold.cov,mul_one,one_mul] using form

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
