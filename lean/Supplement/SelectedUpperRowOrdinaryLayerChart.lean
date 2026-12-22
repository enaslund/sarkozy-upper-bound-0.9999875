module

public import Supplement.SelectedUpperRowOrdinaryLayerChange
public import Supplement.SelectedUpperRowOrdinaryLayerPure

/-! The matching and folded kernels are normalized using their own signed row masses. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
variable {p : ℕ} [Fact p.Prime]

theorem raw_swap_matrix (d : Bool) (x y : Flat p) : Coll.rawKer (pinSwap (matrix d)) y x = Coll.rawKer (matrix d) x y := by
  have s := signs d
  rw [Coll.rawKer_indicator _ (pinSwap_signs s),Coll.rawKer_indicator _ s,edges d,edgesSwap d]
  by_cases h : Coll.Compatible (matrix d) x y
  · rw [ite_eq_left h,ite_eq_left ((PinnedSites.compatible_swap _ _ _).mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun hy=>h ((PinnedSites.compatible_swap _ _ _).mp hy))]

variable (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b)

theorem first_moments_matrix (s : Bool) :
    let μ := law hp W hb
    let K := Coll.rawKer (F:=ZMod p) (matrix s)
    let d := 100000*(√(p:ℝ))⁻¹
    |RowsA.mass μ K-1|≤d ∧ nrm μ (cen μ (kone μ K))≤d ∧ nrm μ (cen μ (kone' μ K))≤d := by
  intro μ K d
  have sg := signs s
  have good (x : Flat p) (hx : μ.weight x≠0) : x∈S b := by by_contra e;exact hx (ite_eq_right e)
  have L : nrm μ (fun x=>kone μ K x-1)≤d := nrm_le_of_abs_le _ _ (by positivity) (fun x hx=>point hp W hb (good x hx) s)
  have R : nrm μ (fun x=>kone' μ K x-1)≤d := nrm_le_of_abs_le _ _ (by positivity) (fun x hx=>by
    have eq : kone' μ K x = kone μ (Coll.rawKer (pinSwap (matrix s))) x :=
      sum_congr rfl fun y _=>congrArg (μ.weight y * ·) (raw_swap_matrix s y x).symm
    rw [eq]
    exact point_of_degrees hp W hb (good x hx) (pinSwap (matrix s)) (pinSwap_signs sg)
      (by intro j;rw [degreeSwap];cases s <;> decide) (by cases s <;> decide +kernel))
  have center (f : Flat p→ℝ) : nrm μ (cen μ f) ≤ nrm μ (fun x=>f x-1) := by
    have eq : cen μ f=cen μ (fun x=>f x-1) := by funext x; simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]; ring
    rw [eq]; exact RowsA.nrm_cen_le _ _
  refine ⟨?_,(center _).trans L,(center _).trans R⟩
  rw [RowsA.mass,kf_one_one,←μ.expect_const 1,←FiniteLaw.expect_sub]
  exact (Cuts.abs_expect_le_nrm μ _).trans L

theorem normalized_of_raw (s : Bool) (raw : PerpBound (law hp W hb) (Coll.rawKer (matrix s)) ((lead s+1/2)*(√(p:ℝ))⁻¹)) :
    let μ := law hp W hb
    FormBound μ (RowsA.chartKernel μ (Coll.rawKer (matrix s))) ((lead s+3/5)*(√(p:ℝ))⁻¹) := by
  let μ := law hp W hb
  let K := Coll.rawKer (F:=ZMod p) (matrix s)
  let r := (√(p:ℝ))⁻¹
  let d := 100000*r
  have hr : 0≤r := by positivity
  have rsmall : r≤1/10^30 := rate hp
  have d0 : 0≤d := by positivity
  have dsmall : d≤1/10^6 := by dsimp only [d];linarith
  obtain ⟨mass, left, right⟩ := first_moments_matrix hp W hb s
  change |RowsA.mass μ K-1|≤d at mass
  have Z : 999999/1000000≤RowsA.mass μ K := by linarith only [(abs_le.mp mass).1,dsmall]
  have Z0 : 0<RowsA.mass μ K := by linarith
  have div : d/(1-d) ≤ 100001*r := by
    rw [div_le_iff₀ (by linarith : 0<1-d)]
    dsimp only [d] at *
    nlinarith only [mul_le_mul_of_nonneg_right rsmall hr,hr]
  have L := (RowsA.nrm_dens1_sub_one μ K mass (by linarith) left).trans div
  have R := (RowsA.nrm_dens2_sub_one μ K mass (by linarith) right).trans div
  change FormBound μ (RowsA.chartKernel μ K) ((lead s+3/5)*r)
  intro f g
  have nf := FiveType.nrm_nonneg μ f
  have ng := FiveType.nrm_nonneg μ g
  have A := raw (cen μ f) (cen μ g) (expect_cen ..) (expect_cen ..)
  have pos : 0≤lead s := by cases s <;> norm_num [lead]
  have B := mul_le_mul (mul_le_mul_of_nonneg_left (RowsA.nrm_cen_le μ f) (show 0≤(lead s+1/2)*r by positivity))
    (RowsA.nrm_cen_le μ g) (FiveType.nrm_nonneg _ _) (mul_nonneg (by positivity) nf)
  have per : |kf μ K (cen μ f) (cen μ g)|/RowsA.mass μ K ≤ ((lead s+51/100)*r)*nrm μ f*nrm μ g := by
    rw [div_le_iff₀ Z0]
    have A' := A.trans B
    have U := mul_le_mul_of_nonneg_left Z (show 0≤((lead s+51/100)*r)*nrm μ f*nrm μ g by positivity)
    have h := mul_nonneg hr (mul_nonneg nf ng)
    cases s <;> norm_num only [lead,Bool.false_eq_true,ite_false,ite_true] at A' U ⊢ <;> linarith only [A',U,h]
  have l := (abs_ip_le μ f _).trans (mul_le_mul_of_nonneg_left L nf)
  have r' := (abs_ip_le μ _ g).trans (mul_le_mul_of_nonneg_right R ng)
  rw [RowsA.chart_centring μ K Z0.ne']
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos Z0,abs_mul]
  apply (add_le_add per (mul_le_mul l r' (abs_nonneg _) (mul_nonneg nf (by positivity)))).trans
  have rb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rsmall hr) nf) ng
  have hp0 := mul_nonneg hr (mul_nonneg nf ng)
  change _ ≤ ((lead s+3/5)*r)*nrm μ f*nrm μ g
  linarith only [rb,hp0]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
