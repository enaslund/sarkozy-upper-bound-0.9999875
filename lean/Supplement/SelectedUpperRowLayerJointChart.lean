module

public import Supplement.SelectedUpperRowLayerFoldVerified

/-! The common-mass signed comparison removes both marginal rank-one terms and all nonstars. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
variable {p : ℕ} [Fact p.Prime]

theorem raw_center (μ : FiniteLaw (Flat p)) (s : Exterior.Sign) (f g : Flat p→ℝ) :
    kf μ (Coll.rawKer s) (cen μ f) (cen μ g) =
      kf μ (Coll.starKer s) (cen μ f) (cen μ g) +
      kf μ (Coll.nsKer s) (cen μ f) (cen μ g) -
      kf μ (pinKer s) (cen μ f) (cen μ g) := by
  simp only [kf,Coll.rawKer_expansion,mul_add,mul_sub,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_one]
  have zero : ∑ x,∑ y,μ.weight x*μ.weight y*(cen μ f x*cen μ g y)=0 := by
    calc
      _ = μ.expect (cen μ f) * μ.expect (cen μ g) := by
        unfold FiniteLaw.expect
        rw [sum_mul]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        exact sum_congr rfl fun y _=>by ring
      _ = 0 := by rw [expect_cen,zero_mul]
  rw [zero,zero_add]

theorem chart_error (hp : 10^14≤p) (μ : FiniteLaw (Flat p)) (s : Exterior.Sign) {n c : ℝ}
    (ans : FormBound μ (Coll.nsKer s) (n*(√(p:ℝ))⁻¹^2))
    (col : FormBound μ (pinKer s) (c*(√(p:ℝ))⁻¹^2))
    (mom : let K := Coll.rawKer (F:=ZMod p) s
           let d := 1500*(√(p:ℝ))⁻¹
           |RowsA.mass μ K-1|≤d ∧ nrm μ (cen μ (kone μ K))≤d ∧ nrm μ (cen μ (kone' μ K))≤d)
    (f g : Flat p→ℝ) :
    let Z := RowsA.mass μ (Coll.rawKer s)
    |Z*kf μ (RowsA.chartKernel μ (Coll.rawKer s)) f g -
     kf μ (Coll.starKer s) (cen μ f) (cen μ g)| ≤
      ((n+c+2260000)*(√(p:ℝ))⁻¹^2)*nrm μ f*nrm μ g := by
  let K := Coll.rawKer (F:=ZMod p) s
  let Z := RowsA.mass μ K
  let r := (√(p:ℝ))⁻¹
  let d := 1500*r
  change |Z*kf μ (RowsA.chartKernel μ K) f g-_| ≤ ((n+c+2260000)*r^2)*_ * _
  change |Z-1|≤d ∧ nrm μ (cen μ (kone μ K))≤d ∧ nrm μ (cen μ (kone' μ K))≤d at mom
  obtain ⟨mass,left,right⟩ := mom
  have hr : 0≤r := by positivity
  have rsmall : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have dsmall : d≤1/1000 := by dsimp only [d];linarith
  have Z0 : 0<Z := by linarith only [(abs_le.mp mass).1,dsmall]
  have Zhi : Z≤1001/1000 := by linarith only [(abs_le.mp mass).2,dsmall]
  have div : d/(1-d) ≤ 1502*r := by
    rw [div_le_iff₀ (by linarith : 0<1-d)]
    dsimp only [d] at *
    nlinarith only [mul_le_mul_of_nonneg_right rsmall hr,hr]
  have L := (RowsA.nrm_dens1_sub_one μ K mass (by linarith) left).trans div
  have R := (RowsA.nrm_dens2_sub_one μ K mass (by linarith) right).trans div
  have nf := FiveType.nrm_nonneg μ f
  have ng := FiveType.nrm_nonneg μ g
  have lift (A : Flat p→Flat p→ℝ) (B : ℝ) (h : FormBound μ A B) :
      |kf μ A (cen μ f) (cen μ g)|≤B*nrm μ f*nrm μ g := by
    apply (h _ _).trans
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (RowsA.nrm_cen_le μ f) (RowsA.nrm_cen_le μ g)
      (FiveType.nrm_nonneg _ _) nf) (RowsA.FormBound.nonneg' h)
  have hn := lift _ _ ans
  have hc := lift _ _ col
  let rank := ip μ f (fun x=>RowsA.dens1 μ K x-1) * ip μ (fun y=>RowsA.dens2 μ K y-1) g
  have l := (abs_ip_le μ f _).trans (mul_le_mul_of_nonneg_left L nf)
  have v := (abs_ip_le μ _ g).trans (mul_le_mul_of_nonneg_right R ng)
  have rankbound : |Z*rank|≤2260000*r^2*nrm μ f*nrm μ g := by
    rw [abs_mul,abs_of_pos Z0,show |rank|=|ip μ f (fun x=>RowsA.dens1 μ K x-1)| *
      |ip μ (fun y=>RowsA.dens2 μ K y-1) g| from abs_mul ..]
    apply (mul_le_mul Zhi (mul_le_mul l v (abs_nonneg _) (mul_nonneg nf (by positivity)))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans
    nlinarith only [mul_nonneg (sq_nonneg r) (mul_nonneg nf ng)]
  have chart : Z*kf μ (RowsA.chartKernel μ K) f g =
      kf μ K (cen μ f) (cen μ g) - Z*rank := by
    rw [RowsA.chart_centring μ K Z0.ne']
    change Z*(_/Z-rank)=_
    field_simp
  rw [chart]
  change |_ - _ - _|≤_
  rw [show kf μ K (cen μ f) (cen μ g)=_ from raw_center μ s f g]
  rw [show kf μ (Coll.starKer s) (cen μ f) (cen μ g) +_ -_ -_ - kf μ (Coll.starKer s) (cen μ f) (cen μ g)=
    kf μ (Coll.nsKer s) (cen μ f) (cen μ g)-kf μ (pinKer s) (cen μ f) (cen μ g)-Z*rank by ring]
  apply ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
  apply (add_le_add (add_le_add hn hc) rankbound).trans
  dsimp only [r]
  ring_nf
  exact le_rfl

theorem covariance_chart (μ : FiniteLaw (Flat p)) (s : Exterior.Sign) (P : FiniteLaw (Flat p×Flat p))
    {q : ℝ} (q0 : 0<q) (h : ∀x y,μ.weight x*μ.weight y*Coll.rawKer s x y=q*P.weight (x,y))
    (f g : Flat p→ℝ) :
    kf μ (RowsA.chartKernel μ (Coll.rawKer s)) f g=ReservedFold.cov P f g := by
  have eq := (expectation q0 h).2
  rw [chart_form,dens1_moment,dens2_moment,eq,eq,eq]
  simp only [ReservedFold.cov,mul_one,one_mul]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
