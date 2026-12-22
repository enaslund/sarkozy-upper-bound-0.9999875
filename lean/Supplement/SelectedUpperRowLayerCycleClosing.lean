module

public import Supplement.SelectedUpperRowLayerCycleStar
public import Supplement.SelectedUpperRowLayerCycleRemainder
public import Supplement.SelectedUpperRowLayerCycleVerified
public import Sarkozy.JointRows.ChartVariance

/-! Convert the charged star and the quadratic remainders to the true
correlation of one rotation orbit. Both norms are taken in the actual
marginal law of the physical pair. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

private theorem normalized_corr {X : Type} [Fintype X] (μ : FiniteLaw X) (K : X→X→ℝ)
    (P : FiniteLaw (X×X)) {s R Z : ℝ} (Z0 : 0<Z)
    (wt : ∀ x y,μ.weight x*μ.weight y*K x y=Z*P.weight (x,y))
    (hR : 0<R) (left : ∀ x, μ.weight x≠0 → R⁻¹≤RowsA.dens1 μ K x)
    (right : ∀ y, μ.weight y≠0 → R⁻¹≤RowsA.dens2 μ K y)
    (H : FormBound μ (RowsA.chartKernel μ K) s) : CorrLe P Prod.fst Prod.snd (s*R) := by
  have form (f g : X→ℝ) : kf μ K f g=Z*P.expect (fun z=>f z.1*g z.2) := by
    unfold kf FiniteLaw.expect;rw [Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun x _=>?_;rw [mul_sum]
    refine sum_congr rfl fun y _=>?_;linear_combination (f x*g y)*(wt x y)
  have mass : RowsA.mass μ K=Z := by simpa only [RowsA.mass,one_mul,FiniteLaw.expect_const,mul_one] using form (fun _=>1) (fun _=>1)
  have eq (f g : X→ℝ) : kf μ K f g/RowsA.mass μ K=P.expect (fun z=>f z.1*g z.2) := by rw [mass,form,mul_div_cancel_left₀ _ Z0.ne']
  have e1 (f : X→ℝ) : μ.expect (fun x=>RowsA.dens1 μ K x*f x)=P.expect (fun z=>f z.1) := by
    rw [dens1_moment,eq];simp only [mul_one]
  have e2 (g : X→ℝ) : μ.expect (fun y=>RowsA.dens2 μ K y*g y)=P.expect (fun z=>g z.2) := by
    rw [dens2_moment,eq];simp only [one_mul]
  intro f g hf hg
  have B := chart_variance_bound μ K (mass.trans_ne Z0.ne') H hR left right f g
  rw [chart_form,eq,e1,e2,hf,hg,zero_mul,sub_zero] at B
  have v1 : wvar μ (RowsA.dens1 μ K) f=P.expect (fun z=>f z.1^2) := by
    unfold wvar;rw [e1 (fun u=>f u^2),e1 f,hf];ring
  have v2 : wvar μ (RowsA.dens2 μ K) g=P.expect (fun z=>g z.2^2) := by
    unfold wvar;rw [e2 (fun u=>g u^2),e2 g,hg];ring
  simpa only [v1,v2] using B

private theorem error_price {r : ℝ} (hr : 0≤r) (h : r≤1/10000000) :
    RowsA.cconst (100*r) ((82/10)*r) (200000*r^2) (100*r)≤(1/10)*r := by
  have den : (99/100:ℝ)≤1-100*r := by linarith
  have pos : 0<1-100*r := by linarith
  have r2 := mul_le_mul_of_nonneg_right h hr
  have a : (100*r*((82/10)*r)+200000*r^2)/(1-100*r)≤(1/20)*r := by
    rw [div_le_iff₀ pos];nlinarith only [r2,mul_le_mul_of_nonneg_right den hr,hr]
  have b : (100*r)^2/(1-100*r)^2≤(1/20)*r := by
    rw [div_le_iff₀ (sq_pos_of_pos pos)]
    have d := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/100) den 2
    nlinarith only [mul_le_mul_of_nonneg_right d hr,r2,hr]
  unfold RowsA.cconst;linarith only [a,b]

theorem corr_of_data (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) (t : Fin 2) (hn : (fibre b t).Nonempty)
    (Z : ℝ) (hZ : 0<Z)
    (wt : ∀ x y,(ref hp h3 W b hb t).weight x*(ref hp h3 W b hb t).weight y*Coll.rawKer sign x y=
      Z*(partLaw b t hn).weight (x,y))
    (row : ∀ x,(ref hp h3 W b hb t).weight x≠0 → |kone (ref hp h3 W b hb t) (Coll.rawKer sign) x-1|≤100*(√(p:ℝ))⁻¹)
    (symm : ∀x y:T p,Coll.rawKer sign x y=Coll.rawKer sign y x)
    (mom : let μ := ref hp h3 W b hb t;let K := Coll.rawKer (F:=ZMod p) sign;let d := 100*(√(p:ℝ))⁻¹
           |RowsA.mass μ K-1|≤d ∧ nrm μ (cen μ (kone μ K))≤d ∧ nrm μ (cen μ (kone' μ K))≤d) :
    CorrLe (partLaw b t hn) Prod.fst Prod.snd ((35/4)*(√(p:ℝ))⁻¹) := by
  let μ := ref hp h3 W b hb t
  let K := Coll.rawKer (F:=ZMod p) sign
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by dsimp only [r];positivity
  have hr' : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  obtain ⟨m,e1,e2⟩ := mom
  have ST := star hp h3 W b hb t
  have F : FormBound μ (RowsA.chartKernel μ K) ((83/10)*r) := by
    intro f g
    have h := RowsA.row_error_bound μ K _ _ _ (fun x y _ _=>Coll.rawKer_expansion sign x y) m (by linarith : 100*r<1)
      (show 0≤(82/10)*r by positivity) ST (nonstar hp h3 W b hb t) (collision hp h3 W b hb t)
      (N:=200000*r^2) (by dsimp [r];linarith only) e1 e2 f g
    let V := kf μ (Coll.starKer sign) (cen μ f) (cen μ g)
    have y : |V|≤((82/10)*r)*nrm μ f*nrm μ g := (ST _ _ (expect_cen μ f) (expect_cen μ g)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (RowsA.nrm_cen_le μ f) (by positivity)) (RowsA.nrm_cen_le μ g)
        (FiveType.nrm_nonneg _ _) (mul_nonneg (by positivity) (FiveType.nrm_nonneg _ _)))
    have dec : |kf μ (RowsA.chartKernel μ K) f g|≤|kf μ (RowsA.chartKernel μ K) f g-V|+|V| := by
      simpa only [sub_zero] using (abs_sub_le (kf μ (RowsA.chartKernel μ K) f g) V 0)
    have z := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (error_price hr hr')
      (FiveType.nrm_nonneg μ f)) (FiveType.nrm_nonneg μ g))
    change |kf μ (RowsA.chartKernel μ K) f g-V|≤_ at z
    linarith only [dec,y,z]
  have den (x : T p) (hx : μ.weight x≠0) : (101/100:ℝ)⁻¹≤RowsA.dens1 μ K x := by
    have M := abs_le.mp m
    have R := (abs_le.mp (row x hx)).1
    change -(100*r)≤kone μ K x-1 at R
    change -(100*r)≤RowsA.mass μ K-1 ∧ RowsA.mass μ K-1≤100*r at M
    unfold RowsA.dens1
    rw [le_div_iff₀ (by linarith : 0<RowsA.mass μ K)];norm_num;linarith only [R,M.2,hr']
  have den' (x : T p) (hx : μ.weight x≠0) : (101/100:ℝ)⁻¹≤RowsA.dens2 μ K x := by
    have h : kone' μ K x=kone μ K x := sum_congr rfl (fun y _=>congrArg (μ.weight y*·) (symm y x))
    exact (den x hx).trans_eq (by unfold RowsA.dens1 RowsA.dens2;rw [h])
  have H := normalized_corr μ K _ hZ wt (by norm_num : (0:ℝ)<101/100) den den' F
  intro f g hf hg
  exact (H f g hf hg).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show ((83/10)*r)*(101/100)≤(35/4)*r by nlinarith only [hr]) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
