module

public import Supplement.SelectedUpperRowTwinFoldPure
public import Supplement.SelectedUpperRowTwinFoldRemainders

/-! Transfer the star bound through the injectivity restriction and add
the extracted nonstars and the full cross-injection correction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Peyre Sarkozy.ExtractionK
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]

theorem product_star (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    PerpBound (blockLaw (sites hp W hb)) (Coll.starKer sign) ((197/10)*(√(p:ℝ))⁻¹) := by
  let ν := sites hp W hb
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  have hs (i j : Fin 6) : |D i j|≤1 := by unfold D sign;split <;> norm_num
  intro f g hf hg
  have H := pure hp h3 W hb f g hf hg
  have M := meanKernelPrime_bound (by omega : p≠2) ν D J (by norm_num : 0≤(4001/1000:ℝ))
    (by norm_num : (0:ℝ)≤1/1000000) (by norm_num) hs (density hp W hb) (means hp W hb) f g hf hg
  have nJ : J.card=57 := by decide
  simp only [Fintype.card_fin,nJ,Nat.cast_ofNat] at M
  have total := mul_nonneg hr (mul_nonneg (FiveType.nrm_nonneg (blockLaw ν) f) (FiveType.nrm_nonneg (blockLaw ν) g))
  have K (x y : Flat p) : Coll.starKer sign x y=starKernel D J x y := starKer_eq_starKernel h3 sign (signs true) x y
  change |kf (blockLaw ν) (Coll.starKer sign) f g|≤_
  rw [show (Coll.starKer sign : Flat p→Flat p→ℝ)=starKernel D J from funext fun x=>funext fun y=>K x y,kf_eq_bform,
    show (starKernel D J : Flat p→Flat p→ℝ)=_ from funext fun x=>funext fun y=>starKernel_eq_prime ν D J x y,bform_add]
  apply (abs_add_le ..).trans
  apply (add_le_add H M).trans
  change 195/10*r*nrm (blockLaw ν) f*nrm (blockLaw ν) g+
    2*6*57*2^6*(4001/1000)*r*(1/1000000)*nrm (blockLaw ν) f*nrm (blockLaw ν) g≤
    197/10*r*nrm (blockLaw ν) f*nrm (blockLaw ν) g
  linarith only [total]

theorem strict_star (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    PerpBound (law hp W hb) (Coll.starKer sign) ((198/10)*(√(p:ℝ))⁻¹) := by
  classical
  let ν := sites hp W hb
  let lam := blockLaw ν
  let K := Coll.starKer (F:=ZMod p) sign
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have p0 : (0:ℝ)<p := by linarith only [big]
  have prob : 1-1/1000000≤prob lam Function.Injective := by
    have d := Cuts.prob_injective_ge ν (κ:=4001/1000) (fun i t=>by rw [ZMod.card];exact density hp W hb i t)
    rw [show (Fintype.card (Fin 6)).choose 2=15 by decide,ZMod.card] at d
    have e : (15:ℝ)*(4001/1000)/(p:ℝ)≤1/1000000 := (div_le_iff₀ p0).mpr (by linarith only [big])
    change _ ≤ prob lam Function.Injective at d
    norm_num only [Nat.cast_ofNat] at d
    rw [←mul_div_assoc] at d
    linarith only [d,e]
  have q : 0<Peyre.prob lam Function.Injective := (by norm_num : (0:ℝ)<1-1/1000000).trans_le prob
  have eq : law hp W hb=Peyre.condLaw lam Function.Injective q := by
    apply FiniteLaw.ext
    intro x
    rw [show (Peyre.condLaw lam Function.Injective q).weight x=_ from Coll.strict_product_weight (A b) (positive hp W hb) q x]
    change (if x∈S b then ((S b).card:ℝ)⁻¹ else 0)=_
    rw [show S b=Coll.strictSet (A b) from strict ..]
  have sk : ∀ f g, lam.expect f=0 → lam.expect g=0 → |Cuts.kernelForm lam lam K f g| ≤
      ((197/10)*(√(p:ℝ))⁻¹)*nrm lam f*nrm lam g := by
    intro f g i j
    rw [←Restrict.kf_eq_kernelForm]
    exact product_star hp h3 W hb f g i j
  rw [eq]
  intro f g hf hg
  rw [Restrict.kf_eq_kernelForm]
  have H := Cuts.restriction_centred_I0 lam lam Function.Injective Function.Injective q q
    (by norm_num : (0:ℝ)<1-1/1000000) prob prob K (by positivity : 0≤(197/10)*(√(p:ℝ))⁻¹) sk f g hf hg
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (FiveType.nrm_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (FiveType.nrm_nonneg _ _)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1-1/1000000)]
  linarith only [inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))]

theorem raw (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (h4 : Sarkozy.Extraction.FourCycleBound p) :
    PerpBound (law hp W hb) (Coll.rawKer sign) ((234/10)*(√(p:ℝ))⁻¹) := by
  let μ := law hp W hb
  let r := (√(p:ℝ))⁻¹
  have ns := nonstar hp W h4 _ (cap b) _ (pin_signs hb) (pin_mem b) (pin_degree hb) μ
    (fun _=>rfl)
  have col := collision hp W _ (cap b) _ (pin_signs hb) (pin_mem b) (pin_degree hb) μ
    (fun _=>rfl)
  intro f g hf hg
  have eq : kf μ (Coll.rawKer sign) f g = kf μ (Coll.starKer sign) f g +
      kf μ (Coll.nsKer sign) f g - kf μ (pinKer sign) f g := by
    simp only [kf,Coll.rawKer_expansion,mul_add,mul_sub,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_one]
    have zero : ∑ x,∑ y,μ.weight x*μ.weight y*(f x*g y)=0 := by
      calc
        _ = μ.expect f * μ.expect g := by
          unfold FiniteLaw.expect
          rw [sum_mul]
          apply sum_congr rfl
          intro x _
          rw [mul_sum]
          exact sum_congr rfl fun y _=>by ring
        _ = 0 := by rw [hf,zero_mul]
    rw [zero,zero_add]
  have hstar := strict_star hp h3 W hb f g hf hg
  have budget : 198/10*r+34603008*r^2+9216*r^2≤(234/10)*r := by
    have hr : 0≤r := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right (RowFoldE.inv_sqrt_le hp) hr]
  rw [eq]
  have H := ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hstar (ns f g)) (col f g))
  apply H.trans
  have B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget (FiveType.nrm_nonneg μ f)) (FiveType.nrm_nonneg μ g)
  dsimp only [μ,r] at *
  linarith only [B]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
